module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Maciej Zakarczemny, "The
   asymptotic behavior of the rectangle partition function $p(m,n)$", arXiv:2608.22955,
   https://arxiv.org/abs/2608.22955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BoardTiling.RectTiling
public import Papers.arxiv_2608_22955.Defs

import Mathlib.Tactic.Linarith

/-!
# Greedy Strip Packing and Lattice Completion

This module formalizes Lemma 3.5 of `arXiv:2608.22955v1` under standard Lean
axioms, showing that any multiset of integer-sided rectangles of common height `s`, widths in
`[1, μ]`, and total width at most `∑ j, c j - k * μ` can be packed greedily left-to-right into `k`
pairwise disjoint horizontal strips of height `s` and widths `c j ≥ μ` so that the unused portion
of each strip is a rectangle of height `s`, together with grid-transposition and unit-square
completion lemmas used in the lower-bound tiling construction.

## Main declarations

* `isRectPartition_comm`: symmetry of `IsRectPartition m n P` under board transposition.
* `rectCells_split_x`, `disjoint_rectCells_of_y_ne`: horizontal splitting and vertical
  disjointness of lattice strips.
* `complete_tiling_with_unit_squares`: completing any pairwise disjoint partial tiling inside
  `rectBoard W H` to an exact rectangle partition by filling all uncovered cells with `1 × 1`
  unit squares.
* `exists_greedy_strip_packing`, `exists_greedy_strip_packing_of_le_sub`: greedy left-to-right
  packing of height-`s` rectangles into `k` horizontal strips of widths `c j ≥ μ`.

## Source correspondence

* `main.tex` (`arXiv:2608.22955v1`, Sections 3 and 4):
  - Lemma 3.5 (`\label{lm: strips}`, lines 421--433): `exists_greedy_strip_packing`,
    `exists_greedy_strip_packing_of_le_sub`.
  - Section 4 (`\label{sec: proof}`, unit-square completion, line 700):
    `complete_tiling_with_unit_squares`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open Combinatorics.Grid

namespace Papers.arxiv_2608_22955

/-! ### Grid Transposition and Unit-Square Completion -/

/-- Transposing an `n × m` lattice rectangle partition yields an `m × n` rectangle partition
consisting of the same multiset of canonical rectangles. -/
theorem isRectPartition_comm {m n : ℕ} {P : Multiset CanonRect}
    (h : IsRectPartition n m P) : IsRectPartition m n P := by
  rw [isRectPartition_def] at h ⊢
  rcases h with ⟨k, tiles, anchors, rfl, hsub, hdisj, hcov⟩
  refine ⟨k, fun i ↦ (tiles i).swap, fun i ↦ ((anchors i).2, (anchors i).1), ?_, ?_, ?_, ?_⟩
  · congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [CanonRect.ofRectTile_swap]
  · intro i p hp
    rw [RectTile.mem_cellsAt, RectTile.swap_width, RectTile.swap_height] at hp
    rw [mem_rectBoard]
    have hmem : (p.2, p.1) ∈ (tiles i).cellsAt (anchors i) := by
      rw [RectTile.mem_cellsAt]
      exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩
    have hb := hsub i hmem
    rw [mem_rectBoard] at hb
    exact ⟨hb.2.2.1, hb.2.2.2, hb.1, hb.2.1⟩
  · intro i₁ i₂ hij
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [RectTile.mem_cellsAt, RectTile.swap_width, RectTile.swap_height] at hp₁ hp₂
    have h1 : (p.2, p.1) ∈ (tiles i₁).cellsAt (anchors i₁) := by
      rw [RectTile.mem_cellsAt]; exact ⟨hp₁.2.2.1, hp₁.2.2.2, hp₁.1, hp₁.2.1⟩
    have h2 : (p.2, p.1) ∈ (tiles i₂).cellsAt (anchors i₂) := by
      rw [RectTile.mem_cellsAt]; exact ⟨hp₂.2.2.1, hp₂.2.2.2, hp₂.1, hp₂.2.1⟩
    exact (Finset.disjoint_left.mp (hdisj i₁ i₂ hij)) h1 h2
  · intro p hp
    rw [mem_rectBoard] at hp
    have hb : (p.2, p.1) ∈ rectBoard n m := by
      rw [mem_rectBoard]; exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcov hb)
    rw [RectTile.mem_cellsAt] at hi
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [RectTile.mem_cellsAt, RectTile.swap_width, RectTile.swap_height]
    exact ⟨hi.2.2.1, hi.2.2.2, hi.1, hi.2.1⟩

/-- Splitting a horizontal strip `rectCells v c s` at width `u ≤ c` into its occupied prefix of
width `u` and its unused suffix of width `c - u`. -/
theorem rectCells_split_x (v : ℤ × ℤ) {u c s : ℕ} (huc : u ≤ c) :
    rectCells v c s = rectCells v u s ∪ rectCells (v.1 + u, v.2) (c - u) s ∧
      Disjoint (rectCells v u s) (rectCells (v.1 + u, v.2) (c - u) s) := by
  constructor
  · ext p
    simp only [mem_rectCells, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_rectCells] at hp₁ hp₂
    omega

/-- Unit-height lattice strips at distinct vertical coordinates are disjoint. -/
theorem disjoint_rectCells_of_y_ne {v₁ v₂ : ℤ × ℤ} {w₁ w₂ : ℕ} (hy : v₁.2 ≠ v₂.2) :
    Disjoint (rectCells v₁ w₁ 1) (rectCells v₂ w₂ 1) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_rectCells] at hp₁ hp₂
  omega

private lemma unitTile_cellsAt (p : ℤ × ℤ) :
    (⟨1, 1, Nat.one_pos, Nat.one_pos⟩ : RectTile).cellsAt p = {p} := by
  ext q
  simp only [RectTile.mem_cellsAt, Finset.mem_singleton, Prod.ext_iff]
  omega

/-- Any family of pairwise disjoint lattice tiles contained in `rectBoard W H` extends to an exact
rectangle partition of `W × H` by filling every remaining cell with a `1 × 1` unit square. -/
theorem complete_tiling_with_unit_squares {W H M : ℕ}
    (tiles : Fin M → RectTile) (anchors : Fin M → ℤ × ℤ)
    (hsub : ∀ i, (tiles i).cellsAt (anchors i) ⊆ rectBoard W H)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ →
      Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂))) :
    IsRectPartition W H
      (Multiset.ofList (List.ofFn fun i ↦ CanonRect.ofRectTile (tiles i)) +
        Multiset.replicate
          (W * H - ∑ i : Fin M, (tiles i).width * (tiles i).height)
          ⟨1, 1, Nat.one_pos, le_rfl⟩) := by
  let covered : Finset (ℤ × ℤ) :=
    Finset.univ.biUnion fun i : Fin M ↦ (tiles i).cellsAt (anchors i)
  have hcov_sub : covered ⊆ rectBoard W H :=
    Finset.biUnion_subset.mpr fun i _ ↦ hsub i
  have hcov_card : #covered = ∑ i : Fin M, (tiles i).width * (tiles i).height := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj i j hij)]
    simp only [RectTile.card_cellsAt]
  let remList : List (ℤ × ℤ) := (rectBoard W H \ covered).toList
  have hrem_len : remList.length = W * H - ∑ i : Fin M, (tiles i).width * (tiles i).height := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset hcov_sub, card_rectBoard, hcov_card]
  let N := remList.length
  have hN : N = W * H - ∑ i : Fin M, (tiles i).width * (tiles i).height := hrem_len
  let unitTile : RectTile := ⟨1, 1, Nat.one_pos, Nat.one_pos⟩
  let allTiles : Fin (M + N) → RectTile := fun i ↦
    if h : i.1 < M then tiles ⟨i.1, h⟩ else unitTile
  let allAnchors : Fin (M + N) → ℤ × ℤ := fun i ↦
    if h : i.1 < M then anchors ⟨i.1, h⟩ else remList[i.1 - M]'(by omega)
  rw [isRectPartition_def]
  refine ⟨M + N, allTiles, allAnchors, ?_, ?_, ?_, ?_⟩
  · have hunit : CanonRect.ofRectTile unitTile = ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
      ext <;> simp [unitTile]
    have hlist : (List.ofFn fun i : Fin (M + N) ↦ CanonRect.ofRectTile (allTiles i)) =
        (List.ofFn fun i : Fin M ↦ CanonRect.ofRectTile (tiles i)) ++
          List.replicate N ⟨1, 1, Nat.one_pos, le_rfl⟩ := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      by_cases him : i < M
      · simp only [allTiles, him, ↓reduceDIte]
        rw [List.getElem_append_left (by simpa using him), List.getElem_ofFn]
      · simp only [allTiles, him, ↓reduceDIte]
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt him)]
        simp only [List.length_ofFn, List.getElem_replicate]
        exact hunit
    change ((List.ofFn fun i : Fin (M + N) ↦ CanonRect.ofRectTile (allTiles i) :
        List CanonRect) : Multiset CanonRect) = _
    rw [hlist, ← Multiset.coe_add, Multiset.coe_replicate, hN]
  · intro i
    by_cases him : i.1 < M
    · simpa only [allTiles, allAnchors, him, ↓reduceDIte] using hsub ⟨i.1, him⟩
    · simp only [allTiles, allAnchors, him, ↓reduceDIte]
      have hidx : i.1 - M < remList.length := by change i.1 - M < N; omega
      have hp : remList[i.1 - M]'hidx ∈ rectBoard W H \ covered :=
        Finset.mem_toList.mp (List.getElem_mem hidx)
      rw [unitTile_cellsAt]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hp).1
  · intro i₁ i₂ hne
    by_cases h1 : i₁.1 < M <;> by_cases h2 : i₂.1 < M
    · simp only [allTiles, allAnchors, h1, h2, ↓reduceDIte]
      exact hdisj ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [allTiles, allAnchors, h1, h2, ↓reduceDIte]
      have hidx : i₂.1 - M < remList.length := by change i₂.1 - M < N; omega
      have hp : remList[i₂.1 - M]'hidx ∈ rectBoard W H \ covered :=
        Finset.mem_toList.mp (List.getElem_mem hidx)
      rw [unitTile_cellsAt, Finset.disjoint_singleton_right]
      intro hmem
      exact (Finset.mem_sdiff.mp hp).2
        (Finset.mem_biUnion.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, hmem⟩)
    · simp only [allTiles, allAnchors, h1, h2, ↓reduceDIte]
      have hidx : i₁.1 - M < remList.length := by change i₁.1 - M < N; omega
      have hp : remList[i₁.1 - M]'hidx ∈ rectBoard W H \ covered :=
        Finset.mem_toList.mp (List.getElem_mem hidx)
      rw [unitTile_cellsAt, Finset.disjoint_singleton_left]
      intro hmem
      exact (Finset.mem_sdiff.mp hp).2
        (Finset.mem_biUnion.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _, hmem⟩)
    · rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [allTiles, allAnchors, h1, h2, ↓reduceDIte, RectTile.mem_cellsAt] at hp₁ hp₂
      have hp1_eq : p = remList[i₁.1 - M]'(by change i₁.1 - M < N; omega) := by
        dsimp [unitTile] at hp₁; ext <;> omega
      have hp2_eq : p = remList[i₂.1 - M]'(by change i₂.1 - M < N; omega) := by
        dsimp [unitTile] at hp₂; ext <;> omega
      have heq : remList[i₁.1 - M]'(by change i₁.1 - M < N; omega) =
          remList[i₂.1 - M]'(by change i₂.1 - M < N; omega) := hp1_eq.symm.trans hp2_eq
      have hnodup : remList.Nodup := Finset.nodup_toList _
      have hidx1 : i₁.1 - M < remList.length := by change i₁.1 - M < N; omega
      have hidx2 : i₂.1 - M < remList.length := by change i₂.1 - M < N; omega
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
        (a₁ := ⟨i₁.1 - M, hidx1⟩) (a₂ := ⟨i₂.1 - M, hidx2⟩) heq
      have hval : i₁.1 - M = i₂.1 - M := congrArg Fin.val hinj
      exact hne (Fin.ext (by omega))
  · intro p hp
    by_cases hcov : p ∈ covered
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hcov
      refine Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      simpa only [allTiles, allAnchors, i.2, ↓reduceDIte] using hi
    · have hmem : p ∈ remList := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hp, hcov⟩)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hjN : j < N := hj
      refine Finset.mem_biUnion.mpr ⟨⟨M + j, by omega⟩, Finset.mem_univ _, ?_⟩
      have hnot : ¬ (M + j < M) := by omega
      have hsub_eq : M + j - M = j := by omega
      simp only [allTiles, allAnchors, hnot, ↓reduceDIte, RectTile.mem_cellsAt, hsub_eq]
      dsimp [unitTile]
      omega

/-! ### Greedy Strip Packing -/

private structure GreedyState (k μ : ℕ) (c : Fin k → ℕ) where
  cur : ℕ
  hcur : cur < k
  off : ℕ
  hoff : off ≤ c ⟨cur, hcur⟩
  used : Fin k → ℕ
  hused_lt : ∀ j : Fin k, (j : ℕ) < cur → c j - μ < used j ∧ used j ≤ c j
  hused_cur : used ⟨cur, hcur⟩ = off
  hused_gt : ∀ j : Fin k, cur < (j : ℕ) → used j = 0

private def greedyStep {k μ : ℕ} {c : Fin k → ℕ} (hc : ∀ j : Fin k, μ ≤ c j)
    (S : GreedyState k μ c) (w : ℕ) (hw1 : 1 ≤ w) (hwμ : w ≤ μ) (rem_sum : ℕ)
    (hcap : (∑ j : Fin k, S.used j) + (w + rem_sum) + k * μ ≤ ∑ j : Fin k, c j) :
    Σ' (j₀ : Fin k) (o₀ : ℕ) (S' : GreedyState k μ c),
      o₀ = S.used j₀ ∧
      S'.used j₀ = o₀ + w ∧
      (∀ j, j ≠ j₀ → S'.used j = S.used j) ∧
      ∑ j : Fin k, S'.used j = (∑ j : Fin k, S.used j) + w := by
  by_cases hfit : S.off + w ≤ c ⟨S.cur, S.hcur⟩
  · let j₀ : Fin k := ⟨S.cur, S.hcur⟩
    let S' : GreedyState k μ c :=
      { cur := S.cur
        hcur := S.hcur
        off := S.off + w
        hoff := hfit
        used := Function.update S.used j₀ (S.off + w)
        hused_lt := fun j hj ↦ by
          have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [j₀] at this; omega
          simpa [Function.update_of_ne hne] using S.hused_lt j hj
        hused_cur := by simp [j₀]
        hused_gt := fun j hj ↦ by
          have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [j₀] at this; omega
          simpa [Function.update_of_ne hne] using S.hused_gt j hj }
    refine ⟨j₀, S.off, S', S.hused_cur.symm, by simp [S', j₀], fun j hj ↦ ?_, ?_⟩
    · simp [S', Function.update_of_ne hj]
    · have hsum := Finset.sum_update_of_mem (f := S.used) (i := j₀) (Finset.mem_univ j₀)
        (S.off + w)
      have herase := Finset.add_sum_erase Finset.univ S.used (Finset.mem_univ j₀)
      rw [Finset.sdiff_singleton_eq_erase] at hsum
      simp only [S']
      rw [hsum, ← herase, S.hused_cur]
      omega
  · have hnext : S.cur + 1 < k := by
      by_contra hge
      have hScur := S.hcur
      have hcur_eq : S.cur + 1 = k := by omega
      have hpoint : ∀ j : Fin k, c j + 1 ≤ S.used j + μ := by
        intro j
        have hjlt := j.2
        by_cases hj : (j : ℕ) < S.cur
        · have hlt := (S.hused_lt j hj).1
          have hμj := hc j
          omega
        · have hj_eq : j = ⟨S.cur, S.hcur⟩ := Fin.ext (by change (j : ℕ) = S.cur; omega)
          subst hj_eq
          rw [S.hused_cur]
          omega
      have hsum_le : (∑ j : Fin k, c j) + k ≤ (∑ j : Fin k, S.used j) + k * μ := by
        calc (∑ j : Fin k, c j) + k
            = ∑ j : Fin k, (c j + 1) := by
                rw [Finset.sum_add_distrib]; simp
          _ ≤ ∑ j : Fin k, (S.used j + μ) := Finset.sum_le_sum fun j _ ↦ hpoint j
          _ = (∑ j : Fin k, S.used j) + k * μ := by
                rw [Finset.sum_add_distrib]; simp
      omega
    let j₀ : Fin k := ⟨S.cur + 1, hnext⟩
    have hused_j₀ : S.used j₀ = 0 := S.hused_gt j₀ (by simp [j₀])
    have hw_le_c : w ≤ c j₀ := hwμ.trans (hc j₀)
    let S' : GreedyState k μ c :=
      { cur := S.cur + 1
        hcur := hnext
        off := w
        hoff := hw_le_c
        used := Function.update S.used j₀ w
        hused_lt := fun j hj ↦ by
          have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [j₀] at this; omega
          rw [Function.update_of_ne hne]
          by_cases hj' : (j : ℕ) < S.cur
          · exact S.hused_lt j hj'
          · have hj_eq : j = ⟨S.cur, S.hcur⟩ := Fin.ext (by change (j : ℕ) = S.cur; omega)
            subst hj_eq
            rw [S.hused_cur]
            have hμj := hc ⟨S.cur, S.hcur⟩
            exact ⟨by omega, S.hoff⟩
        hused_cur := by simp [j₀]
        hused_gt := fun j hj ↦ by
          have hne : j ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; simp [j₀] at this; omega
          rw [Function.update_of_ne hne]
          exact S.hused_gt j (by omega) }
    refine ⟨j₀, 0, S', hused_j₀.symm, by simp [S', j₀], fun j hj ↦ ?_, ?_⟩
    · simp [S', Function.update_of_ne hj]
    · have hsum := Finset.sum_update_of_mem (f := S.used) (i := j₀) (Finset.mem_univ j₀) w
      have herase := Finset.add_sum_erase Finset.univ S.used (Finset.mem_univ j₀)
      rw [Finset.sdiff_singleton_eq_erase] at hsum
      simp only [S']
      rw [hsum, ← herase, hused_j₀]
      omega

private def greedyRun {k μ : ℕ} {c : Fin k → ℕ} (hc : ∀ j : Fin k, μ ≤ c j) :
    ∀ (rem : List ℕ) (S : GreedyState k μ c),
      (∀ w ∈ rem, 1 ≤ w ∧ w ≤ μ) →
      ((∑ j : Fin k, S.used j) + rem.sum + k * μ ≤ ∑ j : Fin k, c j) →
      Σ' (placed : List (Fin k × ℕ × ℕ)) (used_final : Fin k → ℕ),
        placed.map (·.2.2) = rem ∧
        (∀ j, S.used j ≤ used_final j ∧ used_final j ≤ c j) ∧
        (∀ p ∈ placed, S.used p.1 ≤ p.2.1 ∧ p.2.1 + p.2.2 ≤ used_final p.1 ∧ 1 ≤ p.2.2) ∧
        placed.Pairwise (fun p₁ p₂ ↦ p₁.1 = p₂.1 → p₁.2.1 + p₁.2.2 ≤ p₂.2.1) ∧
        (∀ j x, S.used j ≤ x → x < used_final j →
          ∃ p ∈ placed, p.1 = j ∧ p.2.1 ≤ x ∧ x < p.2.1 + p.2.2)
  | [], S, _, _ =>
      ⟨[], S.used, rfl,
        fun j ↦ ⟨le_rfl, by
          by_cases hj : (j : ℕ) < S.cur
          · exact (S.hused_lt j hj).2
          · by_cases hj' : (j : ℕ) = S.cur
            · have : j = ⟨S.cur, S.hcur⟩ := Fin.ext hj'
              subst this; rw [S.hused_cur]; exact S.hoff
            · rw [S.hused_gt j (by omega)]; exact Nat.zero_le _⟩,
        fun _ hp ↦ absurd hp (List.not_mem_nil),
        List.Pairwise.nil,
        fun _ _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl _)⟩
  | w :: rest, S, hrem, hcap =>
      let hw := hrem w (by simp)
      let hrest : ∀ u ∈ rest, 1 ≤ u ∧ u ≤ μ := fun u hu ↦ hrem u (by simp [hu])
      let ⟨j₀, o₀, S', ho₀, hS'_j₀, hS'_ne, hS'_sum⟩ :=
        greedyStep hc S w hw.1 hw.2 rest.sum (by simpa [List.sum_cons] using hcap)
      let ⟨placed_rest, used_final, hmap, hbounds, hitem, hpair, hcov⟩ :=
        greedyRun hc rest S' hrest (by
          rw [hS'_sum]
          simpa [List.sum_cons, add_assoc] using hcap)
      ⟨(j₀, o₀, w) :: placed_rest, used_final,
        by simp [hmap],
        fun j ↦ by
          obtain ⟨hle1, hle2⟩ := hbounds j
          by_cases hj : j = j₀
          · subst hj
            exact ⟨by rw [← ho₀]; exact (Nat.le_add_right _ _).trans (hS'_j₀ ▸ hle1), hle2⟩
          · rw [← hS'_ne j hj]; exact ⟨hle1, hle2⟩,
        fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨ho₀.symm.le, ?_, hw.1⟩
            exact hS'_j₀ ▸ (hbounds j₀).1
          · obtain ⟨h1, h2, h3⟩ := hitem p hp'
            refine ⟨?_, h2, h3⟩
            by_cases hj : p.1 = j₀
            · rw [hj, ← ho₀]; exact (Nat.le_add_right _ _).trans (hS'_j₀ ▸ (hj ▸ h1))
            · rwa [← hS'_ne p.1 hj],
        List.pairwise_cons.mpr ⟨fun p hp hpeq ↦ by
          have h1 := (hitem p hp).1
          rw [← hpeq, hS'_j₀] at h1
          exact h1, hpair⟩,
        fun j x hx1 hx2 ↦ by
          by_cases hhere : j = j₀ ∧ x < o₀ + w
          · exact ⟨(j₀, o₀, w), List.mem_cons_self, hhere.1.symm,
              by change o₀ ≤ x; rw [ho₀, ← hhere.1]; exact hx1, hhere.2⟩
          · have hx1' : S'.used j ≤ x := by
              by_cases hj : j = j₀
              · subst hj; rw [hS'_j₀]; omega
              · rwa [hS'_ne j hj]
            obtain ⟨p, hp, hpj, hpx1, hpx2⟩ := hcov j x hx1' hx2
            exact ⟨p, List.mem_cons_of_mem _ hp, hpj, hpx1, hpx2⟩⟩

/-- Greedy left-to-right packing of a multiset of integer-sided rectangles of common height `s` and
widths `ws` (each in `[1, μ]`, with `ws.sum + k * μ ≤ ∑ j, c j`) into `k` pairwise disjoint
horizontal strips of height `s` and widths `c j ≥ μ`, placing rectangles consecutively from the
left in each strip so that every unused suffix is a rectangle of height `s`. -/
theorem exists_greedy_strip_packing {k μ s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (strips : Fin k → ℤ × ℤ) (c : Fin k → ℕ) (hc : ∀ j, μ ≤ c j)
    (hdisj_strips : ∀ j₁ j₂, j₁ ≠ j₂ →
      Disjoint (rectCells (strips j₁) (c j₁) s) (rectCells (strips j₂) (c j₂) s))
    (ws : Multiset ℕ) (hws : ∀ w ∈ ws, 1 ≤ w ∧ w ≤ μ)
    (hsum : ws.sum + k * μ ≤ ∑ j : Fin k, c j) :
    ∃ (used : Fin k → ℕ) (M : ℕ) (tiles : Fin M → RectTile)
      (anchors : Fin M → ℤ × ℤ) (stripOf : Fin M → Fin k),
      (∀ j, used j ≤ c j) ∧
      Multiset.ofList (List.ofFn fun i ↦ (tiles i).width) = ws ∧
      (∀ i, (tiles i).height = s) ∧
      (∀ i, (tiles i).cellsAt (anchors i) ⊆
        rectCells (strips (stripOf i)) (used (stripOf i)) s) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂))) ∧
      (∀ j, rectCells (strips j) (used j) s =
        (Finset.univ.filter fun i ↦ stripOf i = j).biUnion fun i ↦
          (tiles i).cellsAt (anchors i)) ∧
      (∀ i j, Disjoint ((tiles i).cellsAt (anchors i))
        (rectCells ((strips j).1 + used j, (strips j).2) (c j - used j) s)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint (rectCells ((strips j₁).1 + used j₁, (strips j₁).2) (c j₁ - used j₁) s)
          (rectCells ((strips j₂).1 + used j₂, (strips j₂).2) (c j₂ - used j₂) s)) ∧
      ((Finset.univ.biUnion fun j ↦ rectCells (strips j) (c j) s) =
        (Finset.univ.biUnion fun i ↦ (tiles i).cellsAt (anchors i)) ∪
        (Finset.univ.biUnion fun j ↦
          rectCells ((strips j).1 + used j, (strips j).2) (c j - used j) s)) := by
  let l := ws.toList
  have hl_coe : (l : Multiset ℕ) = ws := Multiset.coe_toList ws
  have hl_sum : l.sum = ws.sum := by
    rw [← Multiset.sum_coe, hl_coe]
  have hl_mem : ∀ w ∈ l, 1 ≤ w ∧ w ≤ μ := fun w hw ↦ hws w (hl_coe ▸ Multiset.mem_coe.mpr hw)
  let S₀ : GreedyState k μ c :=
    { cur := 0
      hcur := hk
      off := 0
      hoff := Nat.zero_le _
      used := fun _ ↦ 0
      hused_lt := fun _ hj ↦ by omega
      hused_cur := rfl
      hused_gt := fun _ _ ↦ rfl }
  have hcap₀ : (∑ j : Fin k, S₀.used j) + l.sum + k * μ ≤ ∑ j : Fin k, c j := by
    simpa [S₀, hl_sum] using hsum
  obtain ⟨placed, used, hmap, hbounds, hitem, hpair, hcov⟩ := greedyRun hc l S₀ hl_mem hcap₀
  let M := placed.length
  have hpos_w : ∀ i : Fin M, 0 < placed[i.1].2.2 := fun i ↦
    (hitem placed[i.1] (List.getElem_mem i.2)).2.2
  let tiles : Fin M → RectTile := fun i ↦ ⟨placed[i.1].2.2, s, hpos_w i, hs⟩
  let anchors : Fin M → ℤ × ℤ := fun i ↦
    ((strips placed[i.1].1).1 + placed[i.1].2.1, (strips placed[i.1].1).2)
  let stripOf : Fin M → Fin k := fun i ↦ placed[i.1].1
  have hsub_tile : ∀ i, (tiles i).cellsAt (anchors i) ⊆
      rectCells (strips (stripOf i)) (used (stripOf i)) s := fun i p hp ↦ by
    rw [RectTile.mem_cellsAt] at hp
    rw [mem_rectCells]
    have hi := (hitem placed[i.1] (List.getElem_mem i.2)).2.1
    dsimp [tiles, anchors, stripOf] at hp ⊢
    omega
  have hdisj_tile : ∀ i₁ i₂, i₁ ≠ i₂ →
      Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂)) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    by_cases hs_eq : stripOf i₁ = stripOf i₂
    · have hp₁' := hp₁
      have hp₂' := hp₂
      rw [RectTile.mem_cellsAt] at hp₁' hp₂'
      dsimp [tiles, anchors, stripOf] at hp₁' hp₂' hs_eq
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hle := List.pairwise_iff_getElem.mp hpair i₁.1 i₂.1 i₁.2 i₂.2 hlt hs_eq
        rw [hs_eq] at hp₁'
        omega
      · have hle := List.pairwise_iff_getElem.mp hpair i₂.1 i₁.1 i₂.2 i₁.2 hlt hs_eq.symm
        rw [← hs_eq] at hp₂'
        omega
    · have h1 := hsub_tile i₁ hp₁
      have h2 := hsub_tile i₂ hp₂
      have hc1 : rectCells (strips (stripOf i₁)) (used (stripOf i₁)) s ⊆
          rectCells (strips (stripOf i₁)) (c (stripOf i₁)) s := by
        intro q hq; rw [mem_rectCells] at hq ⊢; have := (hbounds (stripOf i₁)).2; omega
      have hc2 : rectCells (strips (stripOf i₂)) (used (stripOf i₂)) s ⊆
          rectCells (strips (stripOf i₂)) (c (stripOf i₂)) s := by
        intro q hq; rw [mem_rectCells] at hq ⊢; have := (hbounds (stripOf i₂)).2; omega
      exact (Finset.disjoint_left.mp (hdisj_strips _ _ hs_eq)) (hc1 h1) (hc2 h2)
  have hcov_strip : ∀ j, rectCells (strips j) (used j) s =
      (Finset.univ.filter fun i ↦ stripOf i = j).biUnion fun i ↦
        (tiles i).cellsAt (anchors i) := by
    intro j
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      rw [mem_rectCells] at hp
      let x := Int.toNat (p.1 - (strips j).1)
      have hx_eq : (x : ℤ) = p.1 - (strips j).1 := Int.toNat_of_nonneg (by omega)
      have hx_lt : x < used j := by omega
      obtain ⟨q, hq_mem, hqj, hqx1, hqx2⟩ := hcov j x (Nat.zero_le _) hx_lt
      obtain ⟨idx, hidx, hqeq⟩ := List.mem_iff_getElem.mp hq_mem
      have hidx' : idx < M := hidx
      refine ⟨⟨idx, hidx'⟩, ?_, ?_⟩
      · dsimp [stripOf]; rw [hqeq, hqj]
      · rw [RectTile.mem_cellsAt]
        dsimp [tiles, anchors]
        rw [hqeq, hqj]
        omega
    · rintro ⟨i, rfl, hi⟩
      exact hsub_tile i hi
  refine ⟨used, M, tiles, anchors, stripOf, fun j ↦ (hbounds j).2, ?_, fun i ↦ rfl,
    hsub_tile, hdisj_tile, hcov_strip, ?_, ?_, ?_⟩
  · have hlist : (List.ofFn fun i : Fin M ↦ (tiles i).width) = l := by
      rw [← hmap]
      refine List.ext_getElem (by simp [M]) fun i hi₁ hi₂ ↦ ?_
      simp [tiles]
    change ((List.ofFn fun i : Fin M ↦ (tiles i).width : List ℕ) : Multiset ℕ) = ws
    rw [hlist, hl_coe]
  · intro i j
    by_cases hj : stripOf i = j
    · subst hj
      have hd := (rectCells_split_x (s := s) (strips (stripOf i)) (hbounds (stripOf i)).2).2
      exact Finset.disjoint_of_subset_left (hsub_tile i) hd
    · have hsub1 : (tiles i).cellsAt (anchors i) ⊆
          rectCells (strips (stripOf i)) (c (stripOf i)) s := fun q hq ↦ by
        have := hsub_tile i hq; rw [mem_rectCells] at this ⊢; have := (hbounds (stripOf i)).2; omega
      have hsub2 : rectCells ((strips j).1 + used j, (strips j).2) (c j - used j) s ⊆
          rectCells (strips j) (c j) s := fun q hq ↦ by
        rw [mem_rectCells] at hq ⊢; have := (hbounds j).2; omega
      exact (hdisj_strips _ _ hj).mono hsub1 hsub2
  · intro j₁ j₂ hj
    have hsub1 : rectCells ((strips j₁).1 + used j₁, (strips j₁).2) (c j₁ - used j₁) s ⊆
        rectCells (strips j₁) (c j₁) s := fun q hq ↦ by
      rw [mem_rectCells] at hq ⊢; have := (hbounds j₁).2; omega
    have hsub2 : rectCells ((strips j₂).1 + used j₂, (strips j₂).2) (c j₂ - used j₂) s ⊆
        rectCells (strips j₂) (c j₂) s := fun q hq ↦ by
      rw [mem_rectCells] at hq ⊢; have := (hbounds j₂).2; omega
    exact (hdisj_strips _ _ hj).mono hsub1 hsub2
  · ext p
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hp⟩
      rw [(rectCells_split_x (strips j) (hbounds j).2).1, Finset.mem_union] at hp
      rcases hp with hused_p | hunused_p
      · rw [hcov_strip j, Finset.mem_biUnion] at hused_p
        obtain ⟨i, _, hi⟩ := hused_p
        exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨j, hunused_p⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · refine ⟨stripOf i, ?_⟩
        have := hsub_tile i hi
        rw [mem_rectCells] at this ⊢; have := (hbounds (stripOf i)).2; omega
      · refine ⟨j, ?_⟩
        rw [mem_rectCells] at hj ⊢; have := (hbounds j).2; omega

/-- Subtraction-form corollary of `exists_greedy_strip_packing` when the total width satisfies
`ws.sum ≤ (∑ j, c j) - k * μ`. -/
theorem exists_greedy_strip_packing_of_le_sub {k μ s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (strips : Fin k → ℤ × ℤ) (c : Fin k → ℕ) (hc : ∀ j, μ ≤ c j)
    (hdisj_strips : ∀ j₁ j₂, j₁ ≠ j₂ →
      Disjoint (rectCells (strips j₁) (c j₁) s) (rectCells (strips j₂) (c j₂) s))
    (ws : Multiset ℕ) (hws : ∀ w ∈ ws, 1 ≤ w ∧ w ≤ μ)
    (hsum : ws.sum ≤ (∑ j : Fin k, c j) - k * μ) :
    ∃ (used : Fin k → ℕ) (M : ℕ) (tiles : Fin M → RectTile)
      (anchors : Fin M → ℤ × ℤ) (stripOf : Fin M → Fin k),
      (∀ j, used j ≤ c j) ∧
      Multiset.ofList (List.ofFn fun i ↦ (tiles i).width) = ws ∧
      (∀ i, (tiles i).height = s) ∧
      (∀ i, (tiles i).cellsAt (anchors i) ⊆
        rectCells (strips (stripOf i)) (used (stripOf i)) s) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        Disjoint ((tiles i₁).cellsAt (anchors i₁)) ((tiles i₂).cellsAt (anchors i₂))) ∧
      (∀ j, rectCells (strips j) (used j) s =
        (Finset.univ.filter fun i ↦ stripOf i = j).biUnion fun i ↦
          (tiles i).cellsAt (anchors i)) ∧
      (∀ i j, Disjoint ((tiles i).cellsAt (anchors i))
        (rectCells ((strips j).1 + used j, (strips j).2) (c j - used j) s)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint (rectCells ((strips j₁).1 + used j₁, (strips j₁).2) (c j₁ - used j₁) s)
          (rectCells ((strips j₂).1 + used j₂, (strips j₂).2) (c j₂ - used j₂) s)) ∧
      ((Finset.univ.biUnion fun j ↦ rectCells (strips j) (c j) s) =
        (Finset.univ.biUnion fun i ↦ (tiles i).cellsAt (anchors i)) ∪
        (Finset.univ.biUnion fun j ↦
          rectCells ((strips j).1 + used j, (strips j).2) (c j - used j) s)) := by
  have hkμ_le : k * μ ≤ ∑ j : Fin k, c j := by
    calc k * μ = ∑ _ : Fin k, μ := by simp
      _ ≤ ∑ j : Fin k, c j := Finset.sum_le_sum fun j _ ↦ hc j
  exact exists_greedy_strip_packing hk hs strips c hc hdisj_strips ws hws (by omega)

end Papers.arxiv_2608_22955
