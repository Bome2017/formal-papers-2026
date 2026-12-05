module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emre, Daniel C. Jerison, Ellen
   Veomett, "Connectivity of Districting Metagraphs", arXiv:2606.10152,
   https://arxiv.org/abs/2606.10152, DOI: https://doi.org/10.1007/s44007-026-00252-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.TriangularDomino
public import PaperLib.Combinatorics.SimpleGraph.Districting.Locking

/-!
# Even Triangles, Canonical Target Domino Tilings, and Small-Side Base Cases (`n ≤ 4`)

This module formalizes Section 2.1 and the `n ≤ 4` cases of Section 2.4 of
`arXiv:2606.10152`:

- Full triangular regions `fullTriangle n` and even (clipped or full) triangular regions
  `evenTriangle n` in `SimpleGraph.triangularLatticeGraph` (`main.tex` Definition "Even triangle").
- Equivalence between `Combinatorics.Grid.IsTriangularDominoTiling` and `2`-districtings
  `SimpleGraph.IsDistricting SimpleGraph.triangularLatticeGraph R 2`.
- The canonical target domino tiling `targetTiling n` of `evenTriangle n` (`main.tex` Figure 8 and
  Section 2.5), built from repeated `4`-triangle base blocks along the bottom edge and vertical
  dominoes above, together with the inductive column-peeling identity showing that removing the
  rightmost two columns of `targetTiling n` yields `targetTiling (n - 2)` on `evenTriangle (n - 2)`.
- Complete classification of the ReCom metagraphs for `n = 0, 1, 2, 3, 4`: connected for
  `n = 0, 1, 2`, disconnected (`2` isolated tilings) for `n = 3`, and disconnected (`3` components
  of size `2`) for `n = 4`.

## Main declarations

- `Papers.arxiv_2606_10152.fullTriangle`, `Papers.arxiv_2606_10152.evenTriangle`
- `Papers.arxiv_2606_10152.isTriangularDominoTiling_iff_isDistricting_two`
- `Papers.arxiv_2606_10152.targetTilingParts`, `Papers.arxiv_2606_10152.targetTiling`,
  `Papers.arxiv_2606_10152.isDistricting_targetTiling`,
  `Papers.arxiv_2606_10152.evenTriangle_sdiff_rightTwoTarget_eq`
- `Papers.arxiv_2606_10152.connected_evenTriangle_zero`,
  `Papers.arxiv_2606_10152.connected_evenTriangle_one`,
  `Papers.arxiv_2606_10152.connected_evenTriangle_two`,
  `Papers.arxiv_2606_10152.not_connected_evenTriangle_three`,
  `Papers.arxiv_2606_10152.not_connected_evenTriangle_four`

## Source correspondence

- `main.tex` (`arXiv:2606.10152`):
  - Definition "Even triangle" (`main.tex:370-372`): `fullTriangle`, `evenTriangle`,
    `even_card_evenTriangle`.
  - Section 2.4 (`\label{sec:base-cases}`, `main.tex:533-586`): `connected_evenTriangle_zero`,
    `connected_evenTriangle_one`, `connected_evenTriangle_two`,
    `not_connected_evenTriangle_three`, `not_connected_evenTriangle_four`.
  - Section 2.5 (`\label{sec:tile-2-inductive-proof}`, `main.tex:595-616`): `targetTilingParts`,
    `targetTiling`, `isDistricting_targetTiling`, `evenTriangle_sdiff_rightTwoTarget_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_10152

open Combinatorics.Grid SimpleGraph

/-! ### 1. Full and Even Triangles -/

/-- The full triangular region of side length `n` in `ℤ × ℤ`, oriented with one vertex `(0, 0)` on
the left and a vertical side `x = n - 1` of `n` vertices on the right:
`{(x, y) : ℤ × ℤ | 0 ≤ y ∧ y ≤ x ∧ x < n}`. -/
def fullTriangle (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter fun p ↦ p.2 ≤ p.1

/-- Definitional unfolding of `fullTriangle`. -/
theorem fullTriangle_def (n : ℕ) :
    fullTriangle n =
      ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter fun p ↦ p.2 ≤ p.1 := by
  rfl

@[simp, grind =]
theorem mem_fullTriangle {n : ℕ} {p : ℤ × ℤ} :
    p ∈ fullTriangle n ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 < (n : ℤ) := by
  rw [fullTriangle_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  omega

/-- The *even triangle* of side length `n` (`main.tex` Definition 1): the full triangle of side
length `n` if `n ≡ 0, 3 (mod 4)`, and the clipped triangle obtained by removing the bottom-right
corner `(n - 1, 0)` if `n ≡ 1, 2 (mod 4)`. -/
def evenTriangle (n : ℕ) : Finset (ℤ × ℤ) :=
  if n % 4 = 1 ∨ n % 4 = 2 then (fullTriangle n).erase ((n : ℤ) - 1, 0) else fullTriangle n

/-- Definitional unfolding of `evenTriangle`. -/
theorem evenTriangle_def (n : ℕ) :
    evenTriangle n =
      if n % 4 = 1 ∨ n % 4 = 2 then (fullTriangle n).erase ((n : ℤ) - 1, 0)
      else fullTriangle n := by
  rfl

@[simp]
theorem mem_evenTriangle {n : ℕ} {p : ℤ × ℤ} :
    p ∈ evenTriangle n ↔
      (0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 < (n : ℤ)) ∧
        ((n % 4 = 1 ∨ n % 4 = 2) → p ≠ ((n : ℤ) - 1, 0)) := by
  rw [evenTriangle_def]
  split_ifs with h
  · simp only [Finset.mem_erase, mem_fullTriangle, ne_eq, h, true_implies, and_comm]
  · simp only [mem_fullTriangle, h, false_implies, and_true]

@[simp]
theorem fullTriangle_zero : fullTriangle 0 = ∅ := by
  ext p; simp [mem_fullTriangle]; omega

@[simp]
theorem evenTriangle_zero : evenTriangle 0 = ∅ := by
  rw [evenTriangle_def]; simp

@[simp]
theorem evenTriangle_one : evenTriangle 1 = ∅ := by decide

theorem evenTriangle_two : evenTriangle 2 = {(0, 0), (1, 1)} := by decide

/-! ### 2. Equivalence Between Domino Tilings and Size-2 Districtings -/

/-- A partition `P : Finpartition R` of `R : Finset (ℤ × ℤ)` is a triangular domino tiling if and
only if it is a `2`-districting of `R` in `SimpleGraph.triangularLatticeGraph`. -/
theorem isTriangularDominoTiling_iff_isDistricting_two {R : Finset (ℤ × ℤ)} {P : Finpartition R} :
    IsTriangularDominoTiling R P ↔ triangularLatticeGraph.IsDistricting R 2 P := by
  rw [isTriangularDominoTiling_iff, isDistricting_two_iff]
  rfl

/-! ### 3. Canonical Target Domino Tiling and Column-Peeling Identity -/

/-- Partner lattice point of `p : ℤ × ℤ` in the canonical target tiling: for `0 ≤ y ≤ x`, in each
`4`-column block `4q .. 4q + 3`, `(4q, 0) ↔ (4q + 1, 1)`, `(4q + 1, 0) ↔ (4q + 2, 0)`, and all
remaining vertices in column `x` pair vertically from the top down
(`(x, x - 2j - 1) ↔ (x, x - 2j)`). -/
def targetPartner (p : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ p.2 ∧ p.2 ≤ p.1 then
    if p.2 = 0 ∧ p.1 % 4 = 0 then (p.1 + 1, 1)
    else if p.2 = 1 ∧ p.1 % 4 = 1 then (p.1 - 1, 0)
    else if p.2 = 0 ∧ p.1 % 4 = 1 then (p.1 + 1, 0)
    else if p.2 = 0 ∧ p.1 % 4 = 2 then (p.1 - 1, 0)
    else if (p.1 - p.2) % 2 = 0 then (p.1, p.2 - 1)
    else (p.1, p.2 + 1)
  else (p.1, p.2 + 1)

/-- Definitional unfolding of `targetPartner`. -/
theorem targetPartner_def (p : ℤ × ℤ) :
    targetPartner p =
      if 0 ≤ p.2 ∧ p.2 ≤ p.1 then
        if p.2 = 0 ∧ p.1 % 4 = 0 then (p.1 + 1, 1)
        else if p.2 = 1 ∧ p.1 % 4 = 1 then (p.1 - 1, 0)
        else if p.2 = 0 ∧ p.1 % 4 = 1 then (p.1 + 1, 0)
        else if p.2 = 0 ∧ p.1 % 4 = 2 then (p.1 - 1, 0)
        else if (p.1 - p.2) % 2 = 0 then (p.1, p.2 - 1)
        else (p.1, p.2 + 1)
      else (p.1, p.2 + 1) := by
  rfl

/-- `targetPartner` is an involution on the lower-right wedge `0 ≤ p.2 ≤ p.1`. -/
theorem targetPartner_involutive {p : ℤ × ℤ} (hp : 0 ≤ p.2 ∧ p.2 ≤ p.1) :
    targetPartner (targetPartner p) = p := by
  rcases p with ⟨x, y⟩
  dsimp only at hp
  have eval_at {a b : ℤ} (hab : 0 ≤ b ∧ b ≤ a) :
      targetPartner (a, b) =
        if b = 0 ∧ a % 4 = 0 then (a + 1, 1)
        else if b = 1 ∧ a % 4 = 1 then (a - 1, 0)
        else if b = 0 ∧ a % 4 = 1 then (a + 1, 0)
        else if b = 0 ∧ a % 4 = 2 then (a - 1, 0)
        else if (a - b) % 2 = 0 then (a, b - 1)
        else (a, b + 1) := by
    unfold targetPartner
    dsimp only
    exact ite_eq_left_iff.mpr fun h ↦ (h hab).elim
  rw [eval_at hp]
  split_ifs with h1 h2 h3 h4 h5
  · rcases h1 with ⟨rfl, hx4⟩
    rw [eval_at (by omega)]
    split_ifs <;> exact Prod.ext (by omega) (by omega)
  · rcases h2 with ⟨rfl, hx4⟩
    rw [eval_at (by omega)]
    split_ifs <;> exact Prod.ext (by omega) (by omega)
  · rcases h3 with ⟨rfl, hx4⟩
    rw [eval_at (by omega)]
    split_ifs <;> exact Prod.ext (by omega) (by omega)
  · rcases h4 with ⟨rfl, hx4⟩
    rw [eval_at (by omega)]
    split_ifs <;> exact Prod.ext (by omega) (by omega)
  · have hy1 : 1 ≤ y := by
      by_contra hy0
      have hy_eq : y = 0 := by omega
      subst hy_eq
      rcases (by omega : x % 4 = 0 ∨ x % 4 = 2) with hx | hx
      · exact h1 ⟨rfl, hx⟩
      · exact h4 ⟨rfl, hx⟩
    rw [eval_at (by omega)]
    split_ifs with g1 g2 g3 g4 g5
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact (h2 ⟨by omega, g3.2⟩).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact Prod.ext rfl (by omega)
  · rw [eval_at (by omega)]
    split_ifs with g1 g2 g3 g4 g5
    · exact (by omega : False).elim
    · exact (h3 ⟨by omega, g2.2⟩).elim
    · exact (by omega : False).elim
    · exact (by omega : False).elim
    · exact Prod.ext rfl (by omega)
    · exact (by omega : False).elim

private lemma targetPartner_adj (p : ℤ × ℤ) :
    triangularLatticeGraph.Adj p (targetPartner p) := by
  rcases p with ⟨x, y⟩
  unfold targetPartner
  dsimp only
  split_ifs <;>
    { rw [triangularLatticeGraph_adj, triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
      omega }

private lemma targetPartner_mem_evenTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ evenTriangle n) :
    targetPartner p ∈ evenTriangle n := by
  rcases p with ⟨x, y⟩
  have hm := (mem_evenTriangle (n := n) (p := (x, y))).mp hp
  dsimp only at hm
  simp only [ne_eq, Prod.mk.injEq] at hm
  have hm' : 0 ≤ (targetPartner (x, y)).2 ∧ (targetPartner (x, y)).2 ≤ (targetPartner (x, y)).1 ∧
      (targetPartner (x, y)).1 < (n : ℤ) ∧
      ((n % 4 = 1 ∨ n % 4 = 2) →
        ¬ ((targetPartner (x, y)).1 = (n : ℤ) - 1 ∧ (targetPartner (x, y)).2 = 0)) := by
    unfold targetPartner
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hm.1.1, hm.1.2.1⟩).elim)]
    split_ifs <;> dsimp only <;> omega
  rw [mem_evenTriangle]
  exact ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1⟩, fun h heq ↦ hm'.2.2.2 h (Prod.mk.inj heq)⟩

/-- Domino assigned to `p : ℤ × ℤ` in the canonical target tiling: `{p, targetPartner p}`. -/
def targetDominoAt (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {p, targetPartner p}

/-- Definitional unfolding of `targetDominoAt`. -/
theorem targetDominoAt_def (p : ℤ × ℤ) : targetDominoAt p = {p, targetPartner p} := by
  rfl

private lemma mem_self_targetDominoAt (p : ℤ × ℤ) : p ∈ targetDominoAt p :=
  Finset.mem_insert_self p _

private lemma targetDominoAt_eq_of_mem {p q : ℤ × ℤ} (hp : 0 ≤ p.2 ∧ p.2 ≤ p.1)
    (hq : q ∈ targetDominoAt p) :
    targetDominoAt q = targetDominoAt p := by
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · rfl
  · rw [Finset.mem_singleton.mp hq']
    change {targetPartner p, targetPartner (targetPartner p)} = {p, targetPartner p}
    rw [targetPartner_involutive hp, Finset.pair_comm]

private lemma targetDominoAt_subset_evenTriangle {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ evenTriangle n) :
    targetDominoAt p ⊆ evenTriangle n := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · exact hp
  · rw [Finset.mem_singleton.mp hq']
    exact targetPartner_mem_evenTriangle hp

private lemma isTriangularDomino_targetDominoAt (p : ℤ × ℤ) :
    IsTriangularDomino (targetDominoAt p) :=
  isTriangularDomino_pair_iff.mpr (targetPartner_adj p)

/-- The `Finset` of dominoes in the canonical target tiling of `evenTriangle n`. -/
def targetTilingParts (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (evenTriangle n).image targetDominoAt

/-- Definitional unfolding of `targetTilingParts`. -/
theorem targetTilingParts_def (n : ℕ) :
    targetTilingParts n = (evenTriangle n).image targetDominoAt := by
  rfl

/-- The canonical target domino tiling of `evenTriangle n` as a `Finpartition`. -/
def targetTiling (n : ℕ) : Finpartition (evenTriangle n) :=
  Finpartition.ofExistsUnique (targetTilingParts n)
    (fun D hD ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hD
      exact targetDominoAt_subset_evenTriangle hp)
    (fun p hp ↦ ⟨targetDominoAt p,
      ⟨Finset.mem_image_of_mem _ hp, mem_self_targetDominoAt p⟩,
      fun D ⟨hD, hpD⟩ ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hD
        have hq' := (mem_evenTriangle.mp hq).1
        exact (targetDominoAt_eq_of_mem ⟨hq'.1, hq'.2.1⟩ hpD).symm⟩)
    (fun hempty ↦ by
      obtain ⟨p, _, hp0⟩ := Finset.mem_image.mp hempty
      exact (isTriangularDomino_targetDominoAt p).nonempty.ne_empty hp0)

@[simp]
theorem targetTiling_parts (n : ℕ) :
    (targetTiling n).parts = targetTilingParts n :=
  Finpartition.ofExistsUnique_parts _ _ _ _

/-- For every `n : ℕ`, `targetTiling n` is a valid `2`-districting (domino tiling) of
`evenTriangle n` in `SimpleGraph.triangularLatticeGraph`. -/
theorem isDistricting_targetTiling (n : ℕ) :
    triangularLatticeGraph.IsDistricting (evenTriangle n) 2 (targetTiling n) := by
  rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff,
    targetTiling_parts, targetTilingParts_def]
  intro D hD
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hD
  exact isTriangularDomino_targetDominoAt p

/-- Every `evenTriangle n` has even cardinality. -/
theorem even_card_evenTriangle (n : ℕ) : Even (evenTriangle n).card :=
  (isTriangularDominoTiling_iff_isDistricting_two.mpr
    (isDistricting_targetTiling n)).even_card_region

/-- For every `n : ℕ`, the `2`-districting space of `evenTriangle n` is nonempty (witnessed by
`targetTiling n`). -/
theorem nonempty_districting_evenTriangle (n : ℕ) :
    Nonempty {P : Finpartition (evenTriangle n) //
      triangularLatticeGraph.IsDistricting (evenTriangle n) 2 P} :=
  ⟨⟨targetTiling n, isDistricting_targetTiling n⟩⟩

/-- The target dominoes of `targetTiling n` that lie in the rightmost two columns `x ≥ n - 2`
(i.e. outside `evenTriangle (n - 2)`). -/
def rightTwoTargetParts (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  targetTilingParts n \ targetTilingParts (n - 2)

/-- Definitional unfolding of `rightTwoTargetParts`. -/
theorem rightTwoTargetParts_def (n : ℕ) :
    rightTwoTargetParts n = targetTilingParts n \ targetTilingParts (n - 2) := by
  rfl

private lemma evenTriangle_sub_two_subset {n : ℕ} (hn : 2 ≤ n) :
    evenTriangle (n - 2) ⊆ evenTriangle n := by
  intro ⟨x, y⟩ hq
  rw [mem_evenTriangle] at hq ⊢
  dsimp only at hq ⊢
  simp only [ne_eq, Prod.mk.injEq] at hq ⊢
  omega

private lemma mem_evenTriangle_sub_two_iff_targetDominoAt {n : ℕ} {p : ℤ × ℤ} :
    p ∈ evenTriangle (n - 2) ↔ targetDominoAt p ∈ targetTilingParts (n - 2) := by
  constructor
  · intro hp2
    exact Finset.mem_image_of_mem _ hp2
  · intro hmem
    obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp hmem
    have hpq : p ∈ targetDominoAt q := by rw [hEq]; exact mem_self_targetDominoAt p
    exact targetDominoAt_subset_evenTriangle hq hpq

private lemma targetTilingParts_sub_two_subset {n : ℕ} (hn : 2 ≤ n) :
    targetTilingParts (n - 2) ⊆ targetTilingParts n := by
  intro D hD
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hD
  exact Finset.mem_image_of_mem _ (evenTriangle_sub_two_subset hn hq)

/-- Removing the union of `rightTwoTargetParts n` from `evenTriangle n` leaves
`evenTriangle (n - 2)` for every `n ≥ 2`, and the remaining parts of `targetTiling n` coincide with
`targetTilingParts (n - 2)`. -/
theorem evenTriangle_sdiff_rightTwoTarget_eq {n : ℕ} (hn : 2 ≤ n) :
    evenTriangle n \ (rightTwoTargetParts n).biUnion id = evenTriangle (n - 2) ∧
      targetTilingParts n \ rightTwoTargetParts n = targetTilingParts (n - 2) := by
  refine ⟨?_, sdiff_sdiff_eq_self (targetTilingParts_sub_two_subset hn)⟩
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, id_eq, rightTwoTargetParts]
  constructor
  · rintro ⟨hp, hnot⟩
    rw [mem_evenTriangle_sub_two_iff_targetDominoAt]
    by_contra hmem2
    exact hnot ⟨targetDominoAt p, ⟨Finset.mem_image_of_mem _ hp, hmem2⟩, mem_self_targetDominoAt p⟩
  · intro hp2
    refine ⟨evenTriangle_sub_two_subset hn hp2, ?_⟩
    rintro ⟨D, ⟨hDn, hDnot2⟩, hpD⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hDn
    have hq' := (mem_evenTriangle.mp hq).1
    rw [← targetDominoAt_eq_of_mem ⟨hq'.1, hq'.2.1⟩ hpD] at hDnot2
    exact hDnot2 (Finset.mem_image_of_mem _ hp2)

/-! ### 4. Small-Side Metagraph Classification (`n = 0, 1, 2, 3, 4`) -/

private lemma connected_of_card_le_two {R : Finset (ℤ × ℤ)} (hcard : R.card ≤ 2)
    (hne : Nonempty {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P}) :
    (triangularLatticeGraph.reComMetagraph R 2).Connected := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hsub : Subsingleton {P : Finpartition R // triangularLatticeGraph.IsDistricting R 2 P} := by
    refine ⟨fun ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦ Subtype.ext (Finpartition.ext ?_)⟩
    have hc₁ := hP₁.card_parts_mul
    have hc₂ := hP₂.card_parts_mul
    rcases (by omega : R.card = 0 ∨ R.card = 2) with h0 | h2
    · have hp₁ : P₁.parts = ∅ := Finset.card_eq_zero.mp (by omega)
      have hp₂ : P₂.parts = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hp₁, hp₂]
    · obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (show P₁.parts.card = 1 by omega)
      obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (show P₂.parts.card = 1 by omega)
      have hAR : A = R := by
        have hsup := P₁.sup_parts; rwa [hA, Finset.sup_singleton, id_eq] at hsup
      have hBR : B = R := by
        have hsup := P₂.sup_parts; rwa [hB, Finset.sup_singleton, id_eq] at hsup
      rw [hA, hB, hAR, hBR]
  exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨P₀, hP₀⟩⟩ }

/-- For `n = 0`, the ReCom metagraph of `evenTriangle 0` is connected. -/
theorem connected_evenTriangle_zero :
    (triangularLatticeGraph.reComMetagraph (evenTriangle 0) 2).Connected :=
  connected_of_card_le_two (by simp) (nonempty_districting_evenTriangle 0)

/-- For `n = 1`, `evenTriangle 1 = ∅` and its ReCom metagraph is connected (`main.tex:538-539`). -/
theorem connected_evenTriangle_one :
    (triangularLatticeGraph.reComMetagraph (evenTriangle 1) 2).Connected :=
  connected_of_card_le_two (by simp) (nonempty_districting_evenTriangle 1)

/-- For `n = 2`, `evenTriangle 2` is a single domino `{(0, 0), (1, 1)}` and its ReCom metagraph is
connected (`main.tex:540-541`). -/
theorem connected_evenTriangle_two :
    (triangularLatticeGraph.reComMetagraph (evenTriangle 2) 2).Connected :=
  connected_of_card_le_two (by rw [evenTriangle_two]; decide) (nonempty_districting_evenTriangle 2)

private def mkExplicitTiling (R : Finset (ℤ × ℤ)) (parts : Finset (Finset (ℤ × ℤ)))
    (hsub : ∀ D ∈ parts, D ⊆ R)
    (hex : ∀ p ∈ R, ∃ D ∈ parts, p ∈ D)
    (huniq : ∀ p ∈ R, ∀ D₁ ∈ parts, ∀ D₂ ∈ parts, p ∈ D₁ → p ∈ D₂ → D₁ = D₂)
    (hbot : ∅ ∉ parts) : Finpartition R :=
  Finpartition.ofExistsUnique parts hsub
    (fun p hp ↦ let ⟨D, hD, hpD⟩ := hex p hp
      ⟨D, ⟨hD, hpD⟩, fun E ⟨hE, hpE⟩ ↦ huniq p hp E hE D hD hpE hpD⟩)
    hbot

private lemma evenTriangle_three_eq :
    evenTriangle 3 = {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} := by
  ext ⟨x, y⟩
  simp only [mem_evenTriangle, Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.mk.injEq,
    Nat.cast_ofNat]
  omega

/-- For `n = 3`, `evenTriangle 3` has two locked domino tilings and its ReCom metagraph is
disconnected (`main.tex:542-543`, Figure 6). -/
theorem not_connected_evenTriangle_three :
    ¬ (triangularLatticeGraph.reComMetagraph (evenTriangle 3) 2).Connected := by
  let R3 : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)}
  rw [evenTriangle_three_eq]
  let ps1 : Finset (Finset (ℤ × ℤ)) :=
    {{(0, 0), (1, 1)}, {(1, 0), (2, 0)}, {(2, 1), (2, 2)}}
  let ps2 : Finset (Finset (ℤ × ℤ)) :=
    {{(0, 0), (1, 0)}, {(1, 1), (2, 2)}, {(2, 0), (2, 1)}}
  let P₁ : Finpartition R3 :=
    mkExplicitTiling R3 ps1 (by decide) (by decide) (by decide) (by decide)
  let P₂ : Finpartition R3 :=
    mkExplicitTiling R3 ps2 (by decide) (by decide) (by decide) (by decide)
  have hP₁ : triangularLatticeGraph.IsDistricting R3 2 P₁ := by
    rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff]
    intro D hD
    simp only [P₁, mkExplicitTiling, Finpartition.ofExistsUnique_parts, ps1, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  have hP₂ : triangularLatticeGraph.IsDistricting R3 2 P₂ := by
    rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff]
    intro D hD
    simp only [P₂, mkExplicitTiling, Finpartition.ofExistsUnique_parts, ps2, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  have hne : (⟨P₂, hP₂⟩ : {P : Finpartition R3 // triangularLatticeGraph.IsDistricting R3 2 P}) ≠
      ⟨P₁, hP₁⟩ := by
    intro h
    have hm : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) ∈ P₁.parts := by
      have h0 : ({(0, 0), (1, 0)} : Finset (ℤ × ℤ)) ∈ P₂.parts := by
        simp [P₂, mkExplicitTiling, ps2]
      rwa [congrArg (fun X ↦ X.1.parts) h] at h0
    simp only [P₁, mkExplicitTiling, Finpartition.ofExistsUnique_parts, ps1] at hm
    revert hm; decide
  have hlock : triangularLatticeGraph.IsLockedDistricting R3 2 ⟨P₁, hP₁⟩ := by
    rw [isLockedDistricting_iff_forall_not_adj]
    intro Q hadj
    obtain ⟨_, a, b, c, d, hab, hcd, hne_ab, hac, hbd, _⟩ := reComMetagraph_two_adj_iff.mp hadj
    simp only [P₁, mkExplicitTiling, Finpartition.ofExistsUnique_parts] at hab hcd
    have hab_sub : ({a, b} : Finset (ℤ × ℤ)) ⊆ R3 := fun x hx ↦ P₁.le (by
      simpa [P₁, mkExplicitTiling] using hab) hx
    have hcd_sub : ({c, d} : Finset (ℤ × ℤ)) ⊆ R3 := fun x hx ↦ P₁.le (by
      simpa [P₁, mkExplicitTiling] using hcd) hx
    have haR : a ∈ R3 := hab_sub (Finset.mem_insert_self a {b})
    have hbR : b ∈ R3 := hab_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hcR : c ∈ R3 := hcd_sub (Finset.mem_insert_self c {d})
    have hdR : d ∈ R3 := hcd_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    exact (by decide : ∀ a ∈ R3, ∀ b ∈ R3, ∀ c ∈ R3, ∀ d ∈ R3,
      ({a, b} : Finset (ℤ × ℤ)) ∈ ps1 → ({c, d} : Finset (ℤ × ℤ)) ∈ ps1 →
      ({a, b} : Finset (ℤ × ℤ)) ≠ {c, d} →
      triangularLatticeGraph.Adj a c → ¬ triangularLatticeGraph.Adj b d)
      a haR b hbR c hcR d hdR hab hcd hne_ab hac hbd
  exact hlock.not_connected ⟨⟨P₂, hP₂⟩, hne⟩

private lemma evenTriangle_four_eq :
    evenTriangle 4 =
      {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)} := by
  ext ⟨x, y⟩
  simp only [mem_evenTriangle, Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.mk.injEq,
    Nat.cast_ofNat]
  omega

private lemma preserve_comp_four
    (psA psB : Finset (Finset (ℤ × ℤ)))
    (hA : ∀ a ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ c ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ d ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ({a, b} : Finset (ℤ × ℤ)) ∈ psA → ({c, d} : Finset (ℤ × ℤ)) ∈ psA →
      ({a, b} : Finset (ℤ × ℤ)) ≠ {c, d} →
      triangularLatticeGraph.Adj a c → triangularLatticeGraph.Adj b d →
      ({a, c} : Finset (ℤ × ℤ)) ∈ psB ∧ ({b, d} : Finset (ℤ × ℤ)) ∈ psB ∧
        (∀ x ∈ psA, x ≠ {a, b} → x ≠ {c, d} → x ∈ psB))
    (hB : ∀ a ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ c ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ∀ d ∈ ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} : Finset (ℤ × ℤ)),
      ({a, b} : Finset (ℤ × ℤ)) ∈ psB → ({c, d} : Finset (ℤ × ℤ)) ∈ psB →
      ({a, b} : Finset (ℤ × ℤ)) ≠ {c, d} →
      triangularLatticeGraph.Adj a c → triangularLatticeGraph.Adj b d →
      ({a, c} : Finset (ℤ × ℤ)) ∈ psA ∧ ({b, d} : Finset (ℤ × ℤ)) ∈ psA ∧
        (∀ x ∈ psB, x ≠ {a, b} → x ≠ {c, d} → x ∈ psA))
    (hcA : psA.card = 5) (hcB : psB.card = 5)
    {Q Q' : {P : Finpartition {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} //
      triangularLatticeGraph.IsDistricting {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2),
        (3, 0), (3, 1), (3, 2), (3, 3)} 2 P}}
    (hQ : Q.1.parts = psA ∨ Q.1.parts = psB)
    (hadj : (triangularLatticeGraph.reComMetagraph _ 2).Adj Q Q') :
    Q'.1.parts = psA ∨ Q'.1.parts = psB := by
  let R4 : Finset (ℤ × ℤ) :=
    {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)}
  obtain ⟨_, a, b, c, d, hab, hcd, hne_ab, hac, hbd, hparts'⟩ := reComMetagraph_two_adj_iff.mp hadj
  have haR : a ∈ R4 := Q.1.le hab (Finset.mem_insert_self a {b})
  have hbR : b ∈ R4 := Q.1.le hab (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hcR : c ∈ R4 := Q.1.le hcd (Finset.mem_insert_self c {d})
  have hdR : d ∈ R4 := Q.1.le hcd (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hcQ' : Q'.1.parts.card = 5 := by
    have hm := Q'.2.card_parts_mul
    have hRcard : R4.card = 10 := by decide
    change Q'.1.parts.card * 2 = R4.card at hm
    omega
  rcases hQ with hQa | hQb
  · rw [hQa] at hab hcd hparts'
    obtain ⟨h1, h2, h3⟩ := hA a haR b hbR c hcR d hdR hab hcd hne_ab hac hbd
    have hsub : Q'.1.parts ⊆ psB := by
      rw [hparts']
      refine Finset.insert_subset h1 (Finset.insert_subset h2 fun x hx ↦ ?_)
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact h3 x hx.2.2 hx.2.1 hx.1
    exact .inr (Finset.eq_of_subset_of_card_le hsub (by omega))
  · rw [hQb] at hab hcd hparts'
    obtain ⟨h1, h2, h3⟩ := hB a haR b hbR c hcR d hdR hab hcd hne_ab hac hbd
    have hsub : Q'.1.parts ⊆ psA := by
      rw [hparts']
      refine Finset.insert_subset h1 (Finset.insert_subset h2 fun x hx ↦ ?_)
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact h3 x hx.2.2 hx.2.1 hx.1
    exact .inl (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- For `n = 4`, the ReCom metagraph of `evenTriangle 4` is disconnected (`main.tex:545-547`,
Figure 7): `targetTiling 4` and its unique diamond-flip partner form a `2`-element connected
component closed under all ReCom moves. -/
theorem not_connected_evenTriangle_four :
    ¬ (triangularLatticeGraph.reComMetagraph (evenTriangle 4) 2).Connected := by
  let R4 : Finset (ℤ × ℤ) :=
    {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)}
  rw [evenTriangle_four_eq]
  let psA : Finset (Finset (ℤ × ℤ)) :=
    {{(0, 0), (1, 1)}, {(1, 0), (2, 0)}, {(2, 1), (2, 2)}, {(3, 0), (3, 1)}, {(3, 2), (3, 3)}}
  let psB : Finset (Finset (ℤ × ℤ)) :=
    {{(0, 0), (1, 1)}, {(1, 0), (2, 0)}, {(2, 1), (3, 2)}, {(2, 2), (3, 3)}, {(3, 0), (3, 1)}}
  let ps2 : Finset (Finset (ℤ × ℤ)) :=
    {{(0, 0), (1, 0)}, {(1, 1), (2, 2)}, {(2, 0), (2, 1)}, {(3, 0), (3, 1)}, {(3, 2), (3, 3)}}
  let P₁ : Finpartition R4 :=
    mkExplicitTiling R4 psA (by decide) (by decide) (by decide) (by decide)
  let P₂ : Finpartition R4 :=
    mkExplicitTiling R4 ps2 (by decide) (by decide) (by decide) (by decide)
  have hP₁ : triangularLatticeGraph.IsDistricting R4 2 P₁ := by
    rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff]
    intro D hD
    simp only [P₁, mkExplicitTiling, Finpartition.ofExistsUnique_parts, psA, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  have hP₂ : triangularLatticeGraph.IsDistricting R4 2 P₂ := by
    rw [← isTriangularDominoTiling_iff_isDistricting_two, isTriangularDominoTiling_iff]
    intro D hD
    simp only [P₂, mkExplicitTiling, Finpartition.ofExistsUnique_parts, ps2, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl | rfl | rfl <;> exact isTriangularDomino_pair_iff.mpr (by decide)
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
  have hclosed : ∀ {X Y : {P : Finpartition R4 // triangularLatticeGraph.IsDistricting R4 2 P}}
      (_ : (triangularLatticeGraph.reComMetagraph R4 2).Walk X Y),
      (X.1.parts = psA ∨ X.1.parts = psB) → (Y.1.parts = psA ∨ Y.1.parts = psB) := by
    intro X Y q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      exact fun hX ↦ ih (preserve_comp_four psA psB (by decide) (by decide) (by decide)
        (by decide) hX hadj)
  have hmem := hclosed w (Or.inl (by simp [P₁, mkExplicitTiling]))
  change P₂.parts = psA ∨ P₂.parts = psB at hmem
  simp only [P₂, mkExplicitTiling, Finpartition.ofExistsUnique_parts] at hmem
  revert hmem; decide

end Papers.arxiv_2606_10152
