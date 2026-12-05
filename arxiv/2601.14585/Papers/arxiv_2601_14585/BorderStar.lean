module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.NumDiagonals
public import Papers.arxiv_2601_14585.DiagonalFlip
public import Papers.arxiv_2601_14585.FindLinkablePair

/-!
# Border Stars and Yielding a Border Star by Diagonal Flips

Formalization of the star family `S_v`, angle sequences, border stars `S^*(P, v)`, and
Proposition `prop_yield_border_star` from Section 3 of Tomoki Nakamigawa, *Star Decompositions of
a Cyclic Polygon* (`arXiv:2601.14585`), proved unconditionally under standard Lean axioms.

## Main declarations

- `CyclicPolygon.IsStarAtVertex`:
  the family of stars in some star decomposition of `P` containing the polygon edge `(P.prev v, v)`.
- `CyclicPolygon.starVertex`, `CyclicPolygon.oddAngleEntry`, `CyclicPolygon.evenAngleEntry`,
  `CyclicPolygon.starAngleSeq`, `CyclicPolygon.borderAngleSeq`:
  canonical vertex traversal from `P.prev v` and the full and border-star angle sequences.
- `CyclicPolygon.IsBorderCandidate`, `CyclicPolygon.IsBorderStar`,
  `CyclicPolygon.IsBorderStar.unique`:
  border-star candidates, lexicographic minimality defining `S^*(P, v)`, and uniqueness.
- `CyclicPolygon.prop_yield_border_star`,
  `CyclicPolygon.exists_unique_borderStar_of_maximalStarDecomp`:
  every maximal star decomposition can be transformed by finitely many maximal diagonal flips into
  one containing the unique border star `S^*(P, v)` at a minimal edge `(u, v)`.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 3):
  - Star family `S_v` and border star `S^*(P, v)`:
    `CyclicPolygon.IsStarAtVertex`, `CyclicPolygon.borderAngleSeq`,
    `CyclicPolygon.IsBorderCandidate`, `CyclicPolygon.IsBorderStar`.
  - Angle sequence `(\theta_1, \dots, \theta_{2\ell})`:
    `CyclicPolygon.oddAngleEntry`, `CyclicPolygon.evenAngleEntry`, `CyclicPolygon.starAngleSeq`.
  - Proposition \ref{prop_yield_border_star}:
    `CyclicPolygon.prop_yield_border_star`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set
open scoped EuclideanGeometry

namespace CyclicPolygon

section LexHelpers

private lemma lex_irrefl : ∀ (L : List ℝ), ¬ List.Lex (· < ·) L L
  | [], h => by cases h
  | _ :: t, h => by
    cases h with
    | rel hlt => exact lt_irrefl _ hlt
    | cons ht => exact lex_irrefl t ht

private lemma lex_trans : ∀ {L₁ L₂ L₃ : List ℝ},
    List.Lex (· < ·) L₁ L₂ → List.Lex (· < ·) L₂ L₃ → List.Lex (· < ·) L₁ L₃
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h12, List.Lex.rel h23 => List.Lex.rel (h12.trans h23)
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h12, List.Lex.cons _ => List.Lex.rel h12
  | _ :: _, _ :: _, _ :: _, List.Lex.cons _, List.Lex.rel h23 => List.Lex.rel h23
  | _ :: _, _ :: _, _ :: _, List.Lex.cons h12, List.Lex.cons h23 =>
      List.Lex.cons (lex_trans h12 h23)

private lemma lex_trichotomous : ∀ (L₁ L₂ : List ℝ),
    L₁ = L₂ ∨ List.Lex (· < ·) L₁ L₂ ∨ List.Lex (· < ·) L₂ L₁
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inr (Or.inl List.Lex.nil)
  | _ :: _, [] => Or.inr (Or.inr List.Lex.nil)
  | a :: t₁, b :: t₂ => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inr (Or.inl (List.Lex.rel hlt))
    · rcases lex_trichotomous t₁ t₂ with rfl | h12 | h21
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (List.Lex.cons h12))
      · exact Or.inr (Or.inr (List.Lex.cons h21))
    · exact Or.inr (Or.inr (List.Lex.rel hgt))

private lemma lex_of_first_diff : ∀ {L₁ L₂ : List ℝ} {i : ℕ}
    (h1 : i < L₁.length) (h2 : i < L₂.length),
    (∀ j (hj : j < i), L₁[j]'(hj.trans h1) = L₂[j]'(hj.trans h2)) →
    L₁[i]'h1 < L₂[i]'h2 → List.Lex (· < ·) L₁ L₂
  | [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h2, _, _ => by simp at h2
  | a :: t₁, b :: t₂, 0, _, _, _, hlt => List.Lex.rel hlt
  | a :: t₁, b :: t₂, i + 1, h1, h2, hpref, hlt => by
    have hab : a = b := hpref 0 (Nat.zero_lt_succ i)
    subst hab
    exact List.Lex.cons (lex_of_first_diff (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
      (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma lt_of_lex_of_first_diff : ∀ {L₁ L₂ : List ℝ} {i : ℕ}
    (h1 : i < L₁.length) (h2 : i < L₂.length),
    List.Lex (· < ·) L₁ L₂ →
    (∀ j (hj : j < i), L₁[j]'(hj.trans h1) = L₂[j]'(hj.trans h2)) →
    L₁[i]'h1 ≠ L₂[i]'h2 → L₁[i]'h1 < L₂[i]'h2
  | [], _, _, h1, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h2, _, _, _ => by simp at h2
  | a :: t₁, b :: t₂, 0, _, _, hlex, _, hne => by
    cases hlex with
    | rel hlt => exact hlt
    | cons _ => exact (hne rfl).elim
  | a :: t₁, b :: t₂, i + 1, h1, h2, hlex, hpref, hne => by
    have hab : a = b := hpref 0 (Nat.zero_lt_succ i)
    subst hab
    cases hlex with
    | rel hlt => exact (lt_irrefl _ hlt).elim
    | cons htail =>
      exact lt_of_lex_of_first_diff (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        htail (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hne

private lemma exists_min_lex {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → List ℝ) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ List.Lex (· < ·) (f b) (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert x t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨x, Finset.mem_singleton_self x, fun b hb ↦ by
        rw [Finset.mem_singleton.mp hb]; exact lex_irrefl _⟩
    · obtain ⟨a, hat, hmin⟩ := ih ht
      rcases lex_trichotomous (f x) (f a) with heq | hxa | hax
      · refine ⟨a, Finset.mem_insert_of_mem hat, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with hbx | hbt
        · rw [hbx, heq]; exact lex_irrefl _
        · exact hmin b hbt
      · refine ⟨x, Finset.mem_insert_self x t, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with hbx | hbt
        · rw [hbx]; exact lex_irrefl _
        · exact fun hbx ↦ hmin b hbt (lex_trans hbx hxa)
      · refine ⟨a, Finset.mem_insert_of_mem hat, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with hbx | hbt
        · rw [hbx]; exact fun hxa' ↦ lex_irrefl _ (lex_trans hxa' hax)
        · exact hmin b hbt

end LexHelpers

section BorderStarDefs

/-- A cyclic polygon `S` belongs to the star family `S_v` at `v ∈ P.vertices` if `S` is a star of
some star decomposition of `P` containing the polygon edge `(P.prev v, v)`. -/
def IsStarAtVertex (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) : Prop :=
  v ∈ P.vertices ∧ (∃ D : Finset (Sym2 Circle), P.IsStarDecomp D ∧ S ∈ P.starDecompStars D) ∧
    (P.prev v, v) ∈ S.edges

/-- Definitional equation for `CyclicPolygon.IsStarAtVertex`. -/
lemma isStarAtVertex_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    P.IsStarAtVertex v S = (v ∈ P.vertices ∧
      (∃ D : Finset (Sym2 Circle), P.IsStarDecomp D ∧ S ∈ P.starDecompStars D) ∧
      (P.prev v, v) ∈ S.edges) := by rw [IsStarAtVertex]

/-- Characterization of `CyclicPolygon.IsStarAtVertex`. -/
@[simp, grind =]
lemma isStarAtVertex_iff {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon} :
    P.IsStarAtVertex v S ↔ v ∈ P.vertices ∧
      (∃ D : Finset (Sym2 Circle), P.IsStarDecomp D ∧ S ∈ P.starDecompStars D) ∧
      (P.prev v, v) ∈ S.edges := by rw [isStarAtVertex_def]

/-- Any star in `S_v` is a star polygon. -/
lemma IsStarAtVertex.isStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) : S.IsStar := by
  obtain ⟨_, ⟨D, hD, hSD⟩, _⟩ := isStarAtVertex_iff.mp h
  exact hD.star_of_mem hSD

/-- For any star `S ∈ S_v`, the predecessor `P.prev v` is a vertex of `S`. -/
lemma IsStarAtVertex.prev_mem {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) : P.prev v ∈ S.vertices :=
  (S.edges_subset _ (isStarAtVertex_iff.mp h).2.2).1

/-- For any star `S ∈ S_v`, the vertex `v` belongs to `S.vertices`. -/
lemma IsStarAtVertex.mem {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) : v ∈ S.vertices :=
  (S.edges_subset _ (isStarAtVertex_iff.mp h).2.2).2

/-- The `i`-th vertex along the cycle of `S` starting from `v_0 = P.prev v` (so `v_1 = v` whenever
`(P.prev v, v) ∈ S.edges`). -/
noncomputable def starVertex (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    Circle := S.next^[i] (P.prev v)

/-- Definitional equation for `CyclicPolygon.starVertex`. -/
lemma starVertex_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    starVertex P v S i = S.next^[i] (P.prev v) := by rw [starVertex]

/-- At index `0`, `starVertex P v S 0 = P.prev v`. -/
@[simp, grind =]
lemma starVertex_zero (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    starVertex P v S 0 = P.prev v := by rw [starVertex_def, Function.iterate_zero, id_eq]

/-- Successor step of `starVertex`. -/
lemma starVertex_succ (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    starVertex P v S (i + 1) = S.next (starVertex P v S i) := by
  rw [starVertex_def, starVertex_def, Function.iterate_succ_apply']

/-- At index `1`, `starVertex P v S 1 = v` whenever `(P.prev v, v) ∈ S.edges`. -/
lemma starVertex_one {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : (P.prev v, v) ∈ S.edges) : starVertex P v S 1 = v := by
  rw [starVertex_succ, starVertex_zero]; exact (eq_next_of_edge_mem h).symm

/-- Every `starVertex P v S i` belongs to `S.vertices` when `P.prev v ∈ S.vertices`. -/
lemma starVertex_mem {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hv : P.prev v ∈ S.vertices) (i : ℕ) : starVertex P v S i ∈ S.vertices := by
  induction i with
  | zero => simpa only [starVertex_zero] using hv
  | succ _ ih => rw [starVertex_succ]; exact S.next_mem ih

/-- Every consecutive pair `(starVertex P v S i, starVertex P v S (i + 1))` is an edge of `S`. -/
lemma starVertex_edge_mem {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hv : P.prev v ∈ S.vertices) (i : ℕ) :
    (starVertex P v S i, starVertex P v S (i + 1)) ∈ S.edges := by
  rw [starVertex_succ]; exact S.next_edge_mem (starVertex_mem hv i)

/-- Predecessor of `starVertex P v S (i + 1)` in `S` is `starVertex P v S i`. -/
lemma prev_starVertex_succ {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hv : P.prev v ∈ S.vertices) (i : ℕ) :
    S.prev (starVertex P v S (i + 1)) = starVertex P v S i := by
  rw [starVertex_succ]; exact S.prev_next (starVertex_mem hv i)

/-- For a `k`-star `S` containing `P.prev v`, `starVertex` returns to `P.prev v` at step
`2 * k + 1` and not earlier. -/
lemma starVertex_period {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon} {k : ℕ}
    (hS : S.IsKStar k) (hv : P.prev v ∈ S.vertices) :
    starVertex P v S (2 * k + 1) = P.prev v ∧
      ∀ m, 0 < m → m < 2 * k + 1 → starVertex P v S m ≠ P.prev v := by
  have hper := IsStar.next_iterate_card ⟨k, hS⟩ hv
  rw [hS.2.1] at hper
  simpa only [starVertex_def] using hper

/-- Odd-index angle entry `θ_i = ∠ u_{i-1} u_i u_i^+ - ∠ u_{i-1} u_i u_{i+1}` of the angle
sequence of a star `S ∈ S_v`. -/
noncomputable def oddAngleEntry (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) : ℝ :=
  ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ) (P.next (starVertex P v S i) : ℂ) -
    ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ) (starVertex P v S (i + 1) : ℂ)

/-- Definitional equation for `CyclicPolygon.oddAngleEntry`. -/
lemma oddAngleEntry_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    oddAngleEntry P v S i =
      ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ)
        (P.next (starVertex P v S i) : ℂ) -
      ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ)
        (starVertex P v S (i + 1) : ℂ) := by rw [oddAngleEntry]

/-- Even-index angle entry `θ_i = ∠ u_{i-1} u_i u_{i+1}` of the angle sequence of a star
`S ∈ S_v`. -/
noncomputable def evenAngleEntry (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    ℝ :=
  ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ) (starVertex P v S (i + 1) : ℂ)

/-- Definitional equation for `CyclicPolygon.evenAngleEntry`. -/
lemma evenAngleEntry_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (i : ℕ) :
    evenAngleEntry P v S i =
      ∠ (starVertex P v S (i - 1) : ℂ) (starVertex P v S i : ℂ)
        (starVertex P v S (i + 1) : ℂ) := by rw [evenAngleEntry]

/-- The full angle sequence `(θ_1, θ_2, ..., θ_{2ℓ})` of a star `S ∈ S_v` of `2ℓ + 1` vertices. -/
noncomputable def starAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) : List ℝ :=
  List.ofFn fun j : Fin (S.vertices.card - 1) ↦
    if Odd (j.1 + 1) then oddAngleEntry P v S (j.1 + 1) else evenAngleEntry P v S (j.1 + 1)

/-- Definitional equation for `CyclicPolygon.starAngleSeq`. -/
lemma starAngleSeq_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    starAngleSeq P v S = List.ofFn fun j : Fin (S.vertices.card - 1) ↦
      if Odd (j.1 + 1) then oddAngleEntry P v S (j.1 + 1)
      else evenAngleEntry P v S (j.1 + 1) := by rw [starAngleSeq]

/-- Length of `starAngleSeq P v S`. -/
@[simp]
lemma length_starAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    (starAngleSeq P v S).length = S.vertices.card - 1 := by
  rw [starAngleSeq_def, List.length_ofFn]

/-- Entry formula for `starAngleSeq P v S`. -/
lemma getElem_starAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (j : ℕ)
    (hj : j < (starAngleSeq P v S).length) :
    (starAngleSeq P v S)[j] =
      if Odd (j + 1) then oddAngleEntry P v S (j + 1) else evenAngleEntry P v S (j + 1) := by
  simp only [starAngleSeq_def, List.getElem_ofFn]

/-- The border-star angle sequence `(∠ v_1 v_2 v_3, ∠ v_3 v_4 v_5, ..., ∠ v_{2k-1} v_{2k} v_0)` of
a `k`-star `S ∈ S_v`. -/
noncomputable def borderAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) : List ℝ :=
  List.ofFn fun m : Fin S.rotationNumber ↦ evenAngleEntry P v S (2 * (m.1 + 1))

/-- Definitional equation for `CyclicPolygon.borderAngleSeq`. -/
lemma borderAngleSeq_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    borderAngleSeq P v S =
      List.ofFn fun m : Fin S.rotationNumber ↦ evenAngleEntry P v S (2 * (m.1 + 1)) := by
  rw [borderAngleSeq]

/-- Length of `borderAngleSeq P v S`. -/
@[simp]
lemma length_borderAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    (borderAngleSeq P v S).length = S.rotationNumber := by
  rw [borderAngleSeq_def, List.length_ofFn]

/-- Entry formula for `borderAngleSeq P v S`. -/
lemma getElem_borderAngleSeq (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) (m : ℕ)
    (hm : m < (borderAngleSeq P v S).length) :
    (borderAngleSeq P v S)[m] = evenAngleEntry P v S (2 * (m + 1)) := by
  simp only [borderAngleSeq_def, List.getElem_ofFn]

/-- A star `S ∈ S_v` is a *border-star candidate* at `v` if all odd-starting edges
`(v_{2i-1}, v_{2i})` (`1 ≤ i ≤ k`) belong to `P.edges`. -/
def IsBorderCandidate (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) : Prop :=
  P.IsStarAtVertex v S ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ S.rotationNumber →
      (starVertex P v S (2 * i - 1), starVertex P v S (2 * i)) ∈ P.edges

/-- Definitional equation for `CyclicPolygon.IsBorderCandidate`. -/
lemma isBorderCandidate_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    P.IsBorderCandidate v S = (P.IsStarAtVertex v S ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ S.rotationNumber →
        (starVertex P v S (2 * i - 1), starVertex P v S (2 * i)) ∈ P.edges) := by
  rw [IsBorderCandidate]

/-- Characterization of `CyclicPolygon.IsBorderCandidate`. -/
@[simp, grind =]
lemma isBorderCandidate_iff {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon} :
    P.IsBorderCandidate v S ↔ P.IsStarAtVertex v S ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ S.rotationNumber →
        (starVertex P v S (2 * i - 1), starVertex P v S (2 * i)) ∈ P.edges := by
  rw [isBorderCandidate_def]

/-- A border-star candidate belongs to `S_v`. -/
lemma IsBorderCandidate.isStarAtVertex {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsBorderCandidate v S) : P.IsStarAtVertex v S := (isBorderCandidate_iff.mp h).1

/-- A star `S` is the *border star* `S^*(P, v)` with respect to `P` and `v` if `S` is a
border-star candidate at `v` whose border angle sequence is strictly lexicographically smallest
among all border-star candidates at `v`. -/
def IsBorderStar (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) : Prop :=
  P.IsBorderCandidate v S ∧
    ∀ S' : CyclicPolygon, P.IsBorderCandidate v S' → S' ≠ S →
      List.Lex (· < ·) (borderAngleSeq P v S) (borderAngleSeq P v S')

/-- Definitional equation for `CyclicPolygon.IsBorderStar`. -/
lemma isBorderStar_def (P : CyclicPolygon) (v : Circle) (S : CyclicPolygon) :
    P.IsBorderStar v S = (P.IsBorderCandidate v S ∧
      ∀ S' : CyclicPolygon, P.IsBorderCandidate v S' → S' ≠ S →
        List.Lex (· < ·) (borderAngleSeq P v S) (borderAngleSeq P v S')) := by rw [IsBorderStar]

/-- Characterization of `CyclicPolygon.IsBorderStar`. -/
@[simp, grind =]
lemma isBorderStar_iff {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon} :
    P.IsBorderStar v S ↔ P.IsBorderCandidate v S ∧
      ∀ S' : CyclicPolygon, P.IsBorderCandidate v S' → S' ≠ S →
        List.Lex (· < ·) (borderAngleSeq P v S) (borderAngleSeq P v S') := by
  rw [isBorderStar_def]

/-- A border star is a border-star candidate. -/
lemma IsBorderStar.isBorderCandidate {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsBorderStar v S) : P.IsBorderCandidate v S := (isBorderStar_iff.mp h).1

/-- Uniqueness of the border star `S^*(P, v)`. -/
theorem IsBorderStar.unique {P : CyclicPolygon} {v : Circle} {S₁ S₂ : CyclicPolygon}
    (h₁ : P.IsBorderStar v S₁) (h₂ : P.IsBorderStar v S₂) : S₁ = S₂ := by
  by_contra hne
  exact lex_irrefl _ (lex_trans ((isBorderStar_iff.mp h₁).2 S₂ h₂.isBorderCandidate (Ne.symm hne))
    ((isBorderStar_iff.mp h₂).2 S₁ h₁.isBorderCandidate hne))

end BorderStarDefs

section AngleFormulas

private lemma angleDiff_eq_zero_iff' {x y : Circle} : Circle.angleDiff x y = 0 ↔ y = x :=
  ⟨fun h ↦ by
     by_contra hne
     exact Circle.angleDiff_ne_of_ne hne (h.trans (Circle.angleDiff_self' x).symm),
   fun h ↦ h ▸ Circle.angleDiff_self' x⟩

private lemma angleDiff_pos_of_ne' {x y : Circle} (hne : y ≠ x) : 0 < Circle.angleDiff x y :=
  lt_of_le_of_ne (Circle.angleDiff_nonneg x y) (Ne.symm (mt angleDiff_eq_zero_iff'.mp hne))

private lemma angleDiff_right_inj' {x y c : Circle}
    (h : Circle.angleDiff x c = Circle.angleDiff y c) : x = y := by
  have hx : Circle.exp (Circle.angleDiff x c) * x = c := Circle.exp_angleDiff_mul
  have hy : Circle.exp (Circle.angleDiff y c) * y = c := Circle.exp_angleDiff_mul
  rw [h] at hx
  exact mul_left_cancel (hx.trans hy.symm)

private lemma angleDiff_eq_of_exp_mul' {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : Circle.exp θ * x = y) : Circle.angleDiff x y = θ := by
  have heq : Circle.exp (Circle.angleDiff x y) = Circle.exp θ :=
    mul_right_cancel ((Circle.exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private lemma areOverlapped_of_triple_next' {x₁ v z₁ x₂ z₂ : Circle}
    (h : Circle.IsStrictCyclicTriple z₁ z₂ x₁) (hne : x₂ ≠ z₂) :
    AreOverlapped x₁ v z₁ x₂ v z₂ := by
  rw [areOverlapped_iff_endpoints]
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hx₁₂
  · exact Or.inl rfl
  · rcases Circle.isStrictCyclicTriple_or_swap_of_ne h.ne_two_three hx₁₂ hne with h1 | h1
    · exact Or.inr (Or.inl h1)
    · have hlt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h
      have h2 := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt.2).mp h1
      exact Or.inr (Or.inr (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨by linarith, h2.2⟩))

/-- Inscribed-angle formula for `evenAngleEntry`:
`evenAngleEntry P v S i = Circle.angleDiff u_{i+1} u_{i-1} / 2`. -/
lemma evenAngleEntry_eq_angleDiff_div_two {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hv : P.prev v ∈ S.vertices) {i : ℕ} (hi : 1 ≤ i) :
    evenAngleEntry P v S i =
      Circle.angleDiff (starVertex P v S (i + 1)) (starVertex P v S (i - 1)) / 2 := by
  rw [evenAngleEntry_def]
  have h1 : (starVertex P v S (i - 1), starVertex P v S i) ∈ S.edges := by
    have heq : i - 1 + 1 = i := by omega
    simpa only [heq] using starVertex_edge_mem hv (i - 1)
  exact Circle.euclideanAngle_eq_angleDiff_div_two
    (S.anticlockwise _ _ _ h1 (starVertex_edge_mem hv i))

/-- Every `evenAngleEntry` at `i ≥ 1` is strictly positive. -/
lemma evenAngleEntry_pos {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hv : P.prev v ∈ S.vertices) {i : ℕ} (hi : 1 ≤ i) :
    0 < evenAngleEntry P v S i := by
  rw [evenAngleEntry_eq_angleDiff_div_two hv hi]
  have h1 : (starVertex P v S (i - 1), starVertex P v S i) ∈ S.edges := by
    have heq : i - 1 + 1 = i := by omega
    simpa only [heq] using starVertex_edge_mem hv (i - 1)
  have hne : starVertex P v S (i - 1) ≠ starVertex P v S (i + 1) :=
    (S.anticlockwise _ _ _ h1 (starVertex_edge_mem hv i)).ne_three_one.symm
  linarith [angleDiff_pos_of_ne' hne]

/-- Inscribed-angle formula for `oddAngleEntry`: for any star `S` in a star decomposition `D` of
`P`, `oddAngleEntry P v S i = Circle.angleDiff (P.next u_i) u_{i+1} / 2`. -/
lemma oddAngleEntry_eq_angleDiff_div_two_of_decomp {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {v : Circle} {S : CyclicPolygon}
    (hS : S ∈ P.starDecompStars D) (hv : P.prev v ∈ S.vertices) {i : ℕ} (hi : 1 ≤ i) :
    oddAngleEntry P v S i =
      Circle.angleDiff (P.next (starVertex P v S i)) (starVertex P v S (i + 1)) / 2 := by
  rw [oddAngleEntry_def]
  set u_prev := starVertex P v S (i - 1)
  set u := starVertex P v S i
  set u_next := starVertex P v S (i + 1)
  have h1 : (u_prev, u) ∈ S.edges := by
    have heq : i - 1 + 1 = i := by omega
    simpa only [u_prev, u, heq] using starVertex_edge_mem hv (i - 1)
  have h2 : (u, u_next) ∈ S.edges := starVertex_edge_mem hv i
  have h1_all : (u_prev, u) ∈ P.allEdges D := hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hS, h1⟩
  have h2_all : (u, u_next) ∈ P.allEdges D := hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hS, h2⟩
  have hu_P : u ∈ P.vertices := (mem_vertices_of_mem_allEdges hD.1 h2_all).1
  have hang_P := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hu_P).rotate
  have htr_prev : Circle.IsStrictCyclicTriple u_prev u (P.next u) := by
    rcases mem_allEdges_iff.mp h1_all with h1P | h1D
    · rw [eq_prev_of_edge_mem h1P]; exact P.prev_vertex_next_isStrictCyclicTriple hu_P
    · have hlink : P.IsLinkable u_prev u :=
        isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
          (hD.1 ((mem_directedDiags_of_subset hD.1).mp h1D)))
      have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang_P.2).mp hlink.2.2.2
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hang_P.1, hio.1⟩).rotate.rotate
  have htr_S : Circle.IsStrictCyclicTriple u_prev u u_next := S.anticlockwise _ _ _ h1 h2
  rw [Circle.euclideanAngle_eq_angleDiff_div_two htr_prev,
    Circle.euclideanAngle_eq_angleDiff_div_two htr_S]
  rcases eq_or_ne u_next (P.next u) with hEq | hNe
  · rw [hEq, Circle.angleDiff_self', sub_self, zero_div]
  · have h2D : (u, u_next) ∈ directedDiags D :=
      (mem_allEdges_iff.mp h2_all).resolve_left fun hP ↦ hNe (eq_next_of_edge_mem hP)
    have hlink : P.IsLinkable u u_next :=
      isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
        (hD.1 ((mem_directedDiags_of_subset hD.1).mp h2D)))
    have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang_P.2).mp hlink.2.2.1
    have hS_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_S.rotate
    have hnu_lt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hio.1.trans hS_lt.2)).mpr
        ⟨hio.1, hS_lt.2⟩)
    have hsub := Circle.angleDiff_eq_sub_of_le (u := P.next u) (a := u_next) (b := u_prev)
      hnu_lt.2.le
    linarith

/-- Inscribed-angle formula for `oddAngleEntry` on any star in `S_v`. -/
lemma oddAngleEntry_eq_angleDiff_div_two {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) {i : ℕ} (hi : 1 ≤ i) :
    oddAngleEntry P v S i =
      Circle.angleDiff (P.next (starVertex P v S i)) (starVertex P v S (i + 1)) / 2 := by
  obtain ⟨_, ⟨D, hD, hSD⟩, _⟩ := isStarAtVertex_iff.mp h
  exact oddAngleEntry_eq_angleDiff_div_two_of_decomp hD hSD h.prev_mem hi

/-- Every `oddAngleEntry` of a star in `S_v` is nonnegative. -/
lemma oddAngleEntry_nonneg {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) {i : ℕ} (hi : 1 ≤ i) :
    0 ≤ oddAngleEntry P v S i := by
  rw [oddAngleEntry_eq_angleDiff_div_two h hi]
  linarith [Circle.angleDiff_nonneg (P.next (starVertex P v S i)) (starVertex P v S (i + 1))]

/-- An `oddAngleEntry` of a star in `S_v` vanishes if and only if the edge `(u_i, u_{i+1})` belongs
to `P.edges`. -/
lemma oddAngleEntry_eq_zero_iff {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) {i : ℕ} (hi : 1 ≤ i) :
    oddAngleEntry P v S i = 0 ↔ (starVertex P v S i, starVertex P v S (i + 1)) ∈ P.edges := by
  obtain ⟨_, ⟨D, hD, hSD⟩, _⟩ := isStarAtVertex_iff.mp h
  rw [oddAngleEntry_eq_angleDiff_div_two_of_decomp hD hSD h.prev_mem hi, div_eq_zero_iff]
  have hu_P : starVertex P v S i ∈ P.vertices := by
    have he : (starVertex P v S i, starVertex P v S (i + 1)) ∈ P.allEdges D :=
      hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hSD, starVertex_edge_mem h.prev_mem i⟩
    exact (mem_vertices_of_mem_allEdges hD.1 he).1
  simp only [OfNat.ofNat_ne_zero, or_false, angleDiff_eq_zero_iff']
  exact ⟨fun heq ↦ heq ▸ P.next_edge_mem hu_P, fun hP ↦ eq_next_of_edge_mem hP⟩

end AngleFormulas

section LexUniqueness

private lemma next_iterate_mod {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k) {a : Circle}
    (ha : a ∈ S.vertices) (m : ℕ) :
    S.next^[m % (2 * k + 1)] a = S.next^[m] a := by
  have hper := (IsStar.next_iterate_card ⟨k, hS⟩ ha).1
  rw [hS.2.1] at hper
  have hmul : ∀ q : ℕ, S.next^[q * (2 * k + 1)] a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  conv_rhs =>
    rw [← Nat.mod_add_div m (2 * k + 1), Function.iterate_add_apply, Nat.mul_comm (2 * k + 1), hmul]

private lemma edges_eq_of_starVertex_eq {P : CyclicPolygon} {v : Circle} {S₁ S₂ : CyclicPolygon}
    {k : ℕ} (hS₁ : S₁.IsKStar k) (hS₂ : S₂.IsKStar k)
    (hv₁ : P.prev v ∈ S₁.vertices) (hv₂ : P.prev v ∈ S₂.vertices)
    (hagree : ∀ t ≤ 2 * k + 1, starVertex P v S₁ t = starVertex P v S₂ t) : S₁ = S₂ := by
  have hsub : S₁.edges ⊆ S₂.edges := by
    intro e he
    obtain ⟨m, hm⟩ := hS₁.transitive_next hv₁ (S₁.edges_subset e he).1
    set r := m % (2 * k + 1)
    have hr : r < 2 * k + 1 := Nat.mod_lt m (by omega)
    have he1 : e.1 = starVertex P v S₁ r := by
      rw [starVertex_def, next_iterate_mod hS₁ hv₁ m, hm]
    have he2 : e.2 = starVertex P v S₁ (r + 1) := by
      rw [starVertex_succ, ← he1]; exact eq_next_of_edge_mem he
    have he_eq : e = (starVertex P v S₂ r, starVertex P v S₂ (r + 1)) := by
      rw [← hagree r (by omega), ← hagree (r + 1) (by omega)]; exact Prod.ext he1 he2
    rw [he_eq]; exact starVertex_edge_mem hv₂ r
  have hcard_e : S₁.edges.card = S₂.edges.card := by
    rw [S₁.card_edges_eq, S₂.card_edges_eq, hS₁.2.1, hS₂.2.1]
  have hedges : S₁.edges = S₂.edges := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_e.symm)
  have hverts : S₁.vertices = S₂.vertices := by
    ext x
    exact ⟨fun hx ↦ (S₂.edges_subset _ (hedges ▸ S₁.next_edge_mem hx)).1,
      fun hx ↦ (S₁.edges_subset _ (hedges.symm ▸ S₂.next_edge_mem hx)).1⟩
  exact CyclicPolygon.ext hverts hedges

/-- For any two distinct stars `S₁, S₂ ∈ S_v`, there is a first index
`1 ≤ i ≤ min (2 * k₁) (2 * k₂)` where `starVertex P v S₁ (i + 1) ≠ starVertex P v S₂ (i + 1)`. -/
lemma exists_first_diff_starVertex {P : CyclicPolygon} {v : Circle} {S₁ S₂ : CyclicPolygon}
    (h₁ : P.IsStarAtVertex v S₁) (h₂ : P.IsStarAtVertex v S₂) (hne : S₁ ≠ S₂) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ min (2 * S₁.rotationNumber) (2 * S₂.rotationNumber) ∧
      (∀ t ≤ i, starVertex P v S₁ t = starVertex P v S₂ t) ∧
      starVertex P v S₁ (i + 1) ≠ starVertex P v S₂ (i + 1) := by
  classical
  obtain ⟨k₁, hS₁⟩ := h₁.isStar
  obtain ⟨k₂, hS₂⟩ := h₂.isStar
  have hr₁ : S₁.rotationNumber = k₁ := hS₁.rotationNumber_eq
  have hr₂ : S₂.rotationNumber = k₂ := hS₂.rotationNumber_eq
  have h0 : starVertex P v S₁ 0 = starVertex P v S₂ 0 := by simp
  have h1 : starVertex P v S₁ 1 = starVertex P v S₂ 1 := by
    rw [starVertex_one (isStarAtVertex_iff.mp h₁).2.2,
      starVertex_one (isStarAtVertex_iff.mp h₂).2.2]
  have hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ min (2 * k₁) (2 * k₂) ∧
      starVertex P v S₁ (i + 1) ≠ starVertex P v S₂ (i + 1) := by
    by_contra hall
    push Not at hall
    have hall_le : ∀ t ≤ min (2 * k₁) (2 * k₂) + 1,
        starVertex P v S₁ t = starVertex P v S₂ t := by
      intro t ht
      match t with
      | 0 => exact h0
      | 1 => exact h1
      | r + 2 => exact hall (r + 1) (by omega) (by omega)
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
      · exfalso
        have heq_p := hall_le (2 * k₁ + 1) (by omega)
        rw [(starVertex_period hS₁ h₁.prev_mem).1] at heq_p
        exact (starVertex_period hS₂ h₂.prev_mem).2 (2 * k₁ + 1) (by omega) (by omega) heq_p.symm
      · exact heq
      · exfalso
        have heq_p := hall_le (2 * k₂ + 1) (by omega)
        rw [(starVertex_period hS₂ h₂.prev_mem).1] at heq_p
        exact (starVertex_period hS₁ h₁.prev_mem).2 (2 * k₂ + 1) (by omega) (by omega) heq_p
    subst hk_eq
    exact hne (edges_eq_of_starVertex_eq hS₁ hS₂ h₁.prev_mem h₂.prev_mem
      (fun t ht ↦ hall_le t (by omega)))
  let i := Nat.find hex
  obtain ⟨hi1, hi_le, hi_ne⟩ := Nat.find_spec hex
  refine ⟨i, hi1, by rw [hr₁, hr₂]; exact hi_le, fun t ht ↦ ?_, hi_ne⟩
  match t with
  | 0 => exact h0
  | 1 => exact h1
  | r + 2 =>
    by_contra hdiff
    have hle := Nat.find_min' hex ⟨by omega, by omega, hdiff⟩
    omega

/-- The full angle sequence `starAngleSeq P v` is injective on `S_v`. -/
theorem starAngleSeq_ne_of_ne {P : CyclicPolygon} {v : Circle} {S₁ S₂ : CyclicPolygon}
    (h₁ : P.IsStarAtVertex v S₁) (h₂ : P.IsStarAtVertex v S₂) (hne : S₁ ≠ S₂) :
    starAngleSeq P v S₁ ≠ starAngleSeq P v S₂ := by
  obtain ⟨k₁, hS₁⟩ := h₁.isStar
  obtain ⟨k₂, hS₂⟩ := h₂.isStar
  obtain ⟨i, hi1, hi_le, hagree, hdiff⟩ := exists_first_diff_starVertex h₁ h₂ hne
  have hr₁ : S₁.rotationNumber = k₁ := hS₁.rotationNumber_eq
  have hr₂ : S₂.rotationNumber = k₂ := hS₂.rotationNumber_eq
  have hlen₁ : (starAngleSeq P v S₁).length = 2 * k₁ := by rw [length_starAngleSeq, hS₁.2.1]; omega
  have hlen₂ : (starAngleSeq P v S₂).length = 2 * k₂ := by rw [length_starAngleSeq, hS₂.2.1]; omega
  have hj₁ : i - 1 < (starAngleSeq P v S₁).length := by rw [hlen₁]; rw [hr₁, hr₂] at hi_le; omega
  have hj₂ : i - 1 < (starAngleSeq P v S₂).length := by rw [hlen₂]; rw [hr₁, hr₂] at hi_le; omega
  intro heq
  have hent : (starAngleSeq P v S₁)[i - 1]'hj₁ = (starAngleSeq P v S₂)[i - 1]'hj₂ := by simp [heq]
  rw [getElem_starAngleSeq, getElem_starAngleSeq, show i - 1 + 1 = i by omega] at hent
  by_cases hodd : Odd i
  · simp only [hodd, ↓reduceIte] at hent
    rw [oddAngleEntry_eq_angleDiff_div_two h₁ hi1, oddAngleEntry_eq_angleDiff_div_two h₂ hi1,
      hagree i le_rfl] at hent
    exact Circle.angleDiff_ne_of_ne hdiff (by linarith)
  · simp only [hodd, ↓reduceIte] at hent
    rw [evenAngleEntry_eq_angleDiff_div_two h₁.prev_mem hi1,
      evenAngleEntry_eq_angleDiff_div_two h₂.prev_mem hi1, hagree (i - 1) (by omega)] at hent
    exact hdiff (angleDiff_right_inj' (by linarith))

/-- For any two distinct border-star candidates `S₁, S₂` at `v`, their first differing vertex occurs
at an even index `α = 2 * (m + 1)` with `m < min S₁.rotationNumber S₂.rotationNumber`, their border
angle sequences are distinct, and lexicographic comparison reduces to `evenAngleEntry` at `α`. -/
lemma exists_first_diff_borderCandidate {P : CyclicPolygon} {v : Circle} {S₁ S₂ : CyclicPolygon}
    (h₁ : P.IsBorderCandidate v S₁) (h₂ : P.IsBorderCandidate v S₂) (hne : S₁ ≠ S₂) :
    ∃ m : ℕ, m < min S₁.rotationNumber S₂.rotationNumber ∧
      (∀ t ≤ 2 * (m + 1), starVertex P v S₁ t = starVertex P v S₂ t) ∧
      starVertex P v S₁ (2 * (m + 1) + 1) ≠ starVertex P v S₂ (2 * (m + 1) + 1) ∧
      borderAngleSeq P v S₁ ≠ borderAngleSeq P v S₂ ∧
      (List.Lex (· < ·) (borderAngleSeq P v S₁) (borderAngleSeq P v S₂) ↔
        evenAngleEntry P v S₁ (2 * (m + 1)) < evenAngleEntry P v S₂ (2 * (m + 1))) := by
  obtain ⟨i, hi1, hi_le, hagree, hdiff⟩ :=
    exists_first_diff_starVertex h₁.isStarAtVertex h₂.isStarAtVertex hne
  have heven : Even i := by
    rw [Nat.even_iff]
    by_contra hodd_mod
    set r := (i + 1) / 2
    have h2r : 2 * r - 1 = i := by omega
    have h2r' : 2 * r = i + 1 := by omega
    have he1 := (isBorderCandidate_iff.mp h₁).2 r (by omega) (by omega)
    have he2 := (isBorderCandidate_iff.mp h₂).2 r (by omega) (by omega)
    rw [h2r, h2r'] at he1 he2
    rw [← hagree i le_rfl] at he2
    exact hdiff ((eq_next_of_edge_mem he1).trans (eq_next_of_edge_mem he2).symm)
  obtain ⟨q, hq⟩ := heven
  set m := q - 1
  have hm_eq : 2 * (m + 1) = i := by omega
  have hm_lt : m < min S₁.rotationNumber S₂.rotationNumber := by omega
  have hm₁ : m < (borderAngleSeq P v S₁).length := by rw [length_borderAngleSeq]; omega
  have hm₂ : m < (borderAngleSeq P v S₂).length := by rw [length_borderAngleSeq]; omega
  have hpref : ∀ j (hj : j < m),
      (borderAngleSeq P v S₁)[j]'(hj.trans hm₁) = (borderAngleSeq P v S₂)[j]'(hj.trans hm₂) := by
    intro j hj
    rw [getElem_borderAngleSeq, getElem_borderAngleSeq, evenAngleEntry_def, evenAngleEntry_def,
      hagree (2 * (j + 1) - 1) (by omega), hagree (2 * (j + 1)) (by omega),
      hagree (2 * (j + 1) + 1) (by omega)]
  have hne_ent : (borderAngleSeq P v S₁)[m]'hm₁ ≠ (borderAngleSeq P v S₂)[m]'hm₂ := by
    rw [getElem_borderAngleSeq, getElem_borderAngleSeq,
      evenAngleEntry_eq_angleDiff_div_two h₁.isStarAtVertex.prev_mem (by omega),
      evenAngleEntry_eq_angleDiff_div_two h₂.isStarAtVertex.prev_mem (by omega),
      hagree (2 * (m + 1) - 1) (by omega)]
    exact fun heq ↦ hdiff (hm_eq ▸ angleDiff_right_inj' (by linarith))
  refine ⟨m, hm_lt, hm_eq ▸ hagree, hm_eq ▸ hdiff, fun heq ↦ hne_ent (by simp [heq]), ?_⟩
  exact ⟨fun hlex ↦ by
    have hlt := lt_of_lex_of_first_diff hm₁ hm₂ hlex hpref hne_ent
    rwa [getElem_borderAngleSeq, getElem_borderAngleSeq] at hlt,
    fun hlt ↦ lex_of_first_diff hm₁ hm₂ hpref (by
      rwa [getElem_borderAngleSeq, getElem_borderAngleSeq])⟩

end LexUniqueness

section AlternatingGeometry

private lemma card_fin_filter_Ioo' {N a b : ℕ} (hb : b ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter fun r ↦ a < r.1 ∧ r.1 < b).card = b - a - 1 := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter fun r ↦ a < r.1 ∧ r.1 < b).card =
      (Finset.Ioo a b).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact Finset.mem_Ioo.mpr hr
    · rw [Finset.mem_Ioo] at hn
      exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn,
        rfl⟩
  rw [hbij, Nat.card_Ioo]

/-- Counterclockwise enumeration of a `k`-star `S` starting from an edge `(v₀, v₁) ∈ S.edges`,
together with explicit closed forms for even and odd iterates `S.next^[t] v₀`. -/
private lemma star_ccw_enum_at_edge {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v₀ v₁ : Circle} (hv01 : (v₀, v₁) ∈ S.edges) :
    ∃ w : Fin (2 * k + 1) → Circle,
      (∀ i, w i ∈ S.vertices) ∧
      Function.Injective w ∧
      (∀ x ∈ S.vertices, ∃ i, w i = x) ∧
      StrictMono (fun i ↦ Circle.angleDiff v₀ (w i)) ∧
      w ⟨0, by omega⟩ = v₀ ∧
      w ⟨k, by omega⟩ = v₁ ∧
      (∀ j < k, S.next^[2 * j + 1] v₀ = w ⟨k - j, by omega⟩) ∧
      (∀ j (_ : 1 ≤ j), j ≤ k → S.next^[2 * j] v₀ = w ⟨2 * k + 1 - j, by omega⟩) := by
  classical
  have hk1 : 1 ≤ k := hS.1
  have hcard : S.vertices.card = 2 * k + 1 := hS.2.1
  have hv₀ : v₀ ∈ S.vertices := (S.edges_subset _ hv01).1
  let angSet : Finset ℝ := S.vertices.image (Circle.angleDiff v₀)
  have hang_inj : Set.InjOn (Circle.angleDiff v₀) S.vertices := fun a _ b _ h ↦ by
    by_contra hne; exact Circle.angleDiff_ne_of_ne hne h
  have hang_card : angSet.card = 2 * k + 1 := by rw [Finset.card_image_of_injOn hang_inj, hcard]
  let iso := angSet.orderIsoOfFin hang_card
  let θ : Fin (2 * k + 1) → ℝ := fun i ↦ (iso i).1
  let w : Fin (2 * k + 1) → Circle := fun i ↦ Circle.exp (θ i) * v₀
  have hw_mem : ∀ i, w i ∈ S.vertices := fun i ↦ by
    obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    have hwy : w i = y := by dsimp only [w, θ]; rw [← hy_eq, Circle.exp_angleDiff_mul]
    exact hwy ▸ hyS
  have hθ_eq : ∀ i, Circle.angleDiff v₀ (w i) = θ i := fun i ↦ by
    obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    have hθy : θ i = Circle.angleDiff v₀ y := hy_eq.symm
    exact angleDiff_eq_of_exp_mul' (hθy ▸ Circle.angleDiff_nonneg v₀ y)
      (hθy ▸ Circle.angleDiff_lt_two_pi v₀ y) rfl
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    have heq : θ i = θ j := by rw [← hθ_eq i, ← hθ_eq j, hij]
    exact iso.injective (Subtype.ext heq)
  have hw_surj : ∀ x ∈ S.vertices, ∃ i, w i = x := fun x hx ↦ by
    obtain ⟨i, hi⟩ := iso.surjective ⟨Circle.angleDiff v₀ x, Finset.mem_image_of_mem _ hx⟩
    exact ⟨i, by dsimp only [w, θ]; rw [congrArg Subtype.val hi, Circle.exp_angleDiff_mul]⟩
  have hw_mono : StrictMono (fun i ↦ Circle.angleDiff v₀ (w i)) := fun i j hij ↦ by
    dsimp only; rw [hθ_eq, hθ_eq]; exact iso.strictMono hij
  have hcard_arc_lt : ∀ {i j : Fin (2 * k + 1)}, i < j →
      (openArc S.vertices (w i) (w j)).card = j.1 - i.1 - 1 := by
    intro i j hij
    have himg : openArc S.vertices (w i) (w j) =
        ((Finset.univ : Finset (Fin (2 * k + 1))).filter
          (fun r ↦ i.1 < r.1 ∧ r.1 < j.1)).image w := by
      ext z
      simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzS, hz⟩
        obtain ⟨r, rfl⟩ := hw_surj z hzS
        have hlt := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hw_mono hij)).mp hz
        exact ⟨r, ⟨hw_mono.lt_iff_lt.mp hlt.1, hw_mono.lt_iff_lt.mp hlt.2⟩, rfl⟩
      · rintro ⟨r, ⟨hir, hrj⟩, rfl⟩
        exact ⟨hw_mem r, (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
          (hw_mono hij)).mpr ⟨hw_mono hir, hw_mono hrj⟩⟩
    rw [himg, Finset.card_image_of_injective _ hw_inj, card_fin_filter_Ioo' (le_of_lt j.2)]
  have hw_next : ∀ i : Fin (2 * k + 1),
      S.next (w i) = w ⟨(i.1 + k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    obtain ⟨j, hj⟩ := hw_surj (S.next (w i)) (S.next_mem (hw_mem i))
    have hne : i ≠ j := fun h ↦ S.next_ne (hw_mem i) (by rw [← hj, h])
    have hlen : (openArc S.vertices (w i) (w j)).card = k - 1 := by
      rw [hj]; exact hS.card_openArc_next (hw_mem i)
    have hval : j.1 = (i.1 + k) % (2 * k + 1) := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [hcard_arc_lt hij] at hlen; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have htot := card_openArc_add_card_openArc (hw_mem i) (hw_mem j) (fun h ↦ hne (hw_inj h))
        rw [hcard_arc_lt hji, hlen, hcard] at htot
        have hdecomp : i.1 + k = (2 * k + 1) + j.1 := by omega
        rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    rw [← hj]; exact congrArg w (Fin.ext hval)
  have hw0 : w ⟨0, by omega⟩ = v₀ := by
    obtain ⟨i₀, hi₀⟩ := hw_surj v₀ hv₀
    have h0 : i₀ = ⟨0, by omega⟩ := by
      by_contra hne
      have hlt := hw_mono (show (⟨0, by omega⟩ : Fin (2 * k + 1)) < i₀ from
        Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h))
      dsimp only at hlt; rw [hi₀, Circle.angleDiff_self'] at hlt
      linarith [Circle.angleDiff_nonneg v₀ (w ⟨0, by omega⟩)]
    exact h0 ▸ hi₀
  have hwk : w ⟨k, by omega⟩ = v₁ := by
    have hnext := hw_next ⟨0, by omega⟩
    rw [hw0, (eq_next_of_edge_mem hv01).symm] at hnext
    simpa [Nat.mod_eq_of_lt (show k < 2 * k + 1 by omega)] using hnext.symm
  have hodd : ∀ j < k, S.next^[2 * j + 1] v₀ = w ⟨k - j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [mul_zero, zero_add, Function.iterate_one, Nat.sub_zero]
      exact (eq_next_of_edge_mem hv01).symm.trans hwk.symm
    | succ j ih =>
      intro hj
      have hev : S.next^[2 * j + 2] v₀ = w ⟨2 * k - j, by omega⟩ := by
        rw [Function.iterate_succ_apply', ih (by omega), hw_next]
        congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Function.iterate_succ_apply', hev,
        hw_next]
      congr 1; apply Fin.ext; dsimp only
      have hdecomp : 2 * k - j + k = (2 * k + 1) + (k - (j + 1)) := by omega
      rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have heven : ∀ j (_ : 1 ≤ j), j ≤ k → S.next^[2 * j] v₀ = w ⟨2 * k + 1 - j, by omega⟩ := by
    intro j hj1 hjk
    have h2j : 2 * j = (2 * (j - 1) + 1) + 1 := by omega
    rw [h2j, Function.iterate_succ_apply', hodd (j - 1) (by omega), hw_next]
    congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨w, hw_mem, hw_inj, hw_surj, hw_mono, hw0, hwk, hodd, heven⟩

private lemma pathLen_eq_of_iterate {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {a b : Circle} (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hne : a ≠ b)
    {d : ℕ} (hdlt : d < 2 * k + 1) (hd : S.next^[d] a = b) :
    pathLen S a b = d := by
  have hspec := pathLen_spec ⟨k, hS⟩ ha hb hne
  have hper_b := IsStar.next_iterate_card ⟨k, hS⟩ hb
  rw [hS.2.1] at hper_b
  by_contra hne_len
  rcases lt_or_gt_of_ne hne_len with h1 | h2
  · have hcomp : S.next^[d - pathLen S a b] (S.next^[pathLen S a b] a) = b := by
      rw [← Function.iterate_add_apply, show d - pathLen S a b + pathLen S a b = d by omega, hd]
    rw [hspec.2.2.1] at hcomp
    exact hper_b.2 (d - pathLen S a b) (by omega) (by omega) hcomp
  · exact hspec.2.2.2 d h2 hd

/-- If `a ∈ S.vertices` satisfies `a = v₀` or `IsStrictCyclicTriple v₀ a (S.next^[2*m+1] v₀)`, then
all prefix edges `(S.next^[r] v₀, S.next^[r+1] v₀)` for `r < 2 * m + 1` belong to
`pathEdges S a (S.next^[2 * m + 1] v₀)`. -/
private lemma prefix_edges_mem_pathEdges {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {v₀ v₁ : Circle} (hv01 : (v₀, v₁) ∈ S.edges) {m : ℕ} (hm : m < k) {a : Circle}
    (haS : a ∈ S.vertices)
    (ha : a = v₀ ∨ Circle.IsStrictCyclicTriple v₀ a (S.next^[2 * m + 1] v₀)) :
    ∀ r < 2 * m + 1, (S.next^[r] v₀, S.next^[r + 1] v₀) ∈ pathEdges S a (S.next^[2 * m +
      1] v₀) := by
  have hk1 : 1 ≤ k := hS.1
  obtain ⟨w, _, hw_inj, hw_surj, hw_mono, hw0, _, hodd, heven⟩ := star_ccw_enum_at_edge hS hv01
  have hv₀ : v₀ ∈ S.vertices := (S.edges_subset _ hv01).1
  set α := 2 * m + 1
  have huα_mem : S.next^[α] v₀ ∈ S.vertices := by
    induction α with
    | zero => exact hv₀
    | succ _ ih => rw [Function.iterate_succ_apply']; exact S.next_mem ih
  have hper := IsStar.next_iterate_card ⟨k, hS⟩ hv₀
  rw [hS.2.1] at hper
  have hne_a_uα : a ≠ S.next^[α] v₀ := by
    rcases ha with rfl | htr
    · exact Ne.symm (hper.2 α (by omega) (by omega))
    · exact htr.ne_two_three
  rcases ha with ha0 | htr
  · rw [ha0] at hne_a_uα ⊢
    have hlen : pathLen S v₀ (S.next^[α] v₀) = α :=
      pathLen_eq_of_iterate hS hv₀ huα_mem hne_a_uα (by omega) rfl
    intro r hr
    exact mem_pathEdges_iff.mpr ⟨r, by omega, rfl⟩
  · obtain ⟨t₀, ht₀⟩ := hS.transitive_next hv₀ haS
    set t := t₀ % (2 * k + 1)
    have ht_lt : t < 2 * k + 1 := Nat.mod_lt t₀ (by omega)
    have ht_eq : S.next^[t] v₀ = a := (next_iterate_mod hS hv₀ t₀).trans ht₀
    have ha_idx : ∀ s ≤ α, S.next^[s] v₀ ≠ a := by
      intro s hs hse
      obtain ⟨ia, hia⟩ := hw_surj a haS
      have hlt_a := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr
      rw [hodd m hm, ← hia] at hlt_a
      have hia_lt : ia.1 < k - m := hw_mono.lt_iff_lt.mp hlt_a.2
      have hia_pos : 0 < ia.1 := by
        by_contra h0
        have hia_z : ia.1 = 0 := by omega
        have hia0 : ia = ⟨0, by omega⟩ := Fin.ext hia_z
        rw [hia0, hw0, Circle.angleDiff_self'] at hlt_a
        exact lt_irrefl 0 hlt_a.1
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact htr.ne_one_two (by simpa using hse)
      · rcases Nat.even_or_odd s with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hse' : S.next^[2 * j] v₀ = a := by rw [show 2 * j = s by omega]; exact hse
          have hfin := Fin.ext_iff.mp (hw_inj ((heven j (by omega) (by omega)).symm.trans
            (hse'.trans hia.symm)))
          dsimp only at hfin; omega
        · have hse' : S.next^[2 * j + 1] v₀ = a := by rw [← hj]; exact hse
          have hfin := Fin.ext_iff.mp (hw_inj ((hodd j (by omega)).symm.trans
            (hse'.trans hia.symm)))
          dsimp only at hfin; omega
    have hα_lt_t : α < t := by
      by_contra hle; push Not at hle; exact ha_idx t hle ht_eq
    set d := 2 * k + 1 - t + α
    have hd_eq : S.next^[d] a = S.next^[α] v₀ := by
      rw [← ht_eq, ← Function.iterate_add_apply,
        show d + t = α + (2 * k + 1) by omega, Function.iterate_add_apply, hper.1]
    have hlen : pathLen S a (S.next^[α] v₀) = d :=
      pathLen_eq_of_iterate hS haS huα_mem hne_a_uα (by omega) hd_eq
    intro r hr
    rw [mem_pathEdges_iff]
    refine ⟨2 * k + 1 - t + r, by omega, ?_⟩
    have hstep1 : S.next^[2 * k + 1 - t + r] a = S.next^[r] v₀ := by
      rw [← ht_eq, ← Function.iterate_add_apply,
        show 2 * k + 1 - t + r + t = r + (2 * k + 1) by omega,
        Function.iterate_add_apply, hper.1]
    have hstep2 : S.next^[2 * k + 1 - t + r + 1] a = S.next^[r + 1] v₀ := by
      rw [Function.iterate_succ_apply', hstep1, Function.iterate_succ_apply']
    exact Prod.ext hstep1.symm hstep2.symm

end AlternatingGeometry

section PropYieldBorderStar

/-- Every decomposition reachable by maximal diagonal flips from a maximal star decomposition is
maximal. -/
lemma IsMaximalStarDecomp.of_diagFlipReachable {P : CyclicPolygon}
    {D D' : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D)
    (hreach : P.DiagFlipReachable D D') : P.IsMaximalStarDecomp D' := by
  induction hreach with
  | refl => exact hD
  | tail _ hstep _ => exact hstep.2.1

private lemma maximal_diagonalFlip {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ v₁ v₂ : Circle} (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    (he : s(u₁, u₂) ∈ D) (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    let D' := flipDiags D s(u₁, u₂) s(v₁, v₂)
    P.IsMaximalStarDecomp D' ∧ P.IsMaximalDiagFlip D D' ∧
      ∃ S₂' : CyclicPolygon, S₂' ∈ P.starDecompStars D' ∧
        S₂'.edges = flipEdges S₂ S₁ u₂ u₁ v₂ v₁ := by
  classical
  obtain ⟨hD'_decomp, _, hv_notD, _, S₁', S₂', _, hS₂'_edges, hstars⟩ :=
    hD.1.diagonalFlip hS₁ hS₂ h12 h21 he hv
  set D' := flipDiags D s(u₁, u₂) s(v₁, v₂)
  have hD'_max : P.IsMaximalStarDecomp D' := by
    rw [isMaximalStarDecomp_iff_card_eq hD'_decomp, card_flipDiags he hv_notD]
    exact thm_num_diagonals_add hD
  exact ⟨hD'_max, ⟨hD, hD'_max, s(u₁, u₂), he, s(v₁, v₂), hv_notD, rfl⟩, S₂',
    hstars ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self S₂' _), hS₂'_edges⟩

private lemma exists_min_reachable_star {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) {u v : Circle} (hmin : P.IsMinimalEdge u v) :
    ∃ D₁ : Finset (Sym2 Circle), ∃ S₁ : CyclicPolygon,
      P.IsMaximalStarDecomp D₁ ∧ P.DiagFlipReachable D D₁ ∧
      S₁ ∈ P.starDecompStars D₁ ∧ (P.prev v, v) ∈ S₁.edges ∧
      ∀ D' : Finset (Sym2 Circle), ∀ S' : CyclicPolygon,
        P.DiagFlipReachable D D' → S' ∈ P.starDecompStars D' → (P.prev v, v) ∈ S'.edges →
        ¬ List.Lex (· < ·) (starAngleSeq P v S') (starAngleSeq P v S₁) := by
  classical
  have hv_P : v ∈ P.vertices := (P.edges_subset _ hmin.edge_mem).2
  have hprev_all : (P.prev v, v) ∈ P.allEdges D :=
    mem_allEdges_iff.mpr (Or.inl (P.prev_edge_mem hv_P))
  obtain ⟨S₀, hS₀_mem, hS₀_edge⟩ := mem_familyEdges_iff.mp (hD.1.biUnion_edges.symm ▸ hprev_all)
  let reachDecomps : Finset (Finset (Sym2 Circle)) :=
    P.linkablePairs.powerset.filter fun D' ↦ P.DiagFlipReachable D D'
  let reachPairs : Finset (Finset (Sym2 Circle) × CyclicPolygon) :=
    reachDecomps.biUnion fun D' ↦
      ((P.starDecompStars D').filter fun S ↦ (P.prev v, v) ∈ S.edges).image (fun S ↦ (D', S))
  have hmem_pairs : ∀ D' S', (D', S') ∈ reachPairs ↔
      P.DiagFlipReachable D D' ∧ S' ∈ P.starDecompStars D' ∧ (P.prev v, v) ∈ S'.edges := by
    intro D' S'
    simp only [reachPairs, reachDecomps, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, ⟨_, hr⟩, _, ⟨hS, he⟩, h1, h2⟩ ↦ ⟨h1 ▸ hr, h1 ▸ h2 ▸ hS, h2 ▸ he⟩,
      fun ⟨hr, hS, he⟩ ↦ ⟨D', ⟨(hD.of_diagFlipReachable hr).1.1, hr⟩, S', ⟨hS, he⟩, rfl, rfl⟩⟩
  have hne : reachPairs.Nonempty :=
    ⟨(D, S₀), (hmem_pairs D S₀).mpr ⟨Relation.ReflTransGen.refl, hS₀_mem, hS₀_edge⟩⟩
  obtain ⟨⟨D₁, S₁⟩, h1_mem, h1_min⟩ :=
    exists_min_lex reachPairs hne (fun p ↦ starAngleSeq P v p.2)
  obtain ⟨hreach₁, hS₁_mem, hS₁_edge⟩ := (hmem_pairs D₁ S₁).mp h1_mem
  exact ⟨D₁, S₁, hD.of_diagFlipReachable hreach₁, hreach₁, hS₁_mem, hS₁_edge,
    fun D' S' hr' hS' he' ↦ h1_min (D', S') ((hmem_pairs D' S').mpr ⟨hr', hS', he'⟩)⟩

private lemma lex_starAngleSeq_of_odd_step {P : CyclicPolygon} {v : Circle}
    {S₁ S₂' : CyclicPolygon} (h₁ : P.IsStarAtVertex v S₁) (h₂ : P.IsStarAtVertex v S₂')
    {α : ℕ} (hα_odd : Odd α) (hα_pos : 1 ≤ α) (hα_le : α ≤ 2 * S₁.rotationNumber)
    {w : Circle}
    (hpref_edges : ∀ r < α, (starVertex P v S₁ r, starVertex P v S₁ (r + 1)) ∈ S₂'.edges)
    (hw_edge : (starVertex P v S₁ α, w) ∈ S₂'.edges)
    (hw_lt : Circle.angleDiff (P.next (starVertex P v S₁ α)) w <
      Circle.angleDiff (P.next (starVertex P v S₁ α)) (starVertex P v S₁ (α + 1))) :
    List.Lex (· < ·) (starAngleSeq P v S₂') (starAngleSeq P v S₁) := by
  obtain ⟨ℓ, hS₁⟩ := h₁.isStar
  obtain ⟨k', hS₂'⟩ := h₂.isStar
  have hr₁ : S₁.rotationNumber = ℓ := hS₁.rotationNumber_eq
  have hagree : ∀ t ≤ α, starVertex P v S₂' t = starVertex P v S₁ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [starVertex_succ, ih (by omega)]
      exact (eq_next_of_edge_mem (hpref_edges t (by omega))).symm
  have hnext_w : starVertex P v S₂' (α + 1) = w := by
    rw [starVertex_succ, hagree α le_rfl]; exact (eq_next_of_edge_mem hw_edge).symm
  have hα_le_2k' : α ≤ 2 * k' := by
    by_contra hgt; push Not at hgt
    have heq := hagree (2 * k' + 1) (by omega)
    rw [(starVertex_period hS₂' h₂.prev_mem).1] at heq
    exact (starVertex_period hS₁ h₁.prev_mem).2 (2 * k' + 1) (by omega)
      (by rw [hr₁] at hα_le; omega) heq.symm
  have hlen₁ : (starAngleSeq P v S₁).length = 2 * ℓ := by rw [length_starAngleSeq, hS₁.2.1]; omega
  have hlen₂ : (starAngleSeq P v S₂').length = 2 * k' := by
    rw [length_starAngleSeq, hS₂'.2.1]; omega
  have hj₁ : α - 1 < (starAngleSeq P v S₁).length := by rw [hlen₁]; rw [hr₁] at hα_le; omega
  have hj₂ : α - 1 < (starAngleSeq P v S₂').length := by rw [hlen₂]; omega
  refine lex_of_first_diff hj₂ hj₁ (fun j hj ↦ ?_) ?_
  · rw [getElem_starAngleSeq, getElem_starAngleSeq]
    split_ifs
    · rw [oddAngleEntry_def, oddAngleEntry_def, Nat.add_sub_cancel,
        hagree j (by omega), hagree (j + 1) (by omega), hagree (j + 1 + 1) (by omega)]
    · rw [evenAngleEntry_def, evenAngleEntry_def, Nat.add_sub_cancel,
        hagree j (by omega), hagree (j + 1) (by omega), hagree (j + 1 + 1) (by omega)]
  · rw [getElem_starAngleSeq, getElem_starAngleSeq, show α - 1 + 1 = α by omega]
    simp only [hα_odd, ↓reduceIte]
    rw [oddAngleEntry_eq_angleDiff_div_two h₂ hα_pos, oddAngleEntry_eq_angleDiff_div_two h₁ hα_pos,
      hagree α le_rfl, hnext_w]
    linarith

/-- Step 1 (Case 1, `α` odd): the lexicographic minimizer `S₁` of `starAngleSeq` among reachable
maximal star decompositions is a border-star candidate at `v`. -/
private lemma minimizer_isBorderCandidate {P : CyclicPolygon} {D D₁ : Finset (Sym2 Circle)}
    {S₁ : CyclicPolygon} {u v : Circle}
    (hmin : P.IsMinimalEdge u v)
    (hD₁ : P.IsMaximalStarDecomp D₁) (hreach₁ : P.DiagFlipReachable D D₁)
    (hS₁_mem : S₁ ∈ P.starDecompStars D₁) (huv₁ : (P.prev v, v) ∈ S₁.edges)
    (hleast : ∀ D' : Finset (Sym2 Circle), ∀ S' : CyclicPolygon,
      P.DiagFlipReachable D D' → S' ∈ P.starDecompStars D' → (P.prev v, v) ∈ S'.edges →
      ¬ List.Lex (· < ·) (starAngleSeq P v S') (starAngleSeq P v S₁)) :
    P.IsBorderCandidate v S₁ := by
  classical
  have huv_P : (u, v) ∈ P.edges := hmin.edge_mem
  have hv_P : v ∈ P.vertices := (P.edges_subset _ huv_P).2
  have hu_eq : u = P.prev v := eq_prev_of_edge_mem huv_P
  set v₀ := P.prev v
  have hmin' : P.IsMinimalEdge v₀ v := hu_eq ▸ hmin
  have hstar_v : P.IsStarAtVertex v S₁ := ⟨hv_P, ⟨D₁, hD₁.1, hS₁_mem⟩, huv₁⟩
  obtain ⟨ℓ, hS₁⟩ := hstar_v.isStar
  have hr₁ : S₁.rotationNumber = ℓ := hS₁.rotationNumber_eq
  refine ⟨hstar_v, fun m hm1 hml ↦ ?_⟩
  by_contra hnotP
  set α := 2 * m - 1
  have hα_odd : Odd α := ⟨m - 1, by omega⟩
  have hα_pos : 1 ≤ α := by omega
  have hα_le : α ≤ 2 * S₁.rotationNumber := by rw [hr₁]; omega
  have h2m_eq : 2 * m = α + 1 := by omega
  set uα := starVertex P v S₁ α
  set z := starVertex P v S₁ (α + 1)
  have huαz_S₁ : (uα, z) ∈ S₁.edges := starVertex_edge_mem hstar_v.prev_mem α
  have huαz_notP : (uα, z) ∉ P.edges := by simpa only [uα, z, ← h2m_eq] using hnotP
  have huαz_all : (uα, z) ∈ P.allEdges D₁ :=
    hD₁.1.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁_mem, huαz_S₁⟩
  have huαz_diag : (uα, z) ∈ directedDiags D₁ :=
    (mem_allEdges_iff.mp huαz_all).resolve_left huαz_notP
  have hs_in : s(uα, z) ∈ D₁ := (mem_directedDiags_of_subset hD₁.1.1).mp huαz_diag
  have hzuα_all : (z, uα) ∈ P.allEdges D₁ :=
    mem_allEdges_iff.mpr (Or.inr (mem_directedDiags_symm huαz_diag))
  obtain ⟨S', hS'_mem, hzuα_S'⟩ := mem_familyEdges_iff.mp (hD₁.1.biUnion_edges.symm ▸ hzuα_all)
  have hne : S₁ ≠ S' := fun h ↦
    (S₁.anticlockwise _ _ _ huαz_S₁ (h ▸ hzuα_S')).ne_three_one rfl
  have hS'_star : S'.IsStar := hD₁.1.star_of_mem hS'_mem
  have huα_S' : uα ∈ S'.vertices := (S'.edges_subset _ hzuα_S').2
  have huα_P : uα ∈ P.vertices := (mem_vertices_of_mem_allEdges hD₁.1.1 huαz_all).1
  set w := S'.next uα
  have huαw_S' : (uα, w) ∈ S'.edges := S'.next_edge_mem huα_S'
  have huαw_all : (uα, w) ∈ P.allEdges D₁ :=
    hD₁.1.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S', hS'_mem, huαw_S'⟩
  have htr_S' : Circle.IsStrictCyclicTriple uα w z :=
    (S'.anticlockwise _ _ _ hzuα_S' huαw_S').rotate
  have hlt_wz := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_S'
  have hlink_uαz : P.IsLinkable uα z :=
    isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD₁.1.1 hs_in))
  have hang_P := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple huα_P).rotate
  have hz_io := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang_P.2).mp hlink_uαz.2.2.1
  have hnext_le_w : Circle.angleDiff uα (P.next uα) ≤ Circle.angleDiff uα w := by
    by_contra hlt; push Not at hlt
    exact not_allEdges_from_start_in_openArc hD₁.1.1 (P.next_edge_mem huα_P) huαw_all
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hlt_wz.1, hlt⟩)
  have hw_lt_z_from_next :
      Circle.angleDiff (P.next uα) w < Circle.angleDiff (P.next uα) z := by
    rcases eq_or_lt_of_le hnext_le_w with heq | hlt
    · have hw_eq : w = P.next uα := by
        by_contra hne_w; exact Circle.angleDiff_ne_of_ne hne_w heq.symm
      rw [hw_eq, Circle.angleDiff_self']
      exact angleDiff_pos_of_ne' (fun h ↦ huαz_notP (h ▸ P.next_edge_mem huα_P))
    · exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
        ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hz_io.1).mpr ⟨hlt, hlt_wz.2⟩)).2
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have huα_eq_v : uα = v := starVertex_one huv₁
    have hcard1 : (linkableBetweenPairs S₁ S').card = 1 :=
      hD₁.card_linkableBetweenPairs_eq_one hS₁_mem hS'_mem hne
    obtain ⟨⟨a, b⟩, hab_mem⟩ :=
      Finset.card_pos.mp (by omega : 0 < (linkableBetweenPairs S₁ S').card)
    have hab : IsLinkableBetween S₁ S' a b := mem_linkableBetweenPairs_iff.mp hab_mem
    obtain ⟨ha_nS', hb_nS₁, _⟩ := hab.notMem_vertices ⟨ℓ, hS₁⟩ hS'_star
    have ha_ne_uα : a ≠ uα := fun h ↦ ha_nS' (h ▸ huα_S')
    have huα_ne_b : uα ≠ b := fun h ↦ hb_nS₁ (h ▸ (S₁.edges_subset _ huαz_S₁).1)
    obtain ⟨hD₂_max, hstep, S₂', hS₂'_mem, hS₂'_edges⟩ :=
      maximal_diagonalFlip hD₁ hS₁_mem hS'_mem huαz_S₁ hzuα_S' hs_in hab
    have hprev_in : (v₀, v) ∈ S₂'.edges := by
      rw [hS₂'_edges, mem_flipEdges_iff]; right; left
      have hp : (S₁.prev uα, uα) ∈ pathEdges S₁ a uα :=
        prev_end_mem_pathEdges ⟨ℓ, hS₁⟩ hab.1 (S₁.edges_subset _ huαz_S₁).1 ha_ne_uα
      have hpuα : S₁.prev uα = v₀ := huα_eq_v ▸ (eq_prev_of_edge_mem huv₁).symm
      rw [hpuα] at hp; rw [← huα_eq_v]; exact hp
    have hw_in : (uα, w) ∈ S₂'.edges := by
      rw [hS₂'_edges, mem_flipEdges_iff]; right; right
      exact next_start_mem_pathEdges hS'_star huα_S' hab.2.1 huα_ne_b
    have hstar₂ : P.IsStarAtVertex v S₂' := ⟨hv_P, ⟨_, hD₂_max.1, hS₂'_mem⟩, hprev_in⟩
    have hpref : ∀ r < α, (starVertex P v S₁ r, starVertex P v S₁ (r + 1)) ∈ S₂'.edges := by
      intro r hr; have hr0 : r = 0 := by omega
      subst hr0; simpa only [starVertex_zero, starVertex_one huv₁] using hprev_in
    exact hleast _ S₂' (hreach₁.trans (Relation.ReflTransGen.single hstep)) hS₂'_mem hprev_in
      (lex_starAngleSeq_of_odd_step hstar_v hstar₂ hα_odd hα_pos hα_le hpref hw_in
        hw_lt_z_from_next)
  · obtain ⟨W, _, _, _, hW_mono, hW0, hWℓ, hW_odd, hW_even⟩ := star_ccw_enum_at_edge hS₁ huv₁
    have hα_form : α = 2 * (m - 1) + 1 := by omega
    have huα_W : uα = W ⟨ℓ - (m - 1), by omega⟩ := by
      simpa only [uα, starVertex_def, hα_form] using hW_odd (m - 1) (by omega)
    have hz_W : z = W ⟨2 * ℓ + 1 - m, by omega⟩ := by
      simpa only [z, starVertex_def, ← h2m_eq] using hW_even m hm1 (by omega)
    set u_prev := starVertex P v S₁ (α - 1)
    have hu_prev_W : u_prev = W ⟨2 * ℓ + 1 - (m - 1), by omega⟩ := by
      have hαp : α - 1 = 2 * (m - 1) := by omega
      simpa only [u_prev, starVertex_def, hαp] using hW_even (m - 1) (by omega) (by omega)
    have hθ_uα_pos : 0 < Circle.angleDiff v₀ uα := by
      have h := hW_mono (a := ⟨0, by omega⟩) (b := ⟨ℓ - (m - 1), by omega⟩)
        (Fin.mk_lt_mk.mpr (by omega))
      dsimp only at h; rwa [hW0, Circle.angleDiff_self', ← huα_W] at h
    have hθ_uα_v : Circle.angleDiff v₀ uα < Circle.angleDiff v₀ v := by
      rw [huα_W, ← hWℓ]; exact hW_mono (Fin.mk_lt_mk.mpr (by omega))
    have hθ_v_z : Circle.angleDiff v₀ v < Circle.angleDiff v₀ z := by
      rw [← hWℓ, hz_W]; exact hW_mono (Fin.mk_lt_mk.mpr (by omega))
    have hθ_z_prev : Circle.angleDiff v₀ z < Circle.angleDiff v₀ u_prev := by
      rw [hz_W, hu_prev_W]; exact hW_mono (Fin.mk_lt_mk.mpr (by omega))
    have hθ_nuα_io : Circle.angleDiff v₀ uα < Circle.angleDiff v₀ (P.next uα) ∧
        Circle.angleDiff v₀ (P.next uα) < Circle.angleDiff v₀ z :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_uα_v.trans hθ_v_z)).mp
        (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hang_P.1, hz_io.1⟩)
    have hθ_v_lt_nuα : Circle.angleDiff v₀ v < Circle.angleDiff v₀ (P.next uα) := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hnv : P.next uα = v := by
          by_contra hne_nv; exact Circle.angleDiff_ne_of_ne hne_nv heq
        have huα_eq_p : uα = v₀ := eq_prev_of_edge_mem (hnv ▸ P.next_edge_mem huα_P)
        rw [huα_eq_p, Circle.angleDiff_self'] at hθ_uα_pos
        exact lt_irrefl 0 hθ_uα_pos
      · exact (isMinimalEdge_iff.mp hmin').2 uα (P.next uα) (P.next_edge_mem huα_P)
          ⟨Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hθ_uα_pos, hθ_uα_v⟩,
           Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hθ_uα_pos.trans hθ_nuα_io.1, hlt⟩,
           Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hθ_uα_pos, hθ_nuα_io.1⟩⟩
    have hθ_w_io : Circle.angleDiff v₀ uα < Circle.angleDiff v₀ w ∧
        Circle.angleDiff v₀ w < Circle.angleDiff v₀ z :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_uα_v.trans hθ_v_z)).mp htr_S'
    have hθ_nuα_le_w : Circle.angleDiff v₀ (P.next uα) ≤ Circle.angleDiff v₀ w := by
      have h1 := Circle.angleDiff_eq_sub_of_le (u := v₀) (a := uα) (b := P.next uα) hθ_nuα_io.1.le
      have h2 := Circle.angleDiff_eq_sub_of_le (u := v₀) (a := uα) (b := w) hθ_w_io.1.le
      linarith
    have hθ_v_w : Circle.angleDiff v₀ v < Circle.angleDiff v₀ w :=
      hθ_v_lt_nuα.trans_le hθ_nuα_le_w
    have hθ_w_prev : Circle.angleDiff v₀ w < Circle.angleDiff v₀ u_prev :=
      hθ_w_io.2.trans hθ_z_prev
    have ha_edge : (u_prev, uα) ∈ S₁.edges := by
      have heq : α - 1 + 1 = α := by omega
      simpa only [u_prev, uα, heq] using starVertex_edge_mem hstar_v.prev_mem (α - 1)
    obtain ⟨a, b, hab, ha_arc⟩ :=
      la_find_linkable_pair hD₁.1 hS₁_mem hS'_mem hne hmin' ha_edge huv₁ huαw_S'
        ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_uα_v.trans hθ_v_w)).mpr
          ⟨hθ_uα_v, hθ_v_w⟩)
        ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_w_io.1.trans hθ_w_prev)).mpr
          ⟨hθ_w_io.1, hθ_w_prev⟩)
        ((Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨hθ_uα_pos, (hθ_uα_v.trans hθ_v_z).trans hθ_z_prev⟩).rotate)
        (Or.inr (Or.inl rfl))
    obtain ⟨ha_nS', hb_nS₁, _⟩ := hab.notMem_vertices ⟨ℓ, hS₁⟩ hS'_star
    have ha_strict : a = v₀ ∨ Circle.IsStrictCyclicTriple v₀ a uα := by
      rcases ha_arc with h | h | h
      · exact Or.inl h
      · exact (ha_nS' (h ▸ huα_S')).elim
      · exact Or.inr h
    obtain ⟨hD₂_max, hstep, S₂', hS₂'_mem, hS₂'_edges⟩ :=
      maximal_diagonalFlip hD₁ hS₁_mem hS'_mem huαz_S₁ hzuα_S' hs_in hab
    have hpref : ∀ r < α, (starVertex P v S₁ r, starVertex P v S₁ (r + 1)) ∈ S₂'.edges := by
      intro r hr
      rw [hS₂'_edges, mem_flipEdges_iff]; right; left
      have hpe := prefix_edges_mem_pathEdges hS₁ huv₁ (m := m - 1) (by omega) hab.1
        (by simpa only [uα, starVertex_def, hα_form] using ha_strict) r (by omega)
      simpa only [uα, starVertex_def, hα_form] using hpe
    have hprev_in : (v₀, v) ∈ S₂'.edges := by
      simpa only [starVertex_zero, starVertex_one huv₁] using hpref 0 (by omega)
    have hw_in : (uα, w) ∈ S₂'.edges := by
      rw [hS₂'_edges, mem_flipEdges_iff]; right; right
      exact next_start_mem_pathEdges hS'_star huα_S' hab.2.1
        (fun h ↦ hb_nS₁ (h ▸ (S₁.edges_subset _ huαz_S₁).1))
    have hstar₂ : P.IsStarAtVertex v S₂' := ⟨hv_P, ⟨_, hD₂_max.1, hS₂'_mem⟩, hprev_in⟩
    exact hleast _ S₂' (hreach₁.trans (Relation.ReflTransGen.single hstep)) hS₂'_mem hprev_in
      (lex_starAngleSeq_of_odd_step hstar_v hstar₂ hα_odd hα_pos hα_le hpref hw_in
        hw_lt_z_from_next)

/-- Step 2 (Case 2, `α` even): once `S₁ ∈ P.starDecompStars D₁` is a border-star candidate at the
minimal edge `(u, v)` in a maximal star decomposition `D₁`, it is the border star `S^*(P, v)`. -/
private lemma borderCandidate_isBorderStar {P : CyclicPolygon} {D₁ : Finset (Sym2 Circle)}
    {S₁ : CyclicPolygon} {u v : Circle}
    (hmin : P.IsMinimalEdge u v) (hD₁ : P.IsMaximalStarDecomp D₁)
    (hS₁_mem : S₁ ∈ P.starDecompStars D₁) (hbc₁ : P.IsBorderCandidate v S₁) :
    P.IsBorderStar v S₁ := by
  classical
  have hu_eq : u = P.prev v := eq_prev_of_edge_mem hmin.edge_mem
  set v₀ := P.prev v
  have hmin' : P.IsMinimalEdge v₀ v := hu_eq ▸ hmin
  have huv₁ : (v₀, v) ∈ S₁.edges := (isStarAtVertex_iff.mp hbc₁.isStarAtVertex).2.2
  obtain ⟨ℓ, hS₁⟩ := hbc₁.isStarAtVertex.isStar
  have hr₁ : S₁.rotationNumber = ℓ := hS₁.rotationNumber_eq
  refine ⟨hbc₁, fun S' hbc' hne' ↦ ?_⟩
  by_contra hnot_lex
  obtain ⟨m, hm_lt, hagree, hdiff, hseq_ne, hlex_iff⟩ :=
    exists_first_diff_borderCandidate hbc' hbc₁ hne'
  obtain ⟨k, hS'⟩ := hbc'.isStarAtVertex.isStar
  have hr' : S'.rotationNumber = k := hS'.rotationNumber_eq
  have huv' : (v₀, v) ∈ S'.edges := (isStarAtVertex_iff.mp hbc'.isStarAtVertex).2.2
  have hlex' : List.Lex (· < ·) (borderAngleSeq P v S') (borderAngleSeq P v S₁) := by
    rcases lex_trichotomous (borderAngleSeq P v S') (borderAngleSeq P v S₁) with h | h | h
    · exact (hseq_ne h).elim
    · exact h
    · exact (hnot_lex h).elim
  have heven_lt := hlex_iff.mp hlex'
  set α := 2 * (m + 1)
  set v_prev := starVertex P v S' (α - 1)
  set vα := starVertex P v S' α
  set v_next := starVertex P v S' (α + 1)
  set z := starVertex P v S₁ (α + 1)
  have hu_prev_eq : starVertex P v S₁ (α - 1) = v_prev := (hagree (α - 1) (by omega)).symm
  have huα_eq : starVertex P v S₁ α = vα := (hagree α le_rfl).symm
  have hang_lt : Circle.angleDiff v_next v_prev < Circle.angleDiff z v_prev := by
    rw [evenAngleEntry_eq_angleDiff_div_two hbc'.isStarAtVertex.prev_mem (by omega),
      evenAngleEntry_eq_angleDiff_div_two hbc₁.isStarAtVertex.prev_mem (by omega),
      hu_prev_eq] at heven_lt
    linarith
  obtain ⟨W₁, _, _, _, hW₁_mono, hW₁0, hW₁ℓ, hW₁_odd, _⟩ := star_ccw_enum_at_edge hS₁ huv₁
  obtain ⟨W', _, _, _, hW'_mono, hW'0, hW'k, hW'_odd, hW'_even⟩ := star_ccw_enum_at_edge hS' huv'
  have hm_lt_k : m < k := by rw [hr'] at hm_lt; omega
  have hm_lt_ℓ : m < ℓ := by rw [hr₁] at hm_lt; omega
  have hθ_vprev_le_v : Circle.angleDiff v₀ v_prev ≤ Circle.angleDiff v₀ v := by
    have hform : α - 1 = 2 * m + 1 := by omega
    have hvp_W : v_prev = W' ⟨k - m, by omega⟩ := by
      simpa only [v_prev, starVertex_def, hform] using hW'_odd m hm_lt_k
    rw [hvp_W, ← hW'k]
    exact hW'_mono.monotone (Fin.mk_le_mk.mpr (by omega))
  have hθ_v_lt_vα : Circle.angleDiff v₀ v < Circle.angleDiff v₀ vα := by
    have hvα_W : vα = W' ⟨2 * k + 1 - (m + 1), by omega⟩ := by
      simpa only [vα, starVertex_def] using hW'_even (m + 1) (by omega) (by omega)
    rw [← hW'k, hvα_W]
    exact hW'_mono (Fin.mk_lt_mk.mpr (by omega))
  have hθ_z_lt_vprev : Circle.angleDiff v₀ z < Circle.angleDiff v₀ v_prev := by
    have hform : α - 1 = 2 * m + 1 := by omega
    have hvp_W : v_prev = W₁ ⟨ℓ - m, by omega⟩ := by
      rw [← hu_prev_eq]; simpa only [starVertex_def, hform] using hW₁_odd m hm_lt_ℓ
    by_cases hmℓ : m + 1 = ℓ
    · have hz0 : z = v₀ := by
        have h2ℓ : α + 1 = 2 * ℓ + 1 := by omega
        simpa only [z, h2ℓ] using (starVertex_period hS₁ hbc₁.isStarAtVertex.prev_mem).1
      rw [hz0, Circle.angleDiff_self', hvp_W]
      have h := hW₁_mono (a := ⟨0, by omega⟩) (b := ⟨ℓ - m, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
      dsimp only at h; rwa [hW₁0, Circle.angleDiff_self'] at h
    · have hz_W : z = W₁ ⟨ℓ - (m + 1), by omega⟩ := by
        simpa only [z, starVertex_def] using hW₁_odd (m + 1) (by omega)
      rw [hz_W, hvp_W]; exact hW₁_mono (Fin.mk_lt_mk.mpr (by omega))
  have hθ_vnext_lt_vprev : Circle.angleDiff v₀ v_next < Circle.angleDiff v₀ v_prev := by
    have hform : α - 1 = 2 * m + 1 := by omega
    have hvp_W : v_prev = W' ⟨k - m, by omega⟩ := by
      simpa only [v_prev, starVertex_def, hform] using hW'_odd m hm_lt_k
    by_cases hmk : m + 1 = k
    · have hv0 : v_next = v₀ := by
        have h2k : α + 1 = 2 * k + 1 := by omega
        simpa only [v_next, h2k] using (starVertex_period hS' hbc'.isStarAtVertex.prev_mem).1
      rw [hv0, Circle.angleDiff_self', hvp_W]
      have h := hW'_mono (a := ⟨0, by omega⟩) (b := ⟨k - m, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
      dsimp only at h; rwa [hW'0, Circle.angleDiff_self'] at h
    · have hvn_W : v_next = W' ⟨k - (m + 1), by omega⟩ := by
        simpa only [v_next, starVertex_def] using hW'_odd (m + 1) (by omega)
      rw [hvn_W, hvp_W]; exact hW'_mono (Fin.mk_lt_mk.mpr (by omega))
  have hsub_vn := Circle.angleDiff_eq_sub_of_le (u := v₀) (a := v_next) (b := v_prev)
    hθ_vnext_lt_vprev.le
  have hsub_z := Circle.angleDiff_eq_sub_of_le (u := v₀) (a := z) (b := v_prev) hθ_z_lt_vprev.le
  have hθ_z_lt_vnext : Circle.angleDiff v₀ z < Circle.angleDiff v₀ v_next := by linarith
  have hθ_vnext_pos : 0 < Circle.angleDiff v₀ v_next :=
    lt_of_le_of_lt (Circle.angleDiff_nonneg v₀ z) hθ_z_lt_vnext
  have hmk_lt : m + 1 < k := by
    by_contra hge
    have h2k : α + 1 = 2 * k + 1 := by omega
    have hv0 : v_next = v₀ := by
      simpa only [v_next, h2k] using (starVertex_period hS' hbc'.isStarAtVertex.prev_mem).1
    rw [hv0, Circle.angleDiff_self'] at hθ_vnext_pos
    exact lt_irrefl 0 hθ_vnext_pos
  have hθ_vnext_lt_v : Circle.angleDiff v₀ v_next < Circle.angleDiff v₀ v :=
    hθ_vnext_lt_vprev.trans_le hθ_vprev_le_v
  have hvαz_S₁ : (vα, z) ∈ S₁.edges := by
    rw [← huα_eq]; exact starVertex_edge_mem hbc₁.isStarAtVertex.prev_mem α
  have hvα_S₁ : vα ∈ S₁.vertices := (S₁.edges_subset _ hvαz_S₁).1
  have hS₁_prev_vα : S₁.prev vα = v_prev := by
    rw [← huα_eq, ← hu_prev_eq]
    have heq : α - 1 + 1 = α := by omega
    simpa only [heq] using prev_starVertex_succ hbc₁.isStarAtVertex.prev_mem (α - 1)
  have hS₁_next_vα : S₁.next vα = z := (eq_next_of_edge_mem hvαz_S₁).symm
  have htr_z_vn_vp : Circle.IsStrictCyclicTriple z v_next v_prev := by
    rcases eq_or_ne z v₀ with hz0 | _
    · rw [hz0]
      exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hθ_vnext_pos, hθ_vnext_lt_vprev⟩
    · exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hθ_z_lt_vprev).mpr
        ⟨hθ_z_lt_vnext, hθ_vnext_lt_vprev⟩
  have htr_vα_z_vn : Circle.IsStrictCyclicTriple vα z v_next := by
    rcases eq_or_ne z v₀ with hz0 | _
    · rw [hz0]
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨hθ_vnext_pos, hθ_vnext_lt_v.trans hθ_v_lt_vα⟩).rotate.rotate
    · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
        (hθ_z_lt_vnext.trans (hθ_vnext_lt_v.trans hθ_v_lt_vα))).mpr
        ⟨hθ_z_lt_vnext, hθ_vnext_lt_v.trans hθ_v_lt_vα⟩).rotate.rotate
  have hs_link : s(vα, v_next) ∈ P.linkablePairs := by
    obtain ⟨_, ⟨D', hD', hS'_D'⟩, _⟩ := isStarAtVertex_iff.mp hbc'.isStarAtVertex
    have he_all' : (vα, v_next) ∈ P.allEdges D' :=
      hD'.biUnion_edges ▸ mem_familyEdges_iff.mpr
        ⟨S', hS'_D', starVertex_edge_mem hbc'.isStarAtVertex.prev_mem α⟩
    have he_notP : (vα, v_next) ∉ P.edges := fun hP ↦
      not_allEdges_from_start_in_openArc hD₁.1.1 hP
        (hD₁.1.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁_mem, hvαz_S₁⟩) htr_vα_z_vn
    exact hD'.1 ((mem_directedDiags_of_subset hD'.1).mp
      ((mem_allEdges_iff.mp he_all').resolve_left he_notP))
  have hs_notD₁ : s(vα, v_next) ∉ D₁ := by
    intro hsD₁
    have he_all : (vα, v_next) ∈ P.allEdges D₁ :=
      mem_allEdges_iff.mpr (Or.inr (mem_directedDiags_iff.mpr ⟨hsD₁,
        htr_vα_z_vn.ne_three_one.symm⟩))
    obtain ⟨T, hT_mem, he_T⟩ := mem_familyEdges_iff.mp (hD₁.1.biUnion_edges.symm ▸ he_all)
    rcases eq_or_ne T S₁ with rfl | hTS₁
    · exact hdiff ((eq_next_of_edge_mem he_T).trans hS₁_next_vα)
    · have hvα_T : vα ∈ T.vertices := (T.edges_subset _ he_T).1
      have htr_ov : Circle.IsStrictCyclicTriple (S₁.next vα) (T.next vα) (S₁.prev vα) := by
        rw [hS₁_next_vα, (eq_next_of_edge_mem he_T).symm, hS₁_prev_vα]; exact htr_z_vn_vp
      exact hD₁.1.areIndependent S₁ hS₁_mem T hT_mem hTS₁.symm vα hvα_S₁ hvα_T
        (areOverlapped_of_triple_next' htr_ov (T.prev_ne_next hvα_T))
  have hdir_sdiff : (vα, v_next) ∈ directedDiags (P.linkablePairs \ D₁) :=
    (mem_directedDiags_of_subset Finset.sdiff_subset).mpr (Finset.mem_sdiff.mpr ⟨hs_link, hs_notD₁⟩)
  obtain ⟨⟨T₁, T₂⟩, ⟨hT₁_mem, hT₂_mem, hT_ne, hT_link⟩, _⟩ :=
    hD₁.1.exists_unique_stars_of_mem_directedDiags_sdiff hdir_sdiff
  dsimp only at hT₁_mem hT₂_mem hT_ne hT_link
  have hT₁_eq : T₁ = S₁ := by
    by_contra hne_T1
    have htr_S₁ : Circle.IsStrictCyclicTriple (S₁.next vα) v_next (S₁.prev vα) := by
      rw [hS₁_next_vα, hS₁_prev_vα]; exact htr_z_vn_vp
    have hov : AreOverlapped (T₁.prev vα) vα (T₁.next vα) (S₁.prev vα) vα (S₁.next vα) :=
      ⟨rfl, v_next, Or.inr hT_link.2.2.1, Or.inr htr_S₁⟩
    exact hD₁.1.areIndependent T₁ hT₁_mem S₁ hS₁_mem hne_T1 vα hT_link.1 hvα_S₁ hov
  rw [hT₁_eq] at hT_ne hT_link
  set w := T₂.next v_next
  have hw_edge : (v_next, w) ∈ T₂.edges := T₂.next_edge_mem hT_link.2.1
  have htr_vn_w_vα : Circle.IsStrictCyclicTriple v_next w vα :=
    (isStrictCyclicTriple_between_of_wedge
      (T₂.prev_vertex_next_isStrictCyclicTriple hT_link.2.1) hT_link.2.2.2).2.rotate
  have hθ_w_io : Circle.angleDiff v₀ v_next < Circle.angleDiff v₀ w ∧
      Circle.angleDiff v₀ w < Circle.angleDiff v₀ vα :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_vnext_lt_v.trans hθ_v_lt_vα)).mp
      htr_vn_w_vα
  set v_next2 := starVertex P v S' (α + 2)
  have hvn_P_edge : (v_next, v_next2) ∈ P.edges := by
    have h1 : 2 * (m + 2) - 1 = α + 1 := by omega
    have h2 : 2 * (m + 2) = α + 2 := by omega
    have he := (isBorderCandidate_iff.mp hbc').2 (m + 2) (by omega) (by rw [hr']; omega)
    rw [h1, h2] at he; exact he
  have hθ_v_lt_vn2 : Circle.angleDiff v₀ v < Circle.angleDiff v₀ v_next2 := by
    have hvn2_W : v_next2 = W' ⟨2 * k + 1 - (m + 2), by omega⟩ := by
      have h2 : α + 2 = 2 * (m + 2) := by omega
      simpa only [v_next2, starVertex_def, h2] using hW'_even (m + 2) (by omega) (by omega)
    rw [← hW'k, hvn2_W]; exact hW'_mono (Fin.mk_lt_mk.mpr (by omega))
  have hθ_vn2_le_w : Circle.angleDiff v₀ v_next2 ≤ Circle.angleDiff v₀ w := by
    by_contra hlt; push Not at hlt
    exact not_allEdges_from_start_in_openArc hD₁.1.1 hvn_P_edge
      (hD₁.1.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨T₂, hT₂_mem, hw_edge⟩)
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_vnext_lt_v.trans hθ_v_lt_vn2)).mpr
        ⟨hθ_w_io.1, hlt⟩)
  have hθ_v_lt_w : Circle.angleDiff v₀ v < Circle.angleDiff v₀ w :=
    hθ_v_lt_vn2.trans_le hθ_vn2_le_w
  have hz_arc : z = v₀ ∨ z = v_next ∨ Circle.IsStrictCyclicTriple v₀ z v_next := by
    rcases eq_or_ne z v₀ with hz0 | hz_ne
    · exact Or.inl hz0
    · exact Or.inr (Or.inr (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨angleDiff_pos_of_ne' hz_ne, hθ_z_lt_vnext⟩))
  obtain ⟨a, b, hab, ha_arc⟩ :=
    la_find_linkable_pair hD₁.1 hS₁_mem hT₂_mem hT_ne hmin' hvαz_S₁ huv₁ hw_edge
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hθ_vnext_lt_v.trans hθ_v_lt_w)).mpr
        ⟨hθ_vnext_lt_v, hθ_v_lt_w⟩)
      htr_vn_w_vα
      ((Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨hθ_vnext_pos, hθ_vnext_lt_v.trans hθ_v_lt_vα⟩).rotate)
      hz_arc
  have ha_ne_vα : a ≠ vα := by
    intro heq
    have hθ_a_lt : Circle.angleDiff v₀ a < Circle.angleDiff v₀ vα := by
      rcases ha_arc with rfl | rfl | htr
      · rw [Circle.angleDiff_self']; exact hθ_vnext_pos.trans (hθ_vnext_lt_v.trans hθ_v_lt_vα)
      · exact hθ_z_lt_vnext.trans (hθ_vnext_lt_v.trans hθ_v_lt_vα)
      · exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr).2.trans
          (hθ_z_lt_vnext.trans (hθ_vnext_lt_v.trans hθ_v_lt_vα))
    rw [heq] at hθ_a_lt; exact lt_irrefl _ hθ_a_lt
  have hgt1 : 1 < (linkableBetweenPairs S₁ T₂).card :=
    Finset.one_lt_card.mpr ⟨(a, b), mem_linkableBetweenPairs_iff.mpr hab,
      (vα, v_next), mem_linkableBetweenPairs_iff.mpr hT_link,
      fun h ↦ ha_ne_vα (Prod.ext_iff.mp h).1⟩
  have hcard1 := hD₁.card_linkableBetweenPairs_eq_one hS₁_mem hT₂_mem hT_ne
  omega

/-- **Proposition (`prop_yield_border_star`)**: Every maximal star decomposition `D` of a cyclic
polygon `P` with minimal edge `(u, v)` can be transformed by a finite sequence of maximal diagonal
flips into a maximal star decomposition `D'` containing the border star `S^*(P, v)`. -/
theorem prop_yield_border_star {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) {u v : Circle} (hmin : P.IsMinimalEdge u v) :
    ∃ D' : Finset (Sym2 Circle), ∃ S : CyclicPolygon,
      P.IsMaximalStarDecomp D' ∧ P.DiagFlipReachable D D' ∧
      S ∈ P.starDecompStars D' ∧ P.IsBorderStar v S := by
  obtain ⟨D₁, S₁, hD₁, hreach₁, hS₁_mem, huv₁, hleast⟩ := exists_min_reachable_star hD hmin
  have hbc₁ : P.IsBorderCandidate v S₁ :=
    minimizer_isBorderCandidate hmin hD₁ hreach₁ hS₁_mem huv₁ hleast
  exact ⟨D₁, S₁, hD₁, hreach₁, hS₁_mem, borderCandidate_isBorderStar hmin hD₁ hS₁_mem hbc₁⟩

/-- Whenever `P` admits a maximal star decomposition and `(u, v)` is a minimal edge of `P`, the
border star `S^*(P, v)` exists and is unique. -/
theorem exists_unique_borderStar_of_maximalStarDecomp {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) {u v : Circle}
    (hmin : P.IsMinimalEdge u v) :
    ∃! S : CyclicPolygon, P.IsBorderStar v S := by
  obtain ⟨_, S, _, _, _, hS⟩ := prop_yield_border_star hD hmin
  exact ⟨S, hS, fun _ hS' ↦ hS'.unique hS⟩

end PropYieldBorderStar

end CyclicPolygon

end Papers.arxiv_2601_14585
