module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10062.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Bichromatic 3-Spanner and `(3 - ε)` Lower Bound

This module formalizes the one-dimensional bichromatic 3-spanner construction and the
one-dimensional realization of the Bose et al. `(3 - ε)` lower bound from
"Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 5):

* `oneDimThreeSpanner`: connects each point of `R` (resp. `B`) to its closest left and right
  neighbors in `B` (resp. `R`), when nonempty.
* `oneDimThreeSpanner_le`: `oneDimThreeSpanner R B ≤ bipartitePointGraph R B`.
* `card_oneDimThreeSpanner_edges_le`: at most `2 * (R.card + B.card) - 3` edges for nonempty
  disjoint `R, B : Finset ℝ`.
* `oneDimThreeSpanner_isSpanner`: stretch at most `3`.
* `exists_oneDim_three_spanner`: existential 1D bichromatic 3-spanner theorem.
* `bose_lower_bound_oneDim`: one-dimensional `Ω(n ^ 2)` edge lower bound for stretch `3 - ε`.

## Main declarations

* `Papers.arxiv_2607_10062.oneDimThreeSpanner`, `Papers.arxiv_2607_10062.oneDimThreeSpanner_le`
* `Papers.arxiv_2607_10062.card_oneDimThreeSpanner_edges_le`
* `Papers.arxiv_2607_10062.oneDimThreeSpanner_isSpanner`
* `Papers.arxiv_2607_10062.exists_oneDim_three_spanner`
* `Papers.arxiv_2607_10062.bose_lower_bound_oneDim`

## Source correspondence

* Section 5 (`onedim.tex`): `prop:3` and the 1D Bose et al. lower bound.
-/

public section

namespace Papers.arxiv_2607_10062

private theorem dist_eq_sub_of_le_1d {x y : ℝ} (h : x ≤ y) : dist x y = y - x := by
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem dist_eq_sub_of_ge_1d {x y : ℝ} (h : y ≤ x) : dist x y = x - y := by
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]

section OneDimThreeSpanner

/-- `IsMaxFilterLt Y s t` holds when `Y.filter (· < s)` is nonempty with maximum `t`. -/
def IsMaxFilterLt (Y : Finset ℝ) (s t : ℝ) : Prop :=
  ∃ h : (Y.filter (· < s)).Nonempty, (Y.filter (· < s)).max' h = t

/-- `IsMinFilterGt Y s t` holds when `Y.filter (s < ·)` is nonempty with minimum `t`. -/
def IsMinFilterGt (Y : Finset ℝ) (s t : ℝ) : Prop :=
  ∃ h : (Y.filter (s < ·)).Nonempty, (Y.filter (s < ·)).min' h = t

private theorem isMaxFilterLt_iff {Y : Finset ℝ} {s t : ℝ} :
    IsMaxFilterLt Y s t ↔ t ∈ Y ∧ t < s ∧ ∀ y ∈ Y, y < s → y ≤ t := by
  constructor
  · rintro ⟨h, rfl⟩; have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
    exact ⟨hm.1, hm.2, fun y hy hys => Finset.le_max' _ y (Finset.mem_filter.mpr ⟨hy, hys⟩)⟩
  · rintro ⟨ht, hts, hmax⟩
    have hne : (Y.filter (· < s)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩⟩
    exact ⟨hne, le_antisymm (Finset.max'_le _ hne _ fun y hy =>
      hmax y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
      (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht, hts⟩))⟩

private theorem isMinFilterGt_iff {Y : Finset ℝ} {s t : ℝ} :
    IsMinFilterGt Y s t ↔ t ∈ Y ∧ s < t ∧ ∀ y ∈ Y, s < y → t ≤ y := by
  constructor
  · rintro ⟨h, rfl⟩; have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact ⟨hm.1, hm.2, fun y hy hsy => Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy, hsy⟩)⟩
  · rintro ⟨ht, hst, hmin⟩
    have hne : (Y.filter (s < ·)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hst⟩⟩
    exact ⟨hne, le_antisymm (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, hst⟩))
      (Finset.le_min' _ hne _ fun y hy =>
        hmin y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)⟩

/-- Directed neighbor relation generating `oneDimThreeSpanner R B`. -/
@[reducible]
def oneDimThreeSpannerDir (R B : Finset ℝ) (s t : ℝ) : Prop :=
  (s ∈ R ∧ (IsMaxFilterLt B s t ∨ IsMinFilterGt B s t)) ∨
    (s ∈ B ∧ (IsMaxFilterLt R s t ∨ IsMinFilterGt R s t))

private theorem bipartite_of_oneDimThreeSpannerDir {R B : Finset ℝ} {s t : ℝ}
    (h : oneDimThreeSpannerDir R B s t) : (bipartitePointGraph R B).Adj s t := by
  rw [bipartitePointGraph_adj]
  rcases h with ⟨hs, ht | ht⟩ | ⟨hs, ht | ht⟩
  · obtain ⟨htB, hts, _⟩ := isMaxFilterLt_iff.mp ht; exact ⟨hts.ne', Or.inl ⟨hs, htB⟩⟩
  · obtain ⟨htB, hst, _⟩ := isMinFilterGt_iff.mp ht; exact ⟨hst.ne, Or.inl ⟨hs, htB⟩⟩
  · obtain ⟨htR, hts, _⟩ := isMaxFilterLt_iff.mp ht; exact ⟨hts.ne', Or.inr ⟨hs, htR⟩⟩
  · obtain ⟨htR, hst, _⟩ := isMinFilterGt_iff.mp ht; exact ⟨hst.ne, Or.inr ⟨hs, htR⟩⟩

/-- The 1D bichromatic 3-spanner on `R` and `B`: connects each point `s ∈ R` to
`max (B.filter (· < s))` and `min (B.filter (s < ·))` (when nonempty), and symmetrically for
`s ∈ B`. -/
def oneDimThreeSpanner (R B : Finset ℝ) : SimpleGraph ℝ where
  Adj u v := oneDimThreeSpannerDir R B u v ∨ oneDimThreeSpannerDir R B v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h
    · exact (bipartite_of_oneDimThreeSpannerDir h).ne rfl
    · exact (bipartite_of_oneDimThreeSpannerDir h).ne rfl⟩

@[simp]
theorem oneDimThreeSpanner_adj (R B : Finset ℝ) (u v : ℝ) :
    (oneDimThreeSpanner R B).Adj u v ↔
      oneDimThreeSpannerDir R B u v ∨ oneDimThreeSpannerDir R B v u :=
  Iff.rfl

theorem oneDimThreeSpanner_comm (R B : Finset ℝ) :
    oneDimThreeSpanner R B = oneDimThreeSpanner B R := by
  ext u v; simp only [oneDimThreeSpanner_adj]; tauto

/-- Every edge of `oneDimThreeSpanner R B` belongs to `bipartitePointGraph R B`. -/
theorem oneDimThreeSpanner_le (R B : Finset ℝ) :
    oneDimThreeSpanner R B ≤ bipartitePointGraph R B := fun _ _ h =>
  h.elim bipartite_of_oneDimThreeSpannerDir fun h' => (bipartite_of_oneDimThreeSpannerDir h').symm

/-- Finite edge-set instance for `oneDimThreeSpanner R B`. -/
noncomputable scoped instance fintypeEdgeSetOneDimThreeSpanner (R B : Finset ℝ) :
    Fintype (oneDimThreeSpanner R B).edgeSet := by
  classical
  exact (Set.Finite.subset (bipartitePointGraph R B).edgeSet.toFinite
    (SimpleGraph.edgeSet_subset_edgeSet.mpr (oneDimThreeSpanner_le R B))).fintype

private theorem card_optEdge_biUnion_le (X : Finset ℝ) (P : ℝ → Prop) [DecidablePred P]
    (f : ∀ s, P s → Sym2 ℝ) :
    (X.biUnion fun s => if h : P s then ({f s h} : Finset (Sym2 ℝ)) else ∅).card ≤
      (X.filter P).card := by
  classical
  have hsub : (X.biUnion fun s => if h : P s then ({f s h} : Finset (Sym2 ℝ)) else ∅) ⊆
      (X.filter P).biUnion fun s => if h : P s then {f s h} else ∅ := by
    intro e he; rw [Finset.mem_biUnion] at he ⊢; obtain ⟨s, hs, he'⟩ := he
    split_ifs at he' with hne
    · exact ⟨s, Finset.mem_filter.mpr ⟨hs, hne⟩, by simp [hne, Finset.mem_singleton.mp he']⟩
    · simp at he'
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  calc ∑ s ∈ X.filter P, (if h : P s then ({f s h} : Finset (Sym2 ℝ)) else ∅).card
      ≤ ∑ _s ∈ X.filter P, 1 := Finset.sum_le_sum fun s _ => by split_ifs <;> simp
    _ = (X.filter P).card := by simp

private theorem card_dirUnion_add_one_le {R B : Finset ℝ} (hdisj : Disjoint R B)
    (s0 : ℝ) (hs0 : s0 ∈ (R ∪ B : Finset ℝ)) (P : Finset ℝ → ℝ → Prop)
    [DecidablePred (P R)] [DecidablePred (P B)]
    (f : ∀ Y s, P Y s → Sym2 ℝ) (hnotR : s0 ∈ R → ¬ P B s0) (hnotB : s0 ∈ B → ¬ P R s0) :
    ((R.biUnion fun s => if h : P B s then ({f B s h} : Finset (Sym2 ℝ)) else ∅) ∪
      (B.biUnion fun s => if h : P R s then ({f R s h} : Finset (Sym2 ℝ)) else ∅)).card + 1 ≤
      R.card + B.card := by
  have h1 := le_trans (Finset.card_union_le
      (R.biUnion fun s => if h : P B s then ({f B s h} : Finset (Sym2 ℝ)) else ∅)
      (B.biUnion fun s => if h : P R s then ({f R s h} : Finset (Sym2 ℝ)) else ∅))
    (add_le_add (card_optEdge_biUnion_le R (P B) (f B)) (card_optEdge_biUnion_le B (P R) (f R)))
  have h2 : (R.filter (P B)).card + (B.filter (P R)).card =
      (R.filter (P B) ∪ B.filter (P R)).card :=
    (Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))).symm
  have h3 : R.filter (P B) ∪ B.filter (P R) ⊆ (R ∪ B).erase s0 := by
    intro s hs; refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; rcases Finset.mem_union.mp hs with h | h
      · exact hnotR (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
      · exact hnotB (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact Finset.mem_union_left B (Finset.mem_filter.mp hs).1
      · exact Finset.mem_union_right R (Finset.mem_filter.mp hs).1
  have h4 := Finset.card_erase_add_one hs0
  have h5 := Finset.card_union_of_disjoint hdisj
  have h6 := Finset.card_le_card h3
  omega

private theorem exists_adjacent_opposite_aux {R B : Finset ℝ}
    (hdisj : Disjoint R B) (hB : B.Nonempty)
    {sMin : ℝ} (hsMinR : sMin ∈ R) (hsMin_le : ∀ z ∈ R ∪ B, sMin ≤ z) :
    ∃ x y : ℝ, x < y ∧ x ∈ R ∧ y ∈ B ∧ ∀ z ∈ R ∪ B, ¬ (x < z ∧ z < y) := by
  let y := B.min' hB; have hyB : y ∈ B := Finset.min'_mem B hB
  have hlt : sMin < y := lt_of_le_of_ne (hsMin_le y (Finset.mem_union_right R hyB))
    fun h => Finset.disjoint_left.mp hdisj hsMinR (h ▸ hyB)
  have hA : (R.filter (· < y)).Nonempty := ⟨sMin, Finset.mem_filter.mpr ⟨hsMinR, hlt⟩⟩
  let x := (R.filter (· < y)).max' hA
  have hx_mem := Finset.mem_filter.mp (Finset.max'_mem _ hA)
  refine ⟨x, y, hx_mem.2, hx_mem.1, hyB, fun z hz ⟨hxz, hzy⟩ => ?_⟩
  rcases Finset.mem_union.mp hz with hzR | hzB
  · exact absurd (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hzR, hzy⟩)) (not_le_of_gt hxz)
  · exact absurd (Finset.min'_le B z hzB) (not_le_of_gt hzy)

/-- The 1D bichromatic 3-spanner on nonempty disjoint `R, B` has at most `2 * (R.card + B.card) - 3`
edges. -/
theorem card_oneDimThreeSpanner_edges_le {R B : Finset ℝ}
    (hdisj : Disjoint R B) (hR : R.Nonempty) (hB : B.Nonempty)
    [Fintype (oneDimThreeSpanner R B).edgeSet] :
    (oneDimThreeSpanner R B).edgeFinset.card + 3 ≤ 2 * (R.card + B.card) := by
  classical
  let leftE : Finset ℝ → Finset ℝ → Finset (Sym2 ℝ) := fun X Y =>
    X.biUnion fun s =>
      if h : (Y.filter (· < s)).Nonempty then {s(s, (Y.filter (· < s)).max' h)} else ∅
  let rightE : Finset ℝ → Finset ℝ → Finset (Sym2 ℝ) := fun X Y =>
    X.biUnion fun s =>
      if h : (Y.filter (s < ·)).Nonempty then {s(s, (Y.filter (s < ·)).min' h)} else ∅
  have mem_left : ∀ {X Y : Finset ℝ} {s t : ℝ}, s ∈ X → IsMaxFilterLt Y s t →
      s(s, t) ∈ leftE X Y := fun {X Y s t} hs h => by
    obtain ⟨htY, hts, hmax⟩ := isMaxFilterLt_iff.mp h
    have hne : (Y.filter (· < s)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨htY, hts⟩⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, by simp [hne, le_antisymm (Finset.max'_le _ hne _
      fun y hy => hmax y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
      (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨htY, hts⟩))]⟩
  have mem_right : ∀ {X Y : Finset ℝ} {s t : ℝ},
      s ∈ X → IsMinFilterGt Y s t → s(s, t) ∈ rightE X Y := fun {X Y s t} hs h => by
    obtain ⟨htY, hst, hmin⟩ := isMinFilterGt_iff.mp h
    have hne : (Y.filter (s < ·)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨htY, hst⟩⟩
    exact Finset.mem_biUnion.mpr ⟨s, hs, by simp [hne, le_antisymm
      (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨htY, hst⟩)) (Finset.le_min' _ hne _
      fun y hy => hmin y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)]⟩
  let EL := leftE R B ∪ leftE B R; let ER := rightE R B ∪ rightE B R
  have hsub : (oneDimThreeSpanner R B).edgeFinset ⊆ EL ∪ ER := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he; induction e with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, oneDimThreeSpanner_adj] at he
      rcases he with (⟨hu, hv | hv⟩ | ⟨hu, hv | hv⟩) | (⟨hv, hu | hu⟩ | ⟨hv, hu | hu⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_left hu hv))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_right hu hv))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_left hu hv))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_right hu hv))
      · rw [Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_left hv hu))
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_right hv hu))
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_left hv hu))
      · rw [Sym2.eq_swap]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_right hv hu))
  let S := R ∪ B; have hS : S.Nonempty := hR.mono Finset.subset_union_left
  have hEL_card : EL.card + 1 ≤ R.card + B.card :=
    card_dirUnion_add_one_le hdisj (S.min' hS) (Finset.min'_mem S hS)
      (fun Y s => (Y.filter (· < s)).Nonempty) (fun Y s h => s(s, (Y.filter (· < s)).max' h))
      (fun _ ⟨y, hy⟩ => absurd (Finset.min'_le S y (Finset.mem_union_right _
        (Finset.mem_filter.mp hy).1)) (not_le_of_gt (Finset.mem_filter.mp hy).2))
      (fun _ ⟨y, hy⟩ => absurd (Finset.min'_le S y (Finset.mem_union_left _
        (Finset.mem_filter.mp hy).1)) (not_le_of_gt (Finset.mem_filter.mp hy).2))
  have hER_card : ER.card + 1 ≤ R.card + B.card :=
    card_dirUnion_add_one_le hdisj (S.max' hS) (Finset.max'_mem S hS)
      (fun Y s => (Y.filter (s < ·)).Nonempty) (fun Y s h => s(s, (Y.filter (s < ·)).min' h))
      (fun _ ⟨y, hy⟩ => absurd (Finset.le_max' S y (Finset.mem_union_right _
        (Finset.mem_filter.mp hy).1)) (not_le_of_gt (Finset.mem_filter.mp hy).2))
      (fun _ ⟨y, hy⟩ => absurd (Finset.le_max' S y (Finset.mem_union_left _
        (Finset.mem_filter.mp hy).1)) (not_le_of_gt (Finset.mem_filter.mp hy).2))
  have hinter_pos : 1 ≤ (EL ∩ ER).card := by
    have hinter_of : ∀ {X Y : Finset ℝ} {x y : ℝ}, x < y → x ∈ X → y ∈ Y →
        (∀ z ∈ X ∪ Y, ¬ (x < z ∧ z < y)) →
        (∀ s t, s ∈ X → IsMinFilterGt Y s t → s(s, t) ∈ ER) →
        (∀ s t, s ∈ Y → IsMaxFilterLt X s t → s(s, t) ∈ EL) → 1 ≤ (EL ∩ ER).card := by
      intro X Y x y hxy hx hy hno hR_mem hL_mem
      have h1 : IsMinFilterGt Y x y := isMinFilterGt_iff.mpr
        ⟨hy, hxy, fun z hz hxz => le_of_not_gt fun hyz =>
          hno z (Finset.mem_union_right X hz) ⟨hxz, hyz⟩⟩
      have h2 : IsMaxFilterLt X y x := isMaxFilterLt_iff.mpr
        ⟨hx, hxy, fun z hz hzy => le_of_not_gt fun hzx =>
          hno z (Finset.mem_union_left Y hz) ⟨hzx, hzy⟩⟩
      refine Finset.card_pos.mpr ⟨s(x, y), Finset.mem_inter.mpr ⟨?_, hR_mem x y hx h1⟩⟩
      rw [Sym2.eq_swap]; exact hL_mem y x hy h2
    rcases Finset.mem_union.mp (Finset.min'_mem S hS) with hsMinR | hsMinB
    · obtain ⟨x, y, hxy, hxR, hyB, hno⟩ :=
        exists_adjacent_opposite_aux hdisj hB hsMinR (Finset.min'_le S)
      exact hinter_of hxy hxR hyB hno (fun s t hs ht => Finset.mem_union_left _ (mem_right hs ht))
        (fun s t hs ht => Finset.mem_union_right _ (mem_left hs ht))
    · obtain ⟨x, y, hxy, hxB, hyR, hno⟩ := exists_adjacent_opposite_aux hdisj.symm hR hsMinB
        (fun z hz => Finset.min'_le S z (Finset.mem_union.mpr (Finset.mem_union.mp hz).symm))
      exact hinter_of hxy hxB hyR hno (fun s t hs ht => Finset.mem_union_right _ (mem_right hs ht))
        (fun s t hs ht => Finset.mem_union_left _ (mem_left hs ht))
  have hcard_le := Finset.card_le_card hsub
  have hunion := Finset.card_union_add_card_inter EL ER
  omega

private theorem threeSpanner_directed_aux :
    ∀ (n : ℕ) (R B : Finset ℝ), Disjoint R B →
      ∀ a b : ℝ, a ∈ R → b ∈ B → a < b →
        ((R ∪ B).filter fun x => a < x ∧ x ≤ b).card ≤ n →
        ∃ p : (oneDimThreeSpanner R B).Walk a b, walkWeight dist p ≤ 3 * (b - a) := by
  intro n; induction n with
  | zero =>
    intro R B _ a b _ hb hab hcard
    have hne : ((R ∪ B).filter fun x => a < x ∧ x ≤ b).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_right R hb, hab, le_rfl⟩⟩
    have hpos := Finset.card_pos.mpr hne; omega
  | succ n ih =>
    intro R B hdisj a b ha hb hab hcard; let H := oneDimThreeSpanner R B
    have hBright : (B.filter (a < ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
    let l1 := (B.filter (a < ·)).min' hBright
    have hl1_mem := Finset.mem_filter.mp (Finset.min'_mem _ hBright)
    have hl1_B : l1 ∈ B := hl1_mem.1; have hal1 : a < l1 := hl1_mem.2
    have hl1_le_b : l1 ≤ b := Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hab⟩)
    have hadj_a_l1 : H.Adj a l1 := Or.inl (Or.inl ⟨ha, Or.inr ⟨hBright, rfl⟩⟩)
    rcases eq_or_lt_of_le hl1_le_b with rfl | hl1_lt_b
    · refine ⟨SimpleGraph.Walk.cons hadj_a_l1 SimpleGraph.Walk.nil, ?_⟩
      rw [walkWeight_cons, walkWeight_nil, add_zero, dist_eq_sub_of_le_1d hal1.le]; linarith
    · have hRleft : (R.filter (· < l1)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hal1⟩⟩
      let r1 := (R.filter (· < l1)).max' hRleft
      have hr1_mem := Finset.mem_filter.mp (Finset.max'_mem _ hRleft)
      have hr1_R : r1 ∈ R := hr1_mem.1; have hr1_lt_l1 : r1 < l1 := hr1_mem.2
      have ha_le_r1 : a ≤ r1 := Finset.le_max' _ a (Finset.mem_filter.mpr ⟨ha, hal1⟩)
      have hadj_l1_r1 : H.Adj l1 r1 := Or.inl (Or.inr ⟨hl1_B, Or.inl ⟨hRleft, rfl⟩⟩)
      have hr1_lt_b : r1 < b := lt_trans hr1_lt_l1 hl1_lt_b
      have hRb : (R.filter (· < b)).Nonempty := ⟨r1, Finset.mem_filter.mpr ⟨hr1_R, hr1_lt_b⟩⟩
      let rStar := (R.filter (· < b)).max' hRb
      have hrStar_mem := Finset.mem_filter.mp (Finset.max'_mem _ hRb)
      have hrStar_R : rStar ∈ R := hrStar_mem.1; have hrStar_lt_b : rStar < b := hrStar_mem.2
      have hr1_le_rStar : r1 ≤ rStar :=
        Finset.le_max' _ r1 (Finset.mem_filter.mpr ⟨hr1_R, hr1_lt_b⟩)
      have hadj_rStar_b : H.Adj rStar b := Or.inr (Or.inr ⟨hb, Or.inl ⟨hRb, rfl⟩⟩)
      rcases eq_or_lt_of_le hr1_le_rStar with hr_eq | hr1_lt_rStar
      · refine ⟨SimpleGraph.Walk.cons hadj_a_l1 (SimpleGraph.Walk.cons hadj_l1_r1
          (SimpleGraph.Walk.cons (hr_eq ▸ hadj_rStar_b : H.Adj r1 b) SimpleGraph.Walk.nil)), ?_⟩
        rw [walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero,
          dist_eq_sub_of_le_1d hal1.le, dist_eq_sub_of_ge_1d hr1_lt_l1.le,
          dist_eq_sub_of_le_1d hr1_lt_b.le]; linarith
      · have hl1_lt_rStar : l1 < rStar := by
          rcases lt_trichotomy l1 rStar with hlt | heq | hgt
          · exact hlt
          · exact absurd (heq ▸ hrStar_R) (Finset.disjoint_right.mp hdisj hl1_B)
          · exact absurd (Finset.le_max' _ rStar (Finset.mem_filter.mpr ⟨hrStar_R, hgt⟩))
              (not_le_of_gt hr1_lt_rStar)
        have hssub : ((B ∪ R).filter fun x => l1 < x ∧ x ≤ rStar) ⊂
            ((R ∪ B).filter fun x => a < x ∧ x ≤ b) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_union_right R hb, hab, le_rfl⟩, ?_⟩
            intro hb'; exact absurd (Finset.mem_filter.mp hb').2.2 (not_le_of_gt hrStar_lt_b)
          · intro x hx; obtain ⟨hxBR, hxl1, hxrStar⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr
              ⟨Finset.union_comm B R ▸ hxBR, lt_trans hal1 hxl1, le_trans hxrStar hrStar_lt_b.le⟩
        have hcard' : ((B ∪ R).filter fun x => l1 < x ∧ x ≤ rStar).card ≤ n := by
          have hlt := Finset.card_lt_card hssub; omega
        obtain ⟨q, hq⟩ := ih B R hdisj.symm l1 rStar hl1_B hrStar_R hl1_lt_rStar hcard'
        refine ⟨SimpleGraph.Walk.cons hadj_a_l1
          ((q.mapLe (le_of_eq (oneDimThreeSpanner_comm B R))).append
            (SimpleGraph.Walk.cons hadj_rStar_b SimpleGraph.Walk.nil)), ?_⟩
        rw [walkWeight_cons, walkWeight_append, walkWeight_mapLe, walkWeight_cons,
          walkWeight_nil, add_zero, dist_eq_sub_of_le_1d hal1.le,
          dist_eq_sub_of_le_1d hrStar_lt_b.le]; linarith

/-- `oneDimThreeSpanner R B` is a Euclidean 3-spanner of `bipartitePointGraph R B` whenever `R`
and `B` are disjoint. -/
theorem oneDimThreeSpanner_isSpanner {R B : Finset ℝ} (hdisj : Disjoint R B) :
    IsEuclideanSpanner (bipartitePointGraph R B) (oneDimThreeSpanner R B) 3 := by
  refine ⟨oneDimThreeSpanner_le R B, fun u v huv => ?_⟩
  rw [bipartitePointGraph_adj] at huv
  rcases huv with ⟨hne, ⟨huR, hvB⟩ | ⟨huB, hvR⟩⟩
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · obtain ⟨p, hp⟩ := threeSpanner_directed_aux _ R B hdisj u v huR hvB huv le_rfl
      exact ⟨p, by rwa [dist_eq_sub_of_le_1d huv.le]⟩
    · obtain ⟨p, hp⟩ := threeSpanner_directed_aux _ B R hdisj.symm v u hvB huR hvu le_rfl
      refine ⟨(p.mapLe (le_of_eq (oneDimThreeSpanner_comm B R))).reverse, ?_⟩
      rw [walkWeight_reverse _ dist_comm, walkWeight_mapLe, dist_eq_sub_of_ge_1d hvu.le]
      exact hp
  · rcases lt_or_gt_of_ne hne with huv | hvu
    · obtain ⟨p, hp⟩ := threeSpanner_directed_aux _ B R hdisj.symm u v huB hvR huv le_rfl
      refine ⟨p.mapLe (le_of_eq (oneDimThreeSpanner_comm B R)), ?_⟩
      rw [walkWeight_mapLe, dist_eq_sub_of_le_1d huv.le]; exact hp
    · obtain ⟨p, hp⟩ := threeSpanner_directed_aux _ R B hdisj v u hvR huB hvu le_rfl
      refine ⟨p.reverse, ?_⟩
      rw [walkWeight_reverse _ dist_comm, dist_eq_sub_of_ge_1d hvu.le]; exact hp

/-- For any nonempty disjoint `R, B : Finset ℝ`, there exists a Euclidean 3-spanner of
`bipartitePointGraph R B` with at most `2 * (R.card + B.card) - 3` edges. -/
theorem exists_oneDim_three_spanner (R B : Finset ℝ)
    (hdisj : Disjoint R B) (hR : R.Nonempty) (hB : B.Nonempty) :
    ∃ H : SimpleGraph ℝ, ∃ _ : Fintype H.edgeSet,
      IsEuclideanSpanner (bipartitePointGraph R B) H 3 ∧
        H.edgeFinset.card + 3 ≤ 2 * (R.card + B.card) :=
  ⟨oneDimThreeSpanner R B, fintypeEdgeSetOneDimThreeSpanner R B,
    oneDimThreeSpanner_isSpanner hdisj, card_oneDimThreeSpanner_edges_le hdisj hR hB⟩

end OneDimThreeSpanner

section BoseLowerBoundOneDim

private theorem three_le_length_of_bipartite_walk_1d {V : Type*} {R B : Finset V}
    (hdisj : Disjoint R B) {H : SimpleGraph V} (hH : H ≤ bipartitePointGraph R B)
    {u v : V} (hu : u ∈ R) (hv : v ∈ B) (hnot : ¬ H.Adj u v) (p : H.Walk u v) :
    3 ≤ p.length := by
  match p with
  | .nil =>
    exact absurd hu (Finset.disjoint_right.mp hdisj hv)
  | .cons h₁ .nil =>
    exact absurd h₁ hnot
  | .cons (v := m) h₁ (.cons h₂ .nil) =>
    have hadj₁ := (bipartitePointGraph_adj R B _ _).mp (hH h₁)
    have hm : m ∈ B := by
      rcases hadj₁.2 with ⟨_, hm⟩ | ⟨huB, _⟩
      · exact hm
      · exact absurd hu (Finset.disjoint_right.mp hdisj huB)
    have hadj₂ := (bipartitePointGraph_adj R B _ _).mp (hH h₂)
    have hvR : v ∈ R := by
      rcases hadj₂.2 with ⟨hmR, _⟩ | ⟨_, hvR⟩
      · exact absurd hmR (Finset.disjoint_right.mp hdisj hm)
      · exact hvR
    exact absurd hvR (Finset.disjoint_right.mp hdisj hv)
  | .cons _ (.cons _ (.cons _ q)) =>
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem length_mul_le_walkWeight_1d {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ)
    (c : ℝ) (hc : ∀ ⦃x y : V⦄, G.Adj x y → c ≤ w x y) {u v : V} (p : G.Walk u v) :
    (p.length : ℝ) * c ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkWeight_cons]
    linarith [hc hadj]

private theorem bose_lower_bound_oneDim_small {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ R B : Finset ℝ,
      Disjoint R B ∧ R.card = (n + 1) / 2 ∧ B.card = n / 2 ∧ R.card + B.card = n ∧
        ∀ H : SimpleGraph ℝ,
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 - ε) →
            H = bipartitePointGraph R B ∧
              ∀ [Fintype H.edgeSet], H.edgeFinset.card = R.card * B.card := by
  classical
  let c : ℝ := ε / (6 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc_pos : 0 < c := by positivity
  let fR : ℕ → ℝ := fun i => (i : ℝ) * c
  let fB : ℕ → ℝ := fun j => 1 + (j : ℝ) * c
  let R : Finset ℝ := (Finset.range ((n + 1) / 2)).image fR
  let B : Finset ℝ := (Finset.range (n / 2)).image fB
  have hfR_inj : Function.Injective fR := fun i₁ i₂ h =>
    Nat.cast_injective (mul_right_cancel₀ hc_pos.ne' h)
  have hfB_inj : Function.Injective fB := fun j₁ j₂ h =>
    Nat.cast_injective (mul_right_cancel₀ hc_pos.ne' (add_left_cancel h))
  have hR_card : R.card = (n + 1) / 2 := by
    rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_range]
  have hB_card : B.card = n / 2 := by
    rw [Finset.card_image_of_injective _ hfB_inj, Finset.card_range]
  have hRB_card : R.card + B.card = n := by rw [hR_card, hB_card]; omega
  have hnc : (n : ℝ) * c = ε / 6 := by dsimp [c]; field_simp
  have hR_bounds : ∀ x ∈ R, 0 ≤ x ∧ x ≤ ε / 6 := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi
    have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i ≤ n)
    refine ⟨by positivity, ?_⟩
    calc (i : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right hin hc_pos.le
      _ = ε / 6 := hnc
  have hB_bounds : ∀ y ∈ B, 1 ≤ y ∧ y ≤ 1 + ε / 6 := by
    intro y hy; rw [Finset.mem_image] at hy; obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hj
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
    refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg j) hc_pos.le], ?_⟩
    have hjc : (j : ℝ) * c ≤ ε / 6 := calc
      (j : ℝ) * c ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_right hjn hc_pos.le
      _ = ε / 6 := hnc
    linarith
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]; intro p hpR hpB
    have h1 := (hR_bounds p hpR).2; have h2 := (hB_bounds p hpB).1; linarith
  have hdist_RB : ∀ x ∈ R, ∀ y ∈ B, 1 - ε / 6 ≤ dist x y ∧ dist x y ≤ 1 + ε / 6 := by
    intro x hx y hy
    obtain ⟨hx0, hx1⟩ := hR_bounds x hx
    obtain ⟨hy0, hy1⟩ := hB_bounds y hy
    rw [dist_eq_sub_of_le_1d (by linarith)]
    constructor <;> linarith
  refine ⟨R, B, hdisj, hR_card, hB_card, hRB_card, fun H hsp => ?_⟩
  have hEq : H = bipartitePointGraph R B := by
    refine le_antisymm hsp.1 ?_
    intro u v huv
    rw [bipartitePointGraph_adj] at huv
    by_contra hnot
    have hpair : ∃ r ∈ R, ∃ b ∈ B,
        (∃ p : H.Walk r b, walkWeight dist p ≤ (3 - ε) * dist r b) ∧ ¬ H.Adj r b := by
      rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
      · exact ⟨u, huR, v, hvB, hsp.2 ((bipartitePointGraph_adj R B u v).mpr huv), hnot⟩
      · have huv' : (bipartitePointGraph R B).Adj v u :=
          (bipartitePointGraph_adj R B v u).mpr ⟨huv.1.symm, Or.inl ⟨hvR, huB⟩⟩
        exact ⟨v, hvR, u, huB, hsp.2 huv', fun hvu => hnot ((H.adj_comm v u).mp hvu)⟩
    obtain ⟨r, hrR, b, hbB, ⟨p, hp⟩, hnot_rb⟩ := hpair
    have hlen : 3 ≤ p.length :=
      three_le_length_of_bipartite_walk_1d hdisj hsp.1 hrR hbB hnot_rb p
    have hadj_lb : ∀ ⦃x y : ℝ⦄, H.Adj x y → 1 - ε / 6 ≤ dist x y := by
      intro x y hxy
      have hxy' := (bipartitePointGraph_adj R B x y).mp (hsp.1 hxy)
      rcases hxy'.2 with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
      · exact (hdist_RB x hxR y hyB).1
      · rw [dist_comm]; exact (hdist_RB y hyR x hxB).1
    have hwalk_lb : 3 * (1 - ε / 6) ≤ walkWeight dist p := by
      have hlenR : (3 : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hlen
      have h1 : (3 : ℝ) * (1 - ε / 6) ≤ (p.length : ℝ) * (1 - ε / 6) :=
        mul_le_mul_of_nonneg_right hlenR (by linarith)
      exact le_trans h1 (length_mul_le_walkWeight_1d dist (1 - ε / 6) hadj_lb p)
    have hwalk_ub : walkWeight dist p ≤ (3 - ε) * (1 + ε / 6) := by
      have h3 : 0 ≤ 3 - ε := by linarith
      exact le_trans hp (mul_le_mul_of_nonneg_left (hdist_RB r hrR b hbB).2 h3)
    have hquad : 3 * (1 - ε / 6) ≤ (3 - ε) * (1 + ε / 6) := le_trans hwalk_lb hwalk_ub
    nlinarith [sq_pos_of_pos hε₀]
  refine ⟨hEq, fun [Fintype H.edgeSet] => ?_⟩
  subst hEq
  exact card_edgeFinset_bipartitePointGraph_eq hdisj

/-- One-dimensional Bose et al. lower bound: for any `ε > 0` and `n ≥ 2`, there exist disjoint
`R, B : Finset ℝ` of sizes `⌈n/2⌉` and `⌊n/2⌋` whose complete bipartite graph has no proper
`(3 - ε)`-spanner. -/
theorem bose_lower_bound_oneDim {ε : ℝ} (hε₀ : 0 < ε) {n : ℕ} (hn : 2 ≤ n) :
    ∃ R B : Finset ℝ,
      Disjoint R B ∧ R.card = (n + 1) / 2 ∧ B.card = n / 2 ∧ R.card + B.card = n ∧
        ∀ H : SimpleGraph ℝ,
          IsEuclideanSpanner (bipartitePointGraph R B) H (3 - ε) →
            H = bipartitePointGraph R B ∧
              ∀ [Fintype H.edgeSet], H.edgeFinset.card = R.card * B.card := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨R, B, hdisj, hRc, hBc, hRBc, hmain⟩ := bose_lower_bound_oneDim_small hε'0 hε'1 hn
  exact ⟨R, B, hdisj, hRc, hBc, hRBc, fun H hsp =>
    hmain H (hsp.mono_stretch (by linarith [min_le_left ε (1 / 2)]))⟩

end BoseLowerBoundOneDim

end Papers.arxiv_2607_10062

end
