module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa-Marie Jaser, Jacobo Torán, "The blue
   pebbling cost and the space in tree-like and negative Resolution", arXiv:2608.06443,
   https://arxiv.org/abs/2608.06443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06443.PebbleGames
public import CslibFrontier.Computability.Pebbling.Blocking
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Road Graphs, Path Contraction, and Minimal Blocking Sets

This module defines the road graphs `R(s, l)` of width `s` and length `l` (`l ≥ s`), establishes
their structural properties and black pebbling upper bound `Black(R(s, l)) ≤ s + 2`, proves the
blue-game path-contraction lemma `blueWins_of_bFreePath`, and proves the minimal blocking set
lower bound (`lem:chanLNV`) for both full road graphs and arbitrary ancestor slices.

## Main definitions

* `Papers.arxiv_2608_06443.RoadVertex`: 0-indexed vertices `(row, col)` of `R(s, l)` with
  `row : Fin s` and `col < l - s + row + 1`.
* `Papers.arxiv_2608_06443.roadDigraph`, `Papers.arxiv_2608_06443.roadSink`: the road graph
  `R(s, l)` of maximum in-degree `2` and its unique sink `(s - 1, l - 1)`.
* `Papers.arxiv_2608_06443.IsBlockingSet`, `Papers.arxiv_2608_06443.IsMinimalBlockingSet`:
  blocking sets and minimal blocking sets of a digraph for a target vertex.
* `Papers.arxiv_2608_06443.BFreePath`: directed paths avoiding a set `B`.
* `Papers.arxiv_2608_06443.SliceUnblocked`, `Papers.arxiv_2608_06443.roadSlice`: slice-level
  reachability and unblocked predicates on `R(s, l)`.

## Main results

* `Papers.arxiv_2608_06443.blackPebblingPrice_roadDigraph_le`: `Black(R(s, l)) ≤ s + 2`.
* `Papers.arxiv_2608_06443.blueWins_of_bFreePath`: contracting `B`-free paths preserves blue-game
  winnability.
* `Papers.arxiv_2608_06443.card_ge_of_slice_minimal_blocking`: minimal blocking set lower bound
  on any road-graph slice `roadSlice s l lo t`.
* `Papers.arxiv_2608_06443.card_ge_of_isMinimalBlockingSet`: Lemma `lem:chanLNV`, every minimal
  blocking set of `R(s, l)` spanning `d` layers with topmost width `q` has size at least
  `d + q - 1`.
-/

public section

namespace Papers.arxiv_2608_06443

open Cslib.Pebbling

section RoadGraphDef

/-- A vertex of the road graph `R(s, l)` of width `s` and length `l`: 0-indexed `(row, col)` with
`row : Fin s` and `col < l - s + row + 1`. -/
@[ext]
structure RoadVertex (s l : ℕ) where
  /-- The track/row index `0 ≤ row < s`. -/
  row : Fin s
  /-- The layer/column index `0 ≤ col < l - s + row + 1`. -/
  col : ℕ
  /-- Upper bound on the column index ensuring the terminal pyramid taper. -/
  col_lt : col < l - s + row.val + 1
deriving DecidableEq

/-- `RoadVertex s l` is finite. -/
instance instFintypeRoadVertex (s l : ℕ) : Fintype (RoadVertex s l) :=
  let _ : Fintype {p : Fin s × Fin (l + s + 1) // p.2.val < l - s + p.1.val + 1} :=
    Fintype.subtype (Finset.univ.filter fun p : Fin s × Fin (l + s + 1) =>
      p.2.val < l - s + p.1.val + 1) (by simp)
  Fintype.ofEquiv {p : Fin s × Fin (l + s + 1) // p.2.val < l - s + p.1.val + 1}
    { toFun := fun ⟨⟨r, c⟩, hc⟩ => ⟨r, c.val, hc⟩
      invFun := fun v => ⟨⟨v.row, ⟨v.col, by have := v.col_lt; have := v.row.isLt; omega⟩⟩,
        v.col_lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- The unique sink `(s - 1, l - 1)` of the road graph `R(s, l)` for `1 ≤ s ≤ l`. -/
@[expose] def roadSink {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) : RoadVertex s l :=
  ⟨⟨s - 1, by omega⟩, l - 1, by dsimp; omega⟩

/-- Row index of `roadSink`. -/
theorem roadSink_row {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) :
    (roadSink hs hl).row = ⟨s - 1, by omega⟩ := rfl

/-- Column index of `roadSink`. -/
theorem roadSink_col {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) :
    (roadSink hs hl).col = l - 1 := rfl

/-- The road graph `R(s, l)` of width `s` and length `l`. Edges advance the column by `1` via
horizontal edges `(i, j) → (i, j + 1)`, diagonal edges `(i, j) → (i + 1, j + 1)`, and wrap-around
edges `(s - 1, j) → (0, j + 1)` for `j < l - s`. -/
@[expose] def roadDigraph (s l : ℕ) : Digraph (RoadVertex s l) where
  Adj u v := v.col = u.col + 1 ∧
    (v.row = u.row ∨ v.row.val = u.row.val + 1 ∨
      (u.row.val + 1 = s ∧ v.row.val = 0 ∧ u.col < l - s))

/-- The column of any vertex in `R(s, l)` is strictly less than `l` when `s ≤ l`. -/
theorem RoadVertex.col_lt_length {s l : ℕ} (hl : s ≤ l) (v : RoadVertex s l) : v.col < l := by
  have := v.col_lt
  have := v.row.isLt
  omega

/-- The predecessor relation of `roadDigraph s l` is well-founded. -/
theorem wellFounded_roadDigraph (s l : ℕ) : WellFounded (roadDigraph s l).Adj :=
  (InvImage.wf RoadVertex.col wellFounded_lt).mono fun _ _ huv => by
    change _ < _
    have := huv.1
    omega

/-- The number of vertices of `R(s, l)` is at most `s * l` when `s ≤ l`. -/
theorem card_roadVertex_le {s l : ℕ} (hl : s ≤ l) : Fintype.card (RoadVertex s l) ≤ s * l := by
  let f : RoadVertex s l → Fin s × Fin l := fun v => (v.row, ⟨v.col, v.col_lt_length hl⟩)
  have hf : Function.Injective f := fun u v huv =>
    RoadVertex.ext (congrArg Prod.fst huv) (congrArg (fun p => p.2.val) huv)
  exact (Fintype.card_le_of_injective f hf).trans (by simp)

/-- Every vertex of `R(s, l)` has at most `2` predecessors. -/
theorem roadDigraph_inDegree_le_two {s l : ℕ} (v : RoadVertex s l) :
    ∃ p : Finset (RoadVertex s l), p.card ≤ 2 ∧ ∀ u, (roadDigraph s l).Adj u v → u ∈ p := by
  by_cases h0 : v.col = 0
  · refine ⟨∅, by simp, fun u huv => ?_⟩
    have := huv.1
    omega
  · let u₁ : RoadVertex s l := ⟨v.row, v.col - 1, by have := v.col_lt; omega⟩
    by_cases hr : v.row.val = 0
    · have hs : 1 ≤ s := by have := v.row.isLt; omega
      let u₂ : RoadVertex s l :=
        ⟨⟨s - 1, by omega⟩, v.col - 1, by dsimp; have := v.col_lt; omega⟩
      refine ⟨{u₁, u₂}, Finset.card_le_two, fun u huv => ?_⟩
      rcases huv with ⟨hcol, hrow | hdiag | ⟨hlast, _, _⟩⟩
      · exact Finset.mem_insert.2 (Or.inl (RoadVertex.ext hrow.symm (by dsimp [u₁]; omega)))
      · omega
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
          (RoadVertex.ext (Fin.ext (by dsimp [u₂]; omega)) (by dsimp [u₂]; omega))))
    · let u₂ : RoadVertex s l :=
        ⟨⟨v.row.val - 1, by have := v.row.isLt; omega⟩, v.col - 1,
          by dsimp; have := v.col_lt; omega⟩
      refine ⟨{u₁, u₂}, Finset.card_le_two, fun u huv => ?_⟩
      rcases huv with ⟨hcol, hrow | hdiag | ⟨_, hzero, _⟩⟩
      · exact Finset.mem_insert.2 (Or.inl (RoadVertex.ext hrow.symm (by dsimp [u₁]; omega)))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
          (RoadVertex.ext (Fin.ext (by dsimp [u₂]; omega)) (by dsimp [u₂]; omega))))
      · omega

/-- Every non-sink vertex of `R(s, l)` has an out-neighbor, so `roadSink` is the unique sink. -/
theorem roadDigraph_unique_sink {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) (v : RoadVertex s l)
    (hv : ∀ w, ¬ (roadDigraph s l).Adj v w) : v = roadSink hs hl := by
  have hvcol : v.col < l := v.col_lt_length hl
  by_cases hrow : v.row.val + 1 < s
  · exfalso
    let w : RoadVertex s l := ⟨⟨v.row.val + 1, hrow⟩, v.col + 1, by dsimp; have := v.col_lt; omega⟩
    exact hv w ⟨rfl, Or.inr (Or.inl rfl)⟩
  · have hr : v.row.val = s - 1 := by have := v.row.isLt; omega
    by_cases hc : v.col + 1 < l
    · exfalso
      let w : RoadVertex s l := ⟨v.row, v.col + 1, by omega⟩
      exact hv w ⟨rfl, Or.inl rfl⟩
    · exact RoadVertex.ext (Fin.ext (by simp [roadSink, hr])) (by simp [roadSink]; omega)

end RoadGraphDef

section BlackUpperBound

/-- The vertices of `R(s, l)` in layer (column) `j`. -/
@[expose] def roadLayer (s l j : ℕ) : Finset (RoadVertex s l) :=
  Finset.univ.filter fun v => v.col = j

/-- Helper: cardinality of a subset of `Fin s` whose values lie in `[a, b)`. -/
private theorem card_fin_interval_le {s a b : ℕ} (S : Finset (Fin s))
    (hS : ∀ r ∈ S, a ≤ r.val ∧ r.val < b) : S.card ≤ b - a := by
  let g : Fin (b - a) → ℕ := fun i => a + i.val
  have hsub : S.image Fin.val ⊆ Finset.univ.image g := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨r, hrS, rfl⟩
    obtain ⟨h1, h2⟩ := hS r hrS
    exact Finset.mem_image.2 ⟨⟨r.val - a, by omega⟩, Finset.mem_univ _, by simp [g]; omega⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hle
  exact hle.trans (Finset.card_image_le.trans (by simp))

/-- Helper: cardinality of a filtered subset of `roadLayer s l j` whose rows lie in `[a, b)`. -/
private theorem card_roadLayer_filter_le {s l j a b : ℕ} (p : RoadVertex s l → Prop)
    [DecidablePred p] (hp : ∀ v ∈ roadLayer s l j, p v → a ≤ v.row.val ∧ v.row.val < b) :
    ((roadLayer s l j).filter p).card ≤ b - a := by
  rw [← Finset.card_image_of_injOn (f := RoadVertex.row) (s := (roadLayer s l j).filter p)
    (fun u hu v hv huv => by
      simp only [Finset.mem_coe, Finset.mem_filter, roadLayer, Finset.mem_univ, true_and] at hu hv
      exact RoadVertex.ext huv (hu.1.trans hv.1.symm))]
  refine card_fin_interval_le _ fun r hr => ?_
  rcases Finset.mem_image.1 hr with ⟨v, hv, rfl⟩
  rw [Finset.mem_filter] at hv
  exact hp v hv.1 hv.2

/-- Every layer of `R(s, l)` has at most `s` vertices. -/
theorem card_roadLayer_le (s l j : ℕ) : (roadLayer s l j).card ≤ s := by
  have h := card_roadLayer_filter_le (s := s) (l := l) (j := j) (a := 0) (b := s)
    (fun _ => True) (fun v _ _ => ⟨Nat.zero_le _, v.row.isLt⟩)
  simpa using h

/-- Placing source vertices sequentially in `R(s, l)`. -/
private theorem exists_mTr_place_sources {s l : ℕ} (Q : Finset (RoadVertex s l))
    (hQ : ∀ v ∈ Q, v.col = 0) (hb : Q.card ≤ s + 2) :
    ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr ∅ ms Q := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨[], .refl⟩
  | @insert v Q hvQ ih =>
    obtain ⟨ms, hms⟩ := ih (fun w hw => hQ w (Finset.mem_insert_of_mem hw))
      (le_trans (Finset.card_le_card (Finset.subset_insert _ _)) hb)
    refine ⟨ms ++ [.place v], Cslib.LTS.MTr.stepR _ hms ⟨.place fun u huv => ?_, hb⟩⟩
    have := hQ v (Finset.mem_insert_self _ _)
    have := huv.1
    omega

/-- Sweep across one layer `j → j + 1` in `R(s, l)` (`j + 1 < l`) using at most `s + 2` pebbles.
Handles both cylindrical (`j < l - s`) and pyramid (`l - s ≤ j`) transitions uniformly. -/
private theorem exists_mTr_layer_step {s l j : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) (hj : j + 1 < l) :
    ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr
      (roadLayer s l j) ms (roadLayer s l (j + 1)) := by
  let r0 : ℕ := j - (l - s)
  have hr0_lt : r0 < s := by omega
  let cfg : ℕ → Finset (RoadVertex s l) := fun k =>
    (roadLayer s l j).filter (fun u => r0 + k ≤ u.row.val) ∪
      (roadLayer s l (j + 1)).filter (fun u => u.row.val ≤ r0 + k)
  -- Initial step from `roadLayer j` to `cfg 0`.
  have hinit :
      ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr (roadLayer s l j) ms (cfg 0) := by
    by_cases hcyl : j < l - s
    · have hr0_0 : r0 = 0 := by omega
      let v0 : RoadVertex s l := ⟨⟨0, by omega⟩, j + 1, by dsimp; omega⟩
      have hcfg0 : cfg 0 = insert v0 (roadLayer s l j) := by
        ext u
        simp only [cfg, hr0_0, Nat.add_zero, Finset.mem_union, Finset.mem_filter, roadLayer,
          Finset.mem_univ, true_and, Finset.mem_insert, Nat.zero_le, and_true]
        constructor
        · rintro (h | ⟨hcol, hrow⟩)
          · exact Or.inr h
          · exact Or.inl (RoadVertex.ext (Fin.ext (by dsimp [v0]; omega)) hcol)
        · rintro (rfl | h)
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact Or.inl h
      rw [hcfg0]
      refine ⟨[.place v0], .stepL ⟨.place fun u huv => ?_, ?_⟩ .refl⟩
      · simp only [roadLayer, Finset.mem_filter, Finset.mem_univ, true_and]
        have := huv.1; dsimp [v0] at this; omega
      · exact (Finset.card_insert_le _ _).trans
          ((Nat.add_le_add_right (card_roadLayer_le s l j) 1).trans (by omega))
    · have hcfg0 : cfg 0 = roadLayer s l j := by
        ext u
        simp only [cfg, Nat.add_zero, Finset.mem_union, Finset.mem_filter, roadLayer,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hcol, _⟩ | ⟨hcol, hrow⟩)
          · exact hcol
          · exfalso; have := u.col_lt; omega
        · intro hcol; left; exact ⟨hcol, by have := u.col_lt; omega⟩
      rw [hcfg0]
      exact ⟨[], .refl⟩
  -- Size invariant `|(cfg k)| ≤ s + 1` for `r0 + k < s`.
  have hcard_cfg : ∀ k, r0 + k < s → (cfg k).card ≤ s + 1 := by
    intro k hk
    have h1 : ((roadLayer s l j).filter (fun u => r0 + k ≤ u.row.val)).card ≤ s - (r0 + k) :=
      card_roadLayer_filter_le _ fun v _ hv => ⟨hv, v.row.isLt⟩
    have h2 : ((roadLayer s l (j + 1)).filter (fun u => u.row.val ≤ r0 + k)).card ≤ k + 1 := by
      have h := card_roadLayer_filter_le (s := s) (l := l) (j := j + 1) (a := r0) (b := r0 + k + 1)
        (fun u => u.row.val ≤ r0 + k) fun v hv hle => by
          have hvcol : v.col = j + 1 := (Finset.mem_filter.1 hv).2
          have := v.col_lt
          exact ⟨by omega, by omega⟩
      omega
    exact (Finset.card_union_le _ _).trans (by omega)
  -- Advancing `cfg k → cfg (k + 1)` by placing `(r0 + k + 1, j + 1)` and removing `(r0 + k, j)`.
  have hstep : ∀ k, r0 + k + 1 < s →
      ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr (cfg k) ms (cfg (k + 1)) := by
    intro k hk
    let vk : RoadVertex s l := ⟨⟨r0 + k + 1, hk⟩, j + 1, by dsimp; omega⟩
    let uk : RoadVertex s l := ⟨⟨r0 + k, by omega⟩, j, by dsimp; omega⟩
    have hp : (blackPebbleGame (roadDigraph s l) (s + 2)).Tr (cfg k) (.place vk)
        (insert vk (cfg k)) := by
      refine ⟨.place fun u huv => ?_,
        (Finset.card_insert_le _ _).trans (by have := hcard_cfg k (by omega); omega)⟩
      rcases huv with ⟨hcol, hrow | hdiag | ⟨_, hzero, _⟩⟩
      · simp only [cfg, Finset.mem_union, Finset.mem_filter, roadLayer, Finset.mem_univ, true_and]
        left
        have huc : u.col = j := by dsimp [vk] at hcol; omega
        have hur : u.row.val = r0 + k + 1 := by
          have := congrArg Fin.val hrow; dsimp [vk] at this; omega
        exact ⟨huc, by omega⟩
      · simp only [cfg, Finset.mem_union, Finset.mem_filter, roadLayer, Finset.mem_univ, true_and]
        left
        have huc : u.col = j := by dsimp [vk] at hcol; omega
        have hur : u.row.val = r0 + k := by dsimp [vk] at hdiag; omega
        exact ⟨huc, by omega⟩
      · dsimp [vk] at hzero; omega
    have heq : (insert vk (cfg k)).erase uk = cfg (k + 1) := by
      ext u
      simp only [Finset.mem_erase, Finset.mem_insert, cfg, Finset.mem_union, Finset.mem_filter,
        roadLayer, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, rfl | ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩⟩
        · exact Or.inr ⟨rfl, by dsimp [vk]; omega⟩
        · left
          refine ⟨hcol, ?_⟩
          by_contra hlt
          exact hne (RoadVertex.ext (Fin.ext (by dsimp [uk]; omega)) hcol)
        · exact Or.inr ⟨hcol, by omega⟩
      · rintro (⟨hcol, hrow⟩ | ⟨hcol, hrow⟩)
        · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨hcol, by omega⟩)⟩
          have := congrArg (fun x => x.row.val) h; dsimp [uk] at this; omega
        · refine ⟨fun h => ?_, ?_⟩
          · have := congrArg RoadVertex.col h; dsimp [uk] at this; omega
          · by_cases htop : u.row.val = r0 + k + 1
            · exact Or.inl (RoadVertex.ext (Fin.ext (by dsimp [vk]; omega)) hcol)
            · exact Or.inr (Or.inr ⟨hcol, by omega⟩)
    have hr : (blackPebbleGame (roadDigraph s l) (s + 2)).Tr (insert vk (cfg k)) (.remove uk)
        (cfg (k + 1)) := by
      rw [← heq]
      exact ⟨.remove, Finset.card_erase_le.trans
        ((Finset.card_insert_le _ _).trans (by have := hcard_cfg k (by omega); omega))⟩
    exact ⟨[.place vk, .remove uk], .stepL hp (.stepL hr .refl)⟩
  have hchain : ∀ k, r0 + k < s →
      ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr (cfg 0) ms (cfg k) := by
    intro k hk
    induction k with
    | zero => exact ⟨[], .refl⟩
    | succ k ih =>
      obtain ⟨ms₁, h₁⟩ := ih (by omega)
      obtain ⟨ms₂, h₂⟩ := hstep k hk
      exact ⟨ms₁ ++ ms₂, Cslib.LTS.MTr.comp _ h₁ h₂⟩
  obtain ⟨ms0, hms0⟩ := hinit
  obtain ⟨ms1, hms1⟩ := hchain (s - 1 - r0) (by omega)
  let vlast : RoadVertex s l := ⟨⟨s - 1, by omega⟩, j, by dsimp; omega⟩
  have hfinal : (cfg (s - 1 - r0)).erase vlast = roadLayer s l (j + 1) := by
    ext u
    simp only [Finset.mem_erase, cfg, Finset.mem_union, Finset.mem_filter, roadLayer,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, ⟨hcol, hrow⟩ | ⟨hcol, _⟩⟩
      · exfalso
        have := u.row.isLt
        exact hne (RoadVertex.ext (Fin.ext (by dsimp [vlast]; omega)) hcol)
      · exact hcol
    · intro hcol
      refine ⟨fun h => ?_, Or.inr ⟨hcol, by have := u.row.isLt; omega⟩⟩
      have := congrArg RoadVertex.col h; dsimp [vlast] at this; omega
  have hrem : (blackPebbleGame (roadDigraph s l) (s + 2)).Tr (cfg (s - 1 - r0)) (.remove vlast)
      (roadLayer s l (j + 1)) := by
    rw [← hfinal]
    exact ⟨.remove, Finset.card_erase_le.trans
      (by have := hcard_cfg (s - 1 - r0) (by omega); omega)⟩
  exact ⟨ms0 ++ ms1 ++ [.remove vlast],
    Cslib.LTS.MTr.stepR _ (Cslib.LTS.MTr.comp _ hms0 hms1) hrem⟩

/-- The black pebbling price of the road graph `R(s, l)` is at most `s + 2`. -/
theorem blackPebblingPrice_roadDigraph_le {s l : ℕ} (hs : 1 ≤ s) (hl : s ≤ l) :
    blackPebblingPrice (roadDigraph s l) (roadSink hs hl) ≤ s + 2 := by
  have hlayer : ∀ j < l,
      ∃ ms, (blackPebbleGame (roadDigraph s l) (s + 2)).MTr ∅ ms (roadLayer s l j) := by
    intro j hj
    induction j with
    | zero =>
      exact exists_mTr_place_sources (roadLayer s l 0)
        (fun v hv => (Finset.mem_filter.1 hv).2)
        ((card_roadLayer_le s l 0).trans (by omega))
    | succ j ih =>
      obtain ⟨ms₁, h₁⟩ := ih (by omega)
      obtain ⟨ms₂, h₂⟩ := exists_mTr_layer_step hs hl hj
      exact ⟨ms₁ ++ ms₂, Cslib.LTS.MTr.comp _ h₁ h₂⟩
  obtain ⟨ms, hms⟩ := hlayer (l - 1) (by omega)
  refine blackPebblingPrice_le ⟨ms, roadLayer s l (l - 1), hms, ?_⟩
  simp [roadLayer, roadSink]

end BlackUpperBound

section BlockingAndPathContraction

variable {V : Type*}

/-- A subset `B` of vertices is a **blocking set** for `z` in `G` if every directed path from a
source to `z` meets `B`. -/
def IsBlockingSet (G : Digraph V) (z : V) (B : Finset V) : Prop :=
  ¬ Unblocked G B z

/-- A blocking set `B` for `z` in `G` is **minimal** if no proper subset of `B` is a blocking set
for `z`. -/
def IsMinimalBlockingSet (G : Digraph V) (z : V) (B : Finset V) : Prop :=
  IsBlockingSet G z B ∧ ∀ B' : Finset V, B' ⊂ B → ¬ IsBlockingSet G z B'

/-- `BFreePath G B u v` holds when there is a directed path in `G` from `u` to `v` (possibly of
length `0`) whose vertices are all disjoint from `B`. -/
inductive BFreePath (G : Digraph V) (B : Finset V) : V → V → Prop where
  | refl {u : V} (hu : u ∉ B) : BFreePath G B u u
  | step {u w v : V} (hu : u ∉ B) (huw : G.Adj u w) (h : BFreePath G B w v) : BFreePath G B u v

/-- Every `B`-free path witnesses `ReflTransGen G.Adj`. -/
theorem BFreePath.reflTransGen {G : Digraph V} {B : Finset V} {u v : V}
    (h : BFreePath G B u v) : Relation.ReflTransGen G.Adj u v := by
  induction h with
  | refl => exact .refl
  | step _ huw _ ih => exact .head huw ih

/-- The starting vertex of a `B`-free path is not in `B`. -/
theorem BFreePath.start_notMem {G : Digraph V} {B : Finset V} {u v : V}
    (h : BFreePath G B u v) : u ∉ B := by
  cases h <;> assumption

/-- The ending vertex of a `B`-free path is not in `B`. -/
theorem BFreePath.end_notMem {G : Digraph V} {B : Finset V} {u v : V}
    (h : BFreePath G B u v) : v ∉ B := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

/-- Transitivity of `BFreePath`. -/
theorem BFreePath.trans {G : Digraph V} {B : Finset V} {u w v : V}
    (h₁ : BFreePath G B u w) (h₂ : BFreePath G B w v) : BFreePath G B u v := by
  induction h₁ with
  | refl => exact h₂
  | step hu huv _ ih => exact .step hu huv (ih h₂)

/-- Shrinking `B` preserves `BFreePath`. -/
theorem BFreePath.anti {G : Digraph V} {B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) {u v : V}
    (h : BFreePath G B₂ u v) : BFreePath G B₁ u v := by
  induction h with
  | refl hu => exact .refl (fun h => hu (hsub h))
  | step hu huv _ ih => exact .step (fun h => hu (hsub h)) huv ih

/-- Splitting a `B`-free path when inserting `x`: either it stays `(insert x B)`-free or it has a
`B`-free prefix from `u` to `x`. -/
theorem BFreePath.insert_cases [DecidableEq V] {G : Digraph V} {B : Finset V} {u v : V}
    (h : BFreePath G B u v) (x : V) :
    BFreePath G (insert x B) u v ∨ BFreePath G B u x := by
  induction h with
  | @refl u hu =>
    by_cases hux : u = x
    · exact Or.inr (hux ▸ .refl hu)
    · exact Or.inl (.refl (fun hm => (Finset.mem_insert.1 hm).elim hux hu))
  | @step u w v hu huw _ ih =>
    by_cases hux : u = x
    · exact Or.inr (hux ▸ .refl hu)
    · rcases ih with hfree | hto
      · exact Or.inl (.step (fun hm => (Finset.mem_insert.1 hm).elim hux hu) huw hfree)
      · exact Or.inr (.step hu huw hto)

/-- No non-trivial `B`-free path can end at a vertex whose predecessors all lie in `B`. -/
private theorem BFreePath.eq_of_forall_pred_mem {G : Digraph V} {B : Finset V} {u v : V}
    (h : BFreePath G B u v) (hpred : ∀ x, G.Adj x v → x ∈ B) : u = v := by
  induction h with
  | refl => rfl
  | @step u w v hu huw hrest ih =>
    have hwv := ih hpred
    subst hwv
    exact absurd (hpred u huw) hu

/-- **Path-contraction lemma for the blue pebble game**: if every red vertex `r ∈ R` is reachable
from some vertex `u ∈ U` via a `B`-free path, then `BlueWins G b B R` implies `BlueWins G b B U`.
-/
theorem blueWins_of_bFreePath [DecidableEq V] {G : Digraph V} {b : ℕ} {B R U : Finset V}
    (h : BlueWins G b B R) (hpath : ∀ r ∈ R, ∃ u ∈ U, BFreePath G B u r) :
    BlueWins G b B U := by
  induction h generalizing U with
  | @win b B R r hr hpred =>
    obtain ⟨u, huU, hp⟩ := hpath r hr
    have hur : u = r := hp.eq_of_forall_pred_mem hpred
    exact .win (hur ▸ huU) hpred
  | @step b' B R v hvB hvR _ _ ihB ihR =>
    by_cases hall : ∀ r ∈ R, ∃ u ∈ U, BFreePath G (insert v B) u r
    · refine .step_any v (ihB hall) (ihR fun r hr => ?_)
      rcases Finset.mem_insert.1 hr with hrv | hr'
      · exact ⟨v, Finset.mem_insert_self v U, by rw [hrv]; exact .refl hvB⟩
      · obtain ⟨u, huU, hp⟩ := hpath r hr'
        exact ⟨u, Finset.mem_insert_of_mem huU, hp⟩
    · push Not at hall
      obtain ⟨r, hrR, hno⟩ := hall
      obtain ⟨u, huU, hp⟩ := hpath r hrR
      have huv : BFreePath G B u v :=
        (hp.insert_cases v).resolve_left fun hf => hno u huU hf
      refine ihR fun r' hr' => ?_
      rcases Finset.mem_insert.1 hr' with rfl | hr''
      · exact ⟨u, huU, huv⟩
      · exact hpath r' hr''

/-- Singleton specialization of `blueWins_of_bFreePath`: a `B`-free path from `u` to `v` transfers
a blue winning strategy from `{v}` to `{u}` without extra blue pebbles. -/
theorem blueWins_singleton_of_bFreePath [DecidableEq V] {G : Digraph V} {b : ℕ} {B : Finset V}
    {u v : V} (hp : BFreePath G B u v) (h : BlueWins G b B {v}) : BlueWins G b B {u} :=
  blueWins_of_bFreePath h fun _ hr =>
    ⟨u, Finset.mem_singleton_self u, (Finset.mem_singleton.1 hr) ▸ hp⟩

end BlockingAndPathContraction

section MinimalBlockingLowerBound

/-- `SliceUnblocked s l lo B v` holds when there is a `B`-free path in `R(s, l)` from some vertex
at layer `lo` to `v`. -/
inductive SliceUnblocked (s l lo : ℕ) (B : Finset (RoadVertex s l)) : RoadVertex s l → Prop where
  | base {v : RoadVertex s l} (hvcol : v.col = lo) (hvB : v ∉ B) : SliceUnblocked s l lo B v
  | step {u v : RoadVertex s l} (hu : SliceUnblocked s l lo B u)
      (huv : (roadDigraph s l).Adj u v) (hvB : v ∉ B) : SliceUnblocked s l lo B v

/-- An unblocked vertex in a slice is not in `B`. -/
theorem SliceUnblocked.notMem {s l lo : ℕ} {B : Finset (RoadVertex s l)}
    {v : RoadVertex s l} (h : SliceUnblocked s l lo B v) : v ∉ B := by
  cases h <;> assumption

/-- Every vertex unblocked from layer `lo` has column at least `lo`. -/
theorem SliceUnblocked.le_col {s l lo : ℕ} {B : Finset (RoadVertex s l)}
    {v : RoadVertex s l} (h : SliceUnblocked s l lo B v) : lo ≤ v.col := by
  induction h with
  | base hcol _ => omega
  | step _ huv _ ih => have := huv.1; omega

/-- Shrinking `B` preserves `SliceUnblocked`. -/
theorem SliceUnblocked.anti {s l lo : ℕ} {B₁ B₂ : Finset (RoadVertex s l)}
    (hsub : B₁ ⊆ B₂) {v : RoadVertex s l} (h : SliceUnblocked s l lo B₂ v) :
    SliceUnblocked s l lo B₁ v := by
  induction h with
  | base hcol hv => exact .base hcol (fun hm => hv (hsub hm))
  | step _ huv hv ih => exact .step ih huv (fun hm => hv (hsub hm))

/-- `SliceUnblocked s l lo B v` yields an explicit `B`-free path from layer `lo` to `v`. -/
theorem SliceUnblocked.exists_bFreePath {s l lo : ℕ} {B : Finset (RoadVertex s l)}
    {v : RoadVertex s l} (h : SliceUnblocked s l lo B v) :
    ∃ u : RoadVertex s l, u.col = lo ∧ BFreePath (roadDigraph s l) B u v := by
  induction h with
  | base hcol hv => exact ⟨_, hcol, .refl hv⟩
  | step _ huv hv ih =>
    obtain ⟨w, hwcol, hpath⟩ := ih
    exact ⟨w, hwcol, hpath.trans (.step hpath.end_notMem huv (.refl hv))⟩

/-- `SliceUnblocked s l 0` coincides with `Unblocked (roadDigraph s l)`. -/
theorem sliceUnblocked_zero_iff_unblocked {s l : ℕ} {B : Finset (RoadVertex s l)}
    {v : RoadVertex s l} :
    SliceUnblocked s l 0 B v ↔ Unblocked (roadDigraph s l) B v := by
  constructor
  · intro h
    induction h with
    | base hcol hv => exact .source (fun u huv => by have := huv.1; omega) hv
    | step _ huv hv ih => exact .step ih huv hv
  · intro h
    induction h with
    | @source v hsrc hv =>
      refine .base ?_ hv
      by_contra hne
      let u : RoadVertex s l := ⟨v.row, v.col - 1, by have := v.col_lt; omega⟩
      exact hsrc u ⟨by dsimp [u]; omega, Or.inl rfl⟩
    | step _ huv hv ih => exact .step ih huv hv

/-- The ancestor cone of `t` at columns `≥ lo` in `R(s, l)`. -/
@[expose] noncomputable def roadSlice (s l lo : ℕ) (t : RoadVertex s l) :
    Finset (RoadVertex s l) := by
  classical
  exact Finset.univ.filter fun v =>
    lo ≤ v.col ∧ Relation.ReflTransGen (roadDigraph s l).Adj v t

/-- The row indices in `roadSlice s l lo t` at column `j`. -/
private noncomputable def sliceRows (s l lo : ℕ) (t : RoadVertex s l) (j : ℕ) : Finset (Fin s) :=
  ((roadSlice s l lo t).filter fun v => v.col = j).image RoadVertex.row

/-- Helper: cyclic distance `(a + s - b) % s` when `a, b < s`. -/
private theorem cycDist_eq {s a b : ℕ} (ha : a < s) (hb : b < s) :
    (a + s - b) % s = if b ≤ a then a - b else a + s - b := by
  split_ifs with h
  · have h1 : a + s - b = (a - b) + s := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- Exact characterization of reachability to `t` in `R(s, l)` (`2 ≤ s ≤ l`). -/
theorem reflTransGen_roadDigraph_iff {s l : ℕ} (hs : 2 ≤ s) (hl : s ≤ l)
    {v t : RoadVertex s l} :
    Relation.ReflTransGen (roadDigraph s l).Adj v t ↔
      v.col ≤ t.col ∧
        (s - 1 ≤ t.col - v.col ∨ (t.row.val + s - v.row.val) % s ≤ t.col - v.col) := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨le_rfl, Or.inr ?_⟩
      rw [cycDist_eq v.row.isLt v.row.isLt]
      simp
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hvb, hbig | hcyc⟩
      · have := hbc.1; exact ⟨by omega, Or.inl (by omega)⟩
      · have hcol := hbc.1
        refine ⟨by omega, ?_⟩
        by_cases hbig : s - 1 ≤ c.col - v.col
        · exact Or.inl hbig
        · right
          have h1 := cycDist_eq b.row.isLt v.row.isLt
          have h2 := cycDist_eq c.row.isLt v.row.isLt
          rcases hbc.2 with hrow | hdiag | ⟨hb, hc, _⟩
          · rw [hrow]; omega
          · have := b.row.isLt; have := v.row.isLt; have := c.row.isLt
            split_ifs at h1 h2 <;> omega
          · have := b.row.isLt; have := v.row.isLt
            split_ifs at h1 h2 <;> omega
  · rintro ⟨hcol, hcond⟩
    induction hd : t.col - v.col generalizing v with
    | zero =>
      have hceq : v.col = t.col := by omega
      have hreq : v.row = t.row := by
        rcases hcond with hbig | hcyc
        · omega
        · have h1 := cycDist_eq t.row.isLt v.row.isLt
          split_ifs at h1 <;> exact Fin.ext (by omega)
      have : v = t := RoadVertex.ext hreq hceq
      subst this; exact .refl
    | succ d ih =>
      have hv_lt := v.row.isLt
      have ht_lt := t.row.isLt
      have hcv := cycDist_eq ht_lt hv_lt
      by_cases hzero : (t.row.val + s - v.row.val) % s = 0
      · have hreq : v.row = t.row := by
          split_ifs at hcv <;> exact Fin.ext (by omega)
        let w : RoadVertex s l := ⟨v.row, v.col + 1, by have := t.col_lt; rw [hreq]; omega⟩
        refine .head (b := w) ⟨rfl, Or.inl rfl⟩
          (ih (v := w) (by dsimp [w]; omega) ?_ (by dsimp [w]; omega))
        right; simp [w, hzero]
      · by_cases hlast : v.row.val + 1 = s
        · have htlt : t.row.val < s - 1 := by
            split_ifs at hcv <;> omega
          have hvc : v.col < l - s := by
            have htc := t.col_lt
            have : (t.row.val + s - v.row.val) % s = t.row.val + 1 := by
              split_ifs at hcv <;> omega
            rcases hcond with hbig | hcyc <;> omega
          let w : RoadVertex s l := ⟨⟨0, by omega⟩, v.col + 1, by dsimp; omega⟩
          refine .head (b := w) ⟨rfl, Or.inr (Or.inr ⟨hlast, rfl, hvc⟩)⟩
            (ih (v := w) (by dsimp [w]; omega) ?_ (by dsimp [w]; omega))
          have hcw : (t.row.val + s - w.row.val) % s = t.row.val := by
            have := cycDist_eq ht_lt w.row.isLt
            dsimp [w] at this ⊢
            exact this
          rcases hcond with hbig | hcyc
          · by_cases hbig' : s - 1 ≤ t.col - w.col
            · exact Or.inl hbig'
            · right; rw [hcw]; dsimp [w] at hbig' ⊢; omega
          · right; rw [hcw]; dsimp [w] at hcv ⊢; split_ifs at hcv <;> omega
        · let w : RoadVertex s l :=
            ⟨⟨v.row.val + 1, by omega⟩, v.col + 1, by dsimp; have := v.col_lt; omega⟩
          refine .head (b := w) ⟨rfl, Or.inr (Or.inl rfl)⟩
            (ih (v := w) (by dsimp [w]; omega) ?_ (by dsimp [w]; omega))
          have hcw := cycDist_eq ht_lt w.row.isLt
          have hwr : w.row.val = v.row.val + 1 := rfl
          rw [hwr] at hcw
          rcases hcond with hbig | hcyc
          · by_cases hbig' : s - 1 ≤ t.col - w.col
            · exact Or.inl hbig'
            · right; dsimp [w] at hbig' ⊢; split_ifs at hcv hcw <;> omega
          · right; dsimp [w] at hcw ⊢; split_ifs at hcv hcw <;> omega

/-- The width of layer `j` in `roadSlice s l lo t` is `min s (t.col - j + 1)`. -/
private theorem card_sliceRows {s l lo : ℕ} (hs : 2 ≤ s) (hl : s ≤ l)
    {t : RoadVertex s l} {j : ℕ} (hlo : lo ≤ j) (hhi : j ≤ t.col) :
    (sliceRows s l lo t j).card = min s (t.col - j + 1) := by
  classical
  let d := min s (t.col - j + 1)
  let g : Fin d → Fin s := fun k => ⟨(t.row.val + s - k.val) % s, Nat.mod_lt _ (by omega)⟩
  have hginj : Function.Injective g := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [g] at hval
    have ha : a.val < s := lt_of_lt_of_le a.isLt (Nat.min_le_left _ _)
    have hb : b.val < s := lt_of_lt_of_le b.isLt (Nat.min_le_left _ _)
    rw [cycDist_eq t.row.isLt ha, cycDist_eq t.row.isLt hb] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  have heq : sliceRows s l lo t j = Finset.univ.image g := by
    ext r
    simp only [sliceRows, roadSlice, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨v, ⟨⟨_, hreach⟩, hvcol⟩, rfl⟩
      rw [reflTransGen_roadDigraph_iff hs hl, hvcol] at hreach
      let k := (t.row.val + s - v.row.val) % s
      have hk : k < d := by
        have hks : k < s := Nat.mod_lt _ (by omega)
        rcases hreach.2 with hbig | hcyc <;> exact lt_min hks (by omega)
      refine ⟨⟨k, hk⟩, Fin.ext ?_⟩
      dsimp [g]
      have h1 := cycDist_eq t.row.isLt v.row.isLt
      have h2 := cycDist_eq t.row.isLt (Nat.mod_lt (t.row.val + s - v.row.val) (by omega))
      change (t.row.val + s - k) % s = v.row.val
      dsimp only [k] at h2 ⊢
      split_ifs at h1 h2 <;> omega
    · rintro ⟨k, rfl⟩
      have hk : k.val < s := lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)
      have hkd : k.val ≤ t.col - j := by
        have := lt_of_lt_of_le k.isLt (Nat.min_le_right _ _); omega
      have hgk : (g k).val =
          if k.val ≤ t.row.val then t.row.val - k.val else t.row.val + s - k.val :=
        cycDist_eq t.row.isLt hk
      have hjlt : j < l - s + (g k).val + 1 := by
        have := t.col_lt; have := t.row.isLt
        split_ifs at hgk <;> omega
      refine ⟨⟨g k, j, hjlt⟩, ⟨⟨hlo, ?_⟩, rfl⟩, rfl⟩
      rw [reflTransGen_roadDigraph_iff hs hl]
      refine ⟨hhi, Or.inr ?_⟩
      dsimp only
      have hback := cycDist_eq t.row.isLt (g k).isLt
      split_ifs at hgk hback <;> omega
  rw [heq, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

/-- Out-neighborhood rows of `U ⊆ sliceRows j` inside `sliceRows (j + 1)`. -/
private noncomputable def sliceOutRows (s l lo : ℕ) (t : RoadVertex s l) (j : ℕ)
    (U : Finset (Fin s)) : Finset (Fin s) := by
  classical
  exact (sliceRows s l lo t (j + 1)).filter fun r' =>
    ∃ u ∈ roadSlice s l lo t, u.col = j ∧ u.row ∈ U ∧
      ∃ w ∈ roadSlice s l lo t, w.col = j + 1 ∧ w.row = r' ∧ (roadDigraph s l).Adj u w

/-- **Vertex expansion across one layer of a road-graph slice**: for any nonempty proper subset `U`
of `sliceRows j` (`lo ≤ j < t.col`),
`|sliceRows (j + 1)| - |sliceOutRows U| + 1 ≤ |sliceRows j| - |U|`. -/
private theorem sliceRows_expansion {s l lo : ℕ} (hs : 2 ≤ s) (hl : s ≤ l)
    {t : RoadVertex s l} {j : ℕ} (hlo : lo ≤ j) (hhi : j < t.col)
    (U : Finset (Fin s)) (hUsub : U ⊆ sliceRows s l lo t j)
    (hUne : U.Nonempty) (hUprop : U.card < (sliceRows s l lo t j).card) :
    (sliceRows s l lo t (j + 1)).card - (sliceOutRows s l lo t j U).card + 1 ≤
      (sliceRows s l lo t j).card - U.card := by
  classical
  have hcard_j := card_sliceRows hs hl hlo (le_of_lt hhi) (t := t)
  have hcard_j1 := card_sliceRows hs hl (by omega : lo ≤ j + 1) hhi (t := t)
  have mk_v : ∀ r ∈ sliceRows s l lo t j, ∃ u ∈ roadSlice s l lo t, u.col = j ∧ u.row = r := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨u, hu, rfl⟩
    rw [Finset.mem_filter] at hu; exact ⟨u, hu.1, hu.2, rfl⟩
  have mk_w : ∀ r' ∈ sliceRows s l lo t (j + 1),
      ∃ w ∈ roadSlice s l lo t, w.col = j + 1 ∧ w.row = r' := by
    intro r' hr'
    rcases Finset.mem_image.1 hr' with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw; exact ⟨w, hw.1, hw.2, rfl⟩
  have hhoriz : ∀ r ∈ U, r ∈ sliceRows s l lo t (j + 1) → r ∈ sliceOutRows s l lo t j U := by
    intro r hrU hr1
    obtain ⟨u, huS, huc, hur⟩ := mk_v r (hUsub hrU)
    obtain ⟨w, hwS, hwc, hwr⟩ := mk_w r hr1
    exact Finset.mem_filter.2 ⟨hr1, u, huS, huc, hur.symm ▸ hrU, w, hwS, hwc, hwr,
      ⟨by omega, Or.inl (hwr.trans hur.symm)⟩⟩
  have hdiag : ∀ r ∈ U, ∀ r' : Fin s, r'.val = (r.val + 1) % s →
      r' ∈ sliceRows s l lo t (j + 1) → r' ∈ sliceOutRows s l lo t j U := by
    intro r hrU r' hr'val hr1
    obtain ⟨u, huS, huc, hur⟩ := mk_v r (hUsub hrU)
    obtain ⟨w, hwS, hwc, hwr⟩ := mk_w r' hr1
    refine Finset.mem_filter.2 ⟨hr1, u, huS, huc, hur.symm ▸ hrU, w, hwS, hwc, hwr, ⟨by omega, ?_⟩⟩
    by_cases hlast : r.val + 1 = s
    · right; right
      have hr'0 : r'.val = 0 := by rw [hr'val, hlast, Nat.mod_self]
      have hw0 : w.row.val = 0 := by rw [hwr, hr'0]
      have hjwrap : u.col < l - s := by have := w.col_lt; omega
      exact ⟨by rw [hur]; exact hlast, hw0, hjwrap⟩
    · right; left
      have hrlt := r.isLt
      have : (r.val + 1) % s = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hwr, hr'val, this, hur]
  by_cases hcyl : s ≤ t.col - j
  · have hSj : sliceRows s l lo t j = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard_j, Fintype.card_fin]; omega)
    have hSj1 : sliceRows s l lo t (j + 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hcard_j1, Fintype.card_fin]; omega)
    have hUsub_out : U ⊆ sliceOutRows s l lo t j U :=
      fun r hr => hhoriz r hr (hSj1 ▸ Finset.mem_univ r)
    have hex : ∃ r ∈ U, (⟨(r.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∉ U := by
      by_contra hall
      push Not at hall
      obtain ⟨r0, hr0⟩ := hUne
      have hwalk : ∀ n : ℕ, (⟨(r0.val + n) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ∈ U := by
        intro n
        induction n with
        | zero =>
          have heq : (⟨(r0.val + 0) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = r0 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt r0.isLt])
          rw [heq]; exact hr0
        | succ n ih =>
          have hstep := hall _ ih
          have heq : (⟨((r0.val + n) % s + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
              ⟨(r0.val + (n + 1)) % s, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          exact heq ▸ hstep
      have huniv : U = Finset.univ := by
        ext r
        simp only [Finset.mem_univ, iff_true]
        let n := (r.val + s - r0.val) % s
        have heq : (⟨(r0.val + n) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = r := by
          apply Fin.ext
          change (r0.val + (r.val + s - r0.val) % s) % s = r.val
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : r0.val + (r.val + s - r0.val) = r.val + s := by have := r0.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        exact heq ▸ hwalk n
      rw [huniv, hSj] at hUprop
      exact lt_irrefl _ hUprop
    obtain ⟨r, hrU, hr'notU⟩ := hex
    let r' : Fin s := ⟨(r.val + 1) % s, Nat.mod_lt _ (by omega)⟩
    have hr'out : r' ∈ sliceOutRows s l lo t j U := hdiag r hrU r' rfl (hSj1 ▸ Finset.mem_univ r')
    have hcard_out : U.card + 1 ≤ (sliceOutRows s l lo t j U).card := by
      have hle := Finset.card_le_card (Finset.insert_subset hr'out hUsub_out)
      rwa [Finset.card_insert_of_notMem hr'notU] at hle
    have hle_top : (sliceOutRows s l lo t j U).card ≤ (sliceRows s l lo t (j + 1)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · let d := t.col - j
    let rAt : ℕ → Fin s := fun k => ⟨(t.row.val + s - (d - k)) % s, Nat.mod_lt _ (by omega)⟩
    have hrAt_val : ∀ k ≤ d,
        (rAt k).val = if d - k ≤ t.row.val then t.row.val - (d - k) else t.row.val + s - (d - k) :=
      fun k hk => cycDist_eq t.row.isLt (by omega)
    have hrAt_mem_j1 : ∀ k, 1 ≤ k → k ≤ d → rAt k ∈ sliceRows s l lo t (j + 1) := by
      intro k hk1 hkd
      have hrv := hrAt_val k hkd
      have hj1lt : j + 1 < l - s + (rAt k).val + 1 := by
        have := t.col_lt; have := t.row.isLt; dsimp only [d] at *; split_ifs at hrv <;> omega
      refine Finset.mem_image.2 ⟨⟨rAt k, j + 1, hj1lt⟩, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩, rfl⟩, rfl⟩
      rw [reflTransGen_roadDigraph_iff hs hl]
      refine ⟨hhi, Or.inr ?_⟩
      dsimp only
      have hback := cycDist_eq t.row.isLt (rAt k).isLt
      dsimp only [d] at hrv hback ⊢
      split_ifs at hrv hback <;> omega
    have hrAt_step : ∀ k < d, (rAt (k + 1)).val = ((rAt k).val + 1) % s := by
      intro k hk
      dsimp only [rAt]
      have h1 : t.row.val + s - (d - (k + 1)) = (t.row.val + s - (d - k)) + 1 := by omega
      rw [h1, Nat.add_mod]
      have h1m : 1 % s = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]
    have hmem_j1_of_ne :
        ∀ r ∈ sliceRows s l lo t j, r ≠ rAt 0 → r ∈ sliceRows s l lo t (j + 1) := by
      intro r hr hne
      obtain ⟨u, huS, huc, hur⟩ := mk_v r hr
      have hreach := (Finset.mem_filter.1 huS).2.2
      rw [reflTransGen_roadDigraph_iff hs hl, huc, hur] at hreach
      have hcyc : (t.row.val + s - r.val) % s ≤ d := by
        have hlt_s : (t.row.val + s - r.val) % s < s := Nat.mod_lt _ (by omega)
        dsimp only [d]; rcases hreach.2 with hbig | hcyc <;> omega
      have hc_eq := cycDist_eq t.row.isLt r.isLt
      have hr0_eq := hrAt_val 0 (Nat.zero_le d)
      have hlt_d : (t.row.val + s - r.val) % s < d := by
        by_contra hge
        apply hne; apply Fin.ext
        dsimp only [d] at hc_eq hr0_eq hcyc hge
        split_ifs at hc_eq hr0_eq <;> omega
      let c := (t.row.val + s - r.val) % s
      have hreq : r = rAt (d - c) := by
        apply Fin.ext
        have hrc := hrAt_val (d - c) (by omega)
        have hsub : d - (d - c) = c := by omega
        rw [hsub] at hrc
        dsimp only [c] at hrc ⊢
        split_ifs at hc_eq hrc <;> omega
      rw [hreq]
      exact hrAt_mem_j1 (d - c) (by omega) (by omega)
    have hcard_out : U.card ≤ (sliceOutRows s l lo t j U).card := by
      by_cases hr0 : rAt 0 ∈ U
      · have hexk : ∃ k, k < d ∧ rAt k ∈ U ∧ rAt (k + 1) ∉ U := by
          by_contra hall
          push Not at hall
          have hallU : ∀ k ≤ d, rAt k ∈ U := by
            intro k hk
            induction k with
            | zero => exact hr0
            | succ k ih => exact hall k (by omega) (ih (by omega))
          have hsub_all : Finset.univ.image (fun k : Fin (d + 1) => rAt k.val) ⊆ U := by
            intro r hr
            rcases Finset.mem_image.1 hr with ⟨k, _, rfl⟩
            exact hallU k.val (by omega)
          have hinj : Function.Injective (fun k : Fin (d + 1) => rAt k.val) := by
            intro a b hab
            have hval : (rAt a.val).val = (rAt b.val).val := congrArg Fin.val hab
            have ha := hrAt_val a.val (by omega)
            have hb := hrAt_val b.val (by omega)
            dsimp only [d] at ha hb
            split_ifs at ha hb <;> exact Fin.ext (by omega)
          have hcard_ge := Finset.card_le_card hsub_all
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_ge
          omega
        obtain ⟨k, hkd, hkU, hk1notU⟩ := hexk
        have hsub_erase : U.erase (rAt 0) ⊆ sliceOutRows s l lo t j U := by
          intro r hr
          rw [Finset.mem_erase] at hr
          exact hhoriz r hr.2 (hmem_j1_of_ne r (hUsub hr.2) hr.1)
        have hk1out : rAt (k + 1) ∈ sliceOutRows s l lo t j U :=
          hdiag (rAt k) hkU (rAt (k + 1)) (hrAt_step k hkd)
            (hrAt_mem_j1 (k + 1) (by omega) (by omega))
        have hnotmem : rAt (k + 1) ∉ U.erase (rAt 0) :=
          fun h => hk1notU (Finset.mem_of_mem_erase h)
        have hle := Finset.card_le_card (Finset.insert_subset hk1out hsub_erase)
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hr0] at hle
        have hpos : 0 < U.card := Finset.card_pos.2 ⟨_, hr0⟩
        omega
      · exact Finset.card_le_card fun r hr =>
          hhoriz r hr (hmem_j1_of_ne r (hUsub hr) fun heq => hr0 (heq ▸ hr))
    have hle_top : (sliceOutRows s l lo t j U).card ≤ (sliceRows s l lo t (j + 1)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega

/-- **Minimal blocking set lower bound on any road-graph slice (`lem:chanLNV` generalized)**:
if `M ⊆ roadSlice s l lo t` is a minimal blocking set for `t` from layer `lo` whose vertices span
layers `a .. c` (`lo ≤ a ≤ c ≤ t.col`), then `|M| ≥ (c - a + 1) + min s (t.col - c + 1) - 1`. -/
theorem card_ge_of_slice_minimal_blocking {s l lo : ℕ} (hs : 2 ≤ s) (hl : s ≤ l)
    {t : RoadVertex s l} {M : Finset (RoadVertex s l)}
    (hblock : ¬ SliceUnblocked s l lo M t)
    (hmin : ∀ M' : Finset (RoadVertex s l), M' ⊂ M → SliceUnblocked s l lo M' t)
    {a c : ℕ} (hlo : lo ≤ a) (hac : a ≤ c) (hchi : c ≤ t.col)
    (hMlo : ∀ w ∈ M, a ≤ w.col) (hMhi : ∀ w ∈ M, w.col ≤ c)
    (hexA : ∃ w ∈ M, w.col = a) (hexC : ∃ w ∈ M, w.col = c) :
    (c - a + 1) + min s (t.col - c + 1) - 1 ≤ M.card := by
  classical
  let U : ℕ → Finset (Fin s) := fun j =>
    ((roadSlice s l lo t).filter fun v => v.col = j ∧ SliceUnblocked s l lo M v).image
      RoadVertex.row
  let Mlay : ℕ → Finset (RoadVertex s l) := fun j => M.filter fun w => w.col = j
  let defic : ℕ → ℕ := fun j => (sliceRows s l lo t j).card - (U j).card
  have hUsub : ∀ j, U j ⊆ sliceRows s l lo t j := by
    intro j r hr
    rcases Finset.mem_image.1 hr with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv.1, hv.2.1⟩, rfl⟩
  -- Step 1: below layer `a`, every vertex in `roadSlice` is unblocked.
  have hUnb_below : ∀ v ∈ roadSlice s l lo t, v.col < a → SliceUnblocked s l lo M v := by
    intro v hv hlt
    induction hd : v.col - lo generalizing v with
    | zero =>
      have hvlo := (Finset.mem_filter.1 hv).2.1
      exact .base (by omega) fun hm => by have := hMlo v hm; omega
    | succ d ih =>
      have hvlo := (Finset.mem_filter.1 hv).2.1
      let u : RoadVertex s l := ⟨v.row, v.col - 1, by have := v.col_lt; omega⟩
      have huv : (roadDigraph s l).Adj u v := ⟨by dsimp [u]; omega, Or.inl rfl⟩
      have huS : u ∈ roadSlice s l lo t :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [u]; omega,
          .head huv (Finset.mem_filter.1 hv).2.2⟩
      exact .step (ih u huS (by dsimp [u]; omega) (by dsimp [u]; omega)) huv
        fun hm => by have := hMlo v hm; omega
  have hdef_a : defic a ≤ (Mlay a).card := by
    have hsub : sliceRows s l lo t a \ U a ⊆ (Mlay a).image RoadVertex.row := by
      intro r hr
      rw [Finset.mem_sdiff] at hr
      rcases Finset.mem_image.1 hr.1 with ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      have hvM : v ∈ M := by
        by_contra hnotM
        apply hr.2
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv.1, hv.2, ?_⟩, rfl⟩
        by_cases halo : a = lo
        · exact .base (hv.2.trans halo) hnotM
        · let u : RoadVertex s l := ⟨v.row, v.col - 1, by have := v.col_lt; omega⟩
          have huv : (roadDigraph s l).Adj u v := ⟨by dsimp [u]; omega, Or.inl rfl⟩
          have huS : u ∈ roadSlice s l lo t :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [u]; omega,
              .head huv (Finset.mem_filter.1 hv.1).2.2⟩
          exact .step (hUnb_below u huS (by dsimp [u]; omega)) huv hnotM
      exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvM, hv.2⟩, rfl⟩
    dsimp only [defic]
    rw [← Finset.card_sdiff_of_subset (hUsub a)]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Step 2: at layer `c`, `U c = ∅`, so `defic c = min s (t.col - c + 1)`.
  have hUc_empty : U c = ∅ := by
    by_contra hne
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rcases Finset.mem_image.1 hr with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv
    have hlift : ∀ {w : RoadVertex s l},
        Relation.ReflTransGen (roadDigraph s l).Adj v w → SliceUnblocked s l lo M w := by
      intro w hw
      induction hw with
      | refl => exact hv.2.2
      | @tail x y hvx hxy ih =>
        have hxge : c ≤ x.col := by
          have := (reflTransGen_roadDigraph_iff hs hl).1 hvx |>.1
          omega
        exact .step ih hxy fun hm => by have := hMhi y hm; have := hxy.1; omega
    exact hblock (hlift (Finset.mem_filter.1 hv.1).2.2)
  have hdef_c : defic c = min s (t.col - c + 1) := by
    simp only [defic, hUc_empty, Finset.card_empty, Nat.sub_zero]
    exact card_sliceRows hs hl (by omega) hchi
  -- Step 3: for every `a ≤ j < c`, `defic (j + 1) + 1 ≤ defic j + (Mlay (j + 1)).card`.
  have hstep : ∀ j, a ≤ j → j < c → defic (j + 1) + 1 ≤ defic j + (Mlay (j + 1)).card := by
    intro j hjlo hjhi
    have hUne : (U j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      let M' := M.filter fun w => w.col ≤ j
      have hssub : M' ⊂ M := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        obtain ⟨wc, hwcM, hwc⟩ := hexC
        rw [← heq] at hwcM
        have := (Finset.mem_filter.1 hwcM).2; omega
      have hcross : ∀ {w : RoadVertex s l}, SliceUnblocked s l lo M' w →
          w ∈ roadSlice s l lo t → j ≤ w.col →
          ∃ u ∈ roadSlice s l lo t, u.col = j ∧ SliceUnblocked s l lo M u := by
        intro w hw hwS hwj
        induction hw with
        | @base w hwcol hwM' =>
          exact ⟨w, hwS, by omega, .base hwcol fun hm => hwM' (Finset.mem_filter.2 ⟨hm, by omega⟩)⟩
        | @step u w hu huv hwM' ih =>
          have huS : u ∈ roadSlice s l lo t :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.le_col,
              .head huv (Finset.mem_filter.1 hwS).2.2⟩
          by_cases hweq : w.col = j
          · have hconv : ∀ {x : RoadVertex s l}, SliceUnblocked s l lo M' x → x.col ≤ j →
                SliceUnblocked s l lo M x := by
              intro x hx hxj
              induction hx with
              | base hxc hxM' => exact .base hxc fun hm => hxM' (Finset.mem_filter.2 ⟨hm, hxj⟩)
              | step _ hxy hyM' ihx =>
                have := hxy.1
                exact .step (ihx (by omega)) hxy fun hm => hyM' (Finset.mem_filter.2 ⟨hm, hxj⟩)
            exact ⟨w, hwS, hweq, hconv (.step hu huv hwM') (by omega)⟩
          · have := huv.1; exact ih huS (by omega)
      have htS : t ∈ roadSlice s l lo t := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, .refl⟩
      obtain ⟨u, huS, huc, huUnb⟩ := hcross (hmin M' hssub) htS (by omega)
      have : u.row ∈ U j := Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨huS, huc, huUnb⟩, rfl⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    have hUprop : (U j).card < (sliceRows s l lo t j).card := by
      by_contra hge
      have hUeq : U j = sliceRows s l lo t j :=
        Finset.eq_of_subset_of_card_le (hUsub j) (by omega)
      let M' := M.filter fun w => j < w.col
      have hssub : M' ⊂ M := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        obtain ⟨wa, hwaM, hwa⟩ := hexA
        rw [← heq] at hwaM
        have := (Finset.mem_filter.1 hwaM).2; omega
      have hlift : ∀ {w : RoadVertex s l}, SliceUnblocked s l lo M' w →
          w ∈ roadSlice s l lo t → j ≤ w.col → SliceUnblocked s l lo M w := by
        intro w hw hwS hwj
        induction hw with
        | @base w hwcol _ =>
          have hr : w.row ∈ U j := by
            rw [hUeq]; exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hwS, by omega⟩, rfl⟩
          rcases Finset.mem_image.1 hr with ⟨u, hu, hrow⟩
          rw [Finset.mem_filter] at hu
          exact (RoadVertex.ext hrow (by omega) : u = w) ▸ hu.2.2
        | @step u w hu huv hwM' ih =>
          by_cases hweq : w.col = j
          · have hr : w.row ∈ U j := by
              rw [hUeq]; exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hwS, hweq⟩, rfl⟩
            rcases Finset.mem_image.1 hr with ⟨x, hx, hrow⟩
            rw [Finset.mem_filter] at hx
            exact (RoadVertex.ext hrow (hx.2.1.trans hweq.symm) : x = w) ▸ hx.2.2
          · have := huv.1
            have huS : u ∈ roadSlice s l lo t :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.le_col,
                .head huv (Finset.mem_filter.1 hwS).2.2⟩
            exact .step (ih huS (by omega)) huv fun hm =>
              hwM' (Finset.mem_filter.2 ⟨hm, by omega⟩)
      have htS : t ∈ roadSlice s l lo t := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, .refl⟩
      exact hblock (hlift (hmin M' hssub) htS (by omega))
    have hexp := sliceRows_expansion hs hl (by omega) (by omega) (U j) (hUsub j) hUne hUprop
    have hout_sub :
        sliceOutRows s l lo t j (U j) ⊆ U (j + 1) ∪ (Mlay (j + 1)).image RoadVertex.row := by
      intro r' hr'
      rcases (Finset.mem_filter.1 hr').2 with ⟨u, huS, huc, hurU, w, hwS, hwc, hwr, huw⟩
      rcases Finset.mem_image.1 hurU with ⟨u', hu', hrow'⟩
      rw [Finset.mem_filter] at hu'
      have huUnb : SliceUnblocked s l lo M u :=
        (RoadVertex.ext hrow' (hu'.2.1.trans huc.symm) : u' = u) ▸ hu'.2.2
      by_cases hwM : w ∈ M
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hwM, hwc⟩, hwr⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hwS, hwc, .step huUnb huw hwM⟩, hwr⟩)
    have hcard_out :
        (sliceOutRows s l lo t j (U j)).card ≤ (U (j + 1)).card + (Mlay (j + 1)).card :=
      (Finset.card_le_card hout_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have hle1 : (U (j + 1)).card ≤ (sliceRows s l lo t (j + 1)).card :=
      Finset.card_le_card (hUsub (j + 1))
    have hle2 : (sliceOutRows s l lo t j (U j)).card ≤ (sliceRows s l lo t (j + 1)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    dsimp only [defic]
    omega
  -- Step 4: telescope `defic` from `a` to `c`.
  have htelesc : ∀ k, a + k ≤ c →
      defic (a + k) + k ≤ (M.filter fun w => w.col ≤ a + k).card := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      exact hdef_a.trans (Finset.card_le_card fun w hw =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, le_of_eq (Finset.mem_filter.1 hw).2⟩)
    | succ k ih =>
      have hprev := ih (by omega)
      have hst := hstep (a + k) (by omega) (by omega)
      have hdisj : Disjoint (M.filter fun w => w.col ≤ a + k) (Mlay (a + k + 1)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have := (Finset.mem_filter.1 h1).2
        have := (Finset.mem_filter.1 h2).2
        omega
      have hunion : (M.filter fun w => w.col ≤ a + k) ∪ Mlay (a + k + 1) =
          M.filter fun w => w.col ≤ a + (k + 1) := by
        ext w
        simp only [Mlay, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hm, h1⟩ | ⟨hm, h2⟩) <;> exact ⟨hm, by omega⟩
        · rintro ⟨hm, hle⟩
          by_cases heq : w.col = a + k + 1
          · exact Or.inr ⟨hm, heq⟩
          · exact Or.inl ⟨hm, by omega⟩
      have hcard_add : (M.filter fun w => w.col ≤ a + (k + 1)).card =
          (M.filter fun w => w.col ≤ a + k).card + (Mlay (a + k + 1)).card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hadd : a + (k + 1) = a + k + 1 := by omega
      rw [hadd] at hcard_add ⊢
      omega
  have hfin := htelesc (c - a) (by omega)
  have heq_ac : a + (c - a) = c := by omega
  rw [heq_ac, hdef_c] at hfin
  have hsubM : (M.filter fun w => w.col ≤ c).card ≤ M.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- **Lemma `lem:chanLNV`** ([ChanLNV23]): any minimal blocking set `B` of the road graph
`R(s, l)` (`2 ≤ s ≤ l`) whose vertices span layers `a .. c` (so `d = c - a + 1` layers and the
topmost layer `c` has width `q = min s (l - c)`) has size at least `d + q - 1`. -/
theorem card_ge_of_isMinimalBlockingSet {s l : ℕ} (hs : 2 ≤ s) (hl : s ≤ l)
    {B : Finset (RoadVertex s l)}
    (hmin : IsMinimalBlockingSet (roadDigraph s l) (roadSink (by omega) hl) B)
    {a c : ℕ} (hac : a ≤ c) (hcl : c < l)
    (hBlo : ∀ w ∈ B, a ≤ w.col) (hBhi : ∀ w ∈ B, w.col ≤ c)
    (hexA : ∃ w ∈ B, w.col = a) (hexC : ∃ w ∈ B, w.col = c) :
    (c - a + 1) + min s (l - c) - 1 ≤ B.card := by
  have hbl : ¬ SliceUnblocked s l 0 B (roadSink (by omega) hl) := by
    rw [sliceUnblocked_zero_iff_unblocked]; exact hmin.1
  have hm : ∀ B' : Finset (RoadVertex s l), B' ⊂ B →
      SliceUnblocked s l 0 B' (roadSink (by omega) hl) := by
    intro B' hssub
    rw [sliceUnblocked_zero_iff_unblocked]
    exact not_not.1 (hmin.2 B' hssub)
  have hres := card_ge_of_slice_minimal_blocking hs hl hbl hm (Nat.zero_le a) hac
    (by simp only [roadSink]; omega) hBlo hBhi hexA hexC
  have hcol_eq : (roadSink (by omega) hl).col - c + 1 = l - c := by simp only [roadSink]; omega
  rw [hcol_eq] at hres
  exact hres

end MinimalBlockingLowerBound

end Papers.arxiv_2608_06443
