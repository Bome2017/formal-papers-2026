module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Data.Set.Card

/-!
# Path-Forest Coordinates, Predecessor Maps, and Reachable Colors

Path-forest coordinate indexing (`pathIdx`, `posIdx`), predecessor vertex/edge/color maps
(`predVert`, `predEdge`, `predColor`), and the iterative reachable-color sets `C₀ ⊆ C₁ ⊆ … ⊆ Cₜ`
of Section 2.1 of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type
conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Walk edge indexing**: `Papers.arxiv_2602_23801.walk_mem_edges_iff_exists_getVert`.
- **Start vertices and path coordinates**: `Papers.arxiv_2602_23801.PathForest.startSet`,
  `Papers.arxiv_2602_23801.PathForest.pathIdx`, `Papers.arxiv_2602_23801.PathForest.posIdx`.
- **Predecessor maps**: `Papers.arxiv_2602_23801.PathForest.predVert`,
  `Papers.arxiv_2602_23801.PathForest.predEdge`,
  `Papers.arxiv_2602_23801.PathForest.predColor`.
- **Reachable color sets**: `Papers.arxiv_2602_23801.PathForest.reachableColors`,
  `Papers.arxiv_2602_23801.PathForest.ncard_sdiff_startSet_le_reachableColors_sdiff`.

## Source correspondence

- Section 2.1: `PathForest.startSet`, `PathForest.predVert`,
  `PathForest.predEdge`, `PathForest.predColor`, `PathForest.reachableColors`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-- An edge `s(u, v)` belongs to `p.edges` if and only if it appears at some step `k < p.length`
along `p.getVert`. -/
theorem walk_mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V}
    {a b u v : V} (p : G.Walk a b) :
    s(u, v) ∈ p.edges ↔
      ∃ k < p.length, s(u, v) = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    refine ⟨fun h ↦ h.elim (fun heq ↦ ⟨0, Nat.zero_lt_succ _, by simpa using heq⟩)
      (fun ⟨k, hk, heq⟩ ↦ ⟨k + 1, Nat.succ_lt_succ hk, heq⟩), ?_⟩
    rintro ⟨_ | k, hk, heq⟩
    · exact .inl (by simpa using heq)
    · exact .inr ⟨k, Nat.lt_of_succ_lt_succ hk, heq⟩

namespace PathForest

section Predecessor
variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- The set `{v₁⁽¹⁾, …, v₁⁽ᵗ⁾}` of start vertices of the paths in `P : PathForest G t`. -/
def startSet (P : PathForest G t) : Set V := Set.range P.startPt

lemma startSet_def (P : PathForest G t) : P.startSet = Set.range P.startPt := (rfl)

@[simp, grind =] theorem mem_startSet_iff (P : PathForest G t) {x : V} :
    x ∈ P.startSet ↔ ∃ i : Fin t, P.startPt i = x := Iff.rfl

theorem startPt_mem_startSet (P : PathForest G t) (i : Fin t) :
    P.startPt i ∈ P.startSet := ⟨i, rfl⟩

/-- Distinct paths in `P : PathForest G t` have distinct start vertices. -/
theorem startPt_injective (P : PathForest G t) : Function.Injective P.startPt := fun i j hij ↦
  P.mem_support_unique (P.path i).start_mem_support
    (by rw [hij]; exact (P.path j).start_mem_support)

/-- The start-vertex set `P.startSet` is finite. -/
theorem finite_startSet (P : PathForest G t) : P.startSet.Finite := Set.finite_range P.startPt

/-- The start-vertex set `P.startSet` has cardinality `t`. -/
@[simp] theorem ncard_startSet (P : PathForest G t) : P.startSet.ncard = t := by
  rw [startSet_def, Set.ncard_range_of_injective P.startPt_injective, Nat.card_fin]

/-- The unique path index `i : Fin t` such that `x ∈ (P.path i).support`. -/
noncomputable def pathIdx (P : PathForest G t) (x : V) : Fin t := (P.cover x).choose

lemma pathIdx_def (P : PathForest G t) (x : V) : P.pathIdx x = (P.cover x).choose := (rfl)

@[simp] theorem mem_support_pathIdx (P : PathForest G t) (x : V) :
    x ∈ (P.path (P.pathIdx x)).support := (P.cover x).choose_spec

@[simp] theorem pathIdx_eq_iff (P : PathForest G t) {x : V} {i : Fin t} :
    P.pathIdx x = i ↔ x ∈ (P.path i).support :=
  ⟨fun h ↦ h ▸ P.mem_support_pathIdx x, fun h ↦ P.mem_support_unique (P.mem_support_pathIdx x) h⟩

@[simp] theorem pathIdx_startPt (P : PathForest G t) (i : Fin t) :
    P.pathIdx (P.startPt i) = i :=
  P.pathIdx_eq_iff.mpr (P.path i).start_mem_support

private lemma getVert_congr_idx (P : PathForest G t) {i₁ i₂ : Fin t} (h : i₁ = i₂) (k : ℕ) :
    (P.path i₁).getVert k = (P.path i₂).getVert k := by subst h; rfl

/-- The position index `j ≤ (P.path (P.pathIdx x)).length` of vertex `x` along its path. -/
noncomputable def posIdx (P : PathForest G t) (x : V) : ℕ :=
  (Walk.mem_support_iff_exists_getVert.mp (P.mem_support_pathIdx x)).choose

lemma posIdx_def (P : PathForest G t) (x : V) :
    P.posIdx x = (Walk.mem_support_iff_exists_getVert.mp (P.mem_support_pathIdx x)).choose := (rfl)

@[simp] theorem getVert_posIdx (P : PathForest G t) (x : V) :
    (P.path (P.pathIdx x)).getVert (P.posIdx x) = x :=
  (Walk.mem_support_iff_exists_getVert.mp (P.mem_support_pathIdx x)).choose_spec.1

theorem posIdx_le_length (P : PathForest G t) (x : V) :
    P.posIdx x ≤ (P.path (P.pathIdx x)).length :=
  (Walk.mem_support_iff_exists_getVert.mp (P.mem_support_pathIdx x)).choose_spec.2

theorem pathIdx_and_posIdx_eq_of_getVert (P : PathForest G t) {i : Fin t} {j : ℕ} {x : V}
    (hj : j ≤ (P.path i).length) (hx : (P.path i).getVert j = x) :
    P.pathIdx x = i ∧ P.posIdx x = j := by
  have hi : P.pathIdx x = i := P.pathIdx_eq_iff.mpr (hx ▸ (P.path i).getVert_mem_support j)
  refine ⟨hi, (P.isPath i).getVert_injOn (hi ▸ P.posIdx_le_length x) hj ?_⟩
  exact (P.getVert_congr_idx hi.symm (P.posIdx x)).trans ((P.getVert_posIdx x).trans hx.symm)

@[simp] theorem posIdx_startPt (P : PathForest G t) (i : Fin t) :
    P.posIdx (P.startPt i) = 0 :=
  (P.pathIdx_and_posIdx_eq_of_getVert (Nat.zero_le _) (Walk.getVert_zero _)).2

@[simp] theorem posIdx_eq_zero_iff (P : PathForest G t) {x : V} :
    P.posIdx x = 0 ↔ x ∈ P.startSet := by
  refine ⟨fun h0 ↦ ⟨P.pathIdx x, ?_⟩, fun ⟨i, hi⟩ ↦ hi ▸ P.posIdx_startPt i⟩
  have hg := P.getVert_posIdx x; rwa [h0, Walk.getVert_zero] at hg

theorem posIdx_pos_iff (P : PathForest G t) {x : V} :
    0 < P.posIdx x ↔ x ∉ P.startSet := by
  rw [← P.posIdx_eq_zero_iff]; omega

/-- The predecessor vertex `v_{j-1}⁽ⁱ⁾` of `x = v_j⁽ⁱ⁾` along its path in `P` (defaulting to
`x` when `x ∈ P.startSet`). -/
noncomputable def predVert (P : PathForest G t) (x : V) : V :=
  (P.path (P.pathIdx x)).getVert (P.posIdx x - 1)

lemma predVert_def (P : PathForest G t) (x : V) :
    P.predVert x = (P.path (P.pathIdx x)).getVert (P.posIdx x - 1) := (rfl)

/-- The predecessor edge `s(P.predVert x, x)` of `x` along its path in `P`. -/
noncomputable def predEdge (P : PathForest G t) (x : V) : Sym2 V := s(P.predVert x, x)

lemma predEdge_def (P : PathForest G t) (x : V) :
    P.predEdge x = s(P.predVert x, x) := (rfl)

theorem pathIdx_predVert (P : PathForest G t) (x : V) :
    P.pathIdx (P.predVert x) = P.pathIdx x :=
  (P.pathIdx_and_posIdx_eq_of_getVert ((Nat.sub_le _ _).trans (P.posIdx_le_length x)) rfl).1

theorem posIdx_predVert (P : PathForest G t) (x : V) :
    P.posIdx (P.predVert x) = P.posIdx x - 1 :=
  (P.pathIdx_and_posIdx_eq_of_getVert ((Nat.sub_le _ _).trans (P.posIdx_le_length x)) rfl).2

/-- Every vertex `x ∉ P.startSet` is adjacent to `P.predVert x` in `P.toSubgraph`. -/
theorem adj_toSubgraph_predVert (P : PathForest G t) {x : V} (hx : x ∉ P.startSet) :
    P.toSubgraph.Adj (P.predVert x) x := by
  have hpos : 0 < P.posIdx x := P.posIdx_pos_iff.mpr hx
  have hle := P.posIdx_le_length x
  rw [P.toSubgraph_adj]
  refine ⟨P.pathIdx x,
    (walk_mem_edges_iff_exists_getVert _).mpr ⟨P.posIdx x - 1, by omega, ?_⟩⟩
  rw [predVert_def, Nat.sub_add_cancel hpos, P.getVert_posIdx]

theorem adj_predVert (P : PathForest G t) {x : V} (hx : x ∉ P.startSet) :
    G.Adj (P.predVert x) x :=
  (P.adj_toSubgraph_predVert hx).adj_sub

theorem predEdge_mem_edgeSet (P : PathForest G t) {x : V} (hx : x ∉ P.startSet) :
    P.predEdge x ∈ P.toSubgraph.edgeSet :=
  P.adj_toSubgraph_predVert hx

theorem predEdge_mem_graph_edgeSet (P : PathForest G t) {x : V} (hx : x ∉ P.startSet) :
    P.predEdge x ∈ G.edgeSet :=
  P.adj_predVert hx

private lemma step_edge_unique (P : PathForest G t) {i₁ i₂ : Fin t} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < (P.path i₁).length) (hk₂ : k₂ < (P.path i₂).length)
    (heq : s((P.path i₁).getVert k₁, (P.path i₁).getVert (k₁ + 1)) =
      s((P.path i₂).getVert k₂, (P.path i₂).getVert (k₂ + 1))) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · obtain rfl : i₁ = i₂ := P.mem_support_unique ((P.path i₁).getVert_mem_support k₁)
      (h1 ▸ (P.path i₂).getVert_mem_support k₂)
    exact ⟨rfl, (P.isPath i₁).getVert_injOn hk₁.le hk₂.le h1⟩
  · obtain rfl : i₁ = i₂ := P.mem_support_unique ((P.path i₁).getVert_mem_support k₁)
      (h1 ▸ (P.path i₂).getVert_mem_support (k₂ + 1))
    have e1 := (P.isPath i₁).getVert_injOn hk₁.le hk₂ h1
    have e2 := (P.isPath i₁).getVert_injOn hk₁ hk₂.le h2; omega

/-- Every adjacency in `P.toSubgraph` is the predecessor edge of one of its two endpoints. -/
theorem adj_toSubgraph_iff_predEdge (P : PathForest G t) {u v : V} :
    P.toSubgraph.Adj u v ↔
      (v ∉ P.startSet ∧ P.predVert v = u) ∨ (u ∉ P.startSet ∧ P.predVert u = v) := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun ⟨hv, hvEq⟩ ↦ hvEq ▸ P.adj_toSubgraph_predVert hv)
    (fun ⟨hu, huEq⟩ ↦ huEq ▸ (P.adj_toSubgraph_predVert hu).symm)⟩
  obtain ⟨i, hi⟩ := (P.toSubgraph_adj u v).mp hadj
  obtain ⟨k, hk, heq⟩ := (walk_mem_edges_iff_exists_getVert _).mp hi
  obtain ⟨hp, hpos⟩ :=
    P.pathIdx_and_posIdx_eq_of_getVert (x := (P.path i).getVert (k + 1)) hk rfl
  have hns : (P.path i).getVert (k + 1) ∉ P.startSet := P.posIdx_pos_iff.mp (by omega)
  have hpred : P.predVert ((P.path i).getVert (k + 1)) = (P.path i).getVert k := by
    rw [predVert_def, hpos, Nat.succ_sub_one]; exact P.getVert_congr_idx hp k
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hns, hpred⟩
  · exact .inr ⟨hns, hpred⟩

/-- Injectivity of `P.predEdge` on non-start vertices `P.startSetᶜ`. -/
theorem predEdge_injOn (P : PathForest G t) : Set.InjOn P.predEdge P.startSetᶜ := by
  intro x hx y hy heq
  have hpx : 0 < P.posIdx x := P.posIdx_pos_iff.mpr hx
  have hpy : 0 < P.posIdx y := P.posIdx_pos_iff.mpr hy
  have hlex := P.posIdx_le_length x; have hley := P.posIdx_le_length y
  have heq' : s((P.path (P.pathIdx x)).getVert (P.posIdx x - 1),
      (P.path (P.pathIdx x)).getVert (P.posIdx x - 1 + 1)) =
      s((P.path (P.pathIdx y)).getVert (P.posIdx y - 1),
      (P.path (P.pathIdx y)).getVert (P.posIdx y - 1 + 1)) := by
    simpa only [predEdge_def, predVert_def, Nat.sub_add_cancel hpx, Nat.sub_add_cancel hpy,
      P.getVert_posIdx] using heq
  obtain ⟨hi, hk⟩ := P.step_edge_unique (by omega) (by omega) heq'
  have hpos : P.posIdx x = P.posIdx y := by omega
  rw [← P.getVert_posIdx x, ← P.getVert_posIdx y, hpos]
  exact P.getVert_congr_idx hi (P.posIdx y)

theorem predEdge_eq_imp (P : PathForest G t) {x y : V} (hx : x ∉ P.startSet)
    (hy : y ∉ P.startSet) (h : P.predEdge x = P.predEdge y) : x = y :=
  P.predEdge_injOn hx hy h

/-- The image of `P.startSetᶜ` under `P.predEdge` is `P.toSubgraph.edgeSet`. -/
@[simp] theorem image_predEdge_compl_startSet (P : PathForest G t) :
    P.predEdge '' P.startSetᶜ = P.toSubgraph.edgeSet := by
  ext e; refine ⟨fun ⟨x, hx, he⟩ ↦ he ▸ P.predEdge_mem_edgeSet hx, fun he ↦ ?_⟩
  induction e using Sym2.ind with | h u v =>
  rcases P.adj_toSubgraph_iff_predEdge.mp he with ⟨hv, hpred⟩ | ⟨hu, hpred⟩
  · exact ⟨v, hv, by rw [predEdge_def, hpred]⟩
  · exact ⟨u, hu, by rw [predEdge_def, hpred, Sym2.eq_swap]⟩

/-- An edge incident to `P.startPt s` lies in `P.toSubgraph` iff it equals `P.predEdge x` for
its other endpoint `x ∉ P.startSet`. -/
theorem adj_toSubgraph_startPt_iff (P : PathForest G t) (s : Fin t) (x : V) :
    P.toSubgraph.Adj (P.startPt s) x ↔
      x ∉ P.startSet ∧ P.predEdge x = s(P.startPt s, x) := by
  refine ⟨fun hadj ↦ ?_, fun ⟨hx, heq⟩ ↦ ?_⟩
  · rcases P.adj_toSubgraph_iff_predEdge.mp hadj with ⟨hx, hpred⟩ | ⟨hs, _⟩
    · exact ⟨hx, by rw [predEdge_def, hpred]⟩
    · exact (hs (P.startPt_mem_startSet s)).elim
  · have hmem : s(P.startPt s, x) ∈ P.toSubgraph.edgeSet := heq ▸ P.predEdge_mem_edgeSet hx
    exact hmem

/-- Every start vertex `P.startPt s` has at most one neighbor in `P.toSubgraph`. -/
theorem ncard_neighborSet_toSubgraph_startPt_le_one (P : PathForest G t) (s : Fin t) :
    (P.toSubgraph.neighborSet (P.startPt s)).ncard ≤ 1 := by
  have hSub : P.toSubgraph.neighborSet (P.startPt s) ⊆ {(P.path s).getVert 1} := fun x hx ↦ by
    rcases P.adj_toSubgraph_iff_predEdge.mp hx with ⟨hxS, hpred⟩ | ⟨hs, _⟩
    · have hp : P.pathIdx x = s := by
        have h1 := P.pathIdx_predVert x; rw [hpred, P.pathIdx_startPt] at h1; exact h1.symm
      have hpos : P.posIdx x = 1 := by
        have h1 := P.posIdx_predVert x; rw [hpred, P.posIdx_startPt] at h1
        have hpos' := P.posIdx_pos_iff.mpr hxS; omega
      rw [Set.mem_singleton_iff, ← P.getVert_posIdx x, hpos]; exact P.getVert_congr_idx hp 1
    · exact (hs (P.startPt_mem_startSet s)).elim
  exact (Set.ncard_le_ncard hSub (Set.finite_singleton _)).trans (by simp)

/-- For any vertex `w`, `P.toSubgraph.neighborSet w` is finite (even on infinite `V`). -/
theorem finite_neighborSet_toSubgraph (P : PathForest G t) (w : V) :
    (P.toSubgraph.neighborSet w).Finite := by
  refine (List.finite_toSet (P.path (P.pathIdx w)).support).subset fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := (P.toSubgraph_adj w z).mp hz
  obtain rfl := P.mem_support_unique (P.mem_support_pathIdx w)
    ((P.path i).fst_mem_support_of_mem_edges hi)
  exact (P.path (P.pathIdx w)).snd_mem_support_of_mem_edges hi

end Predecessor

section PredColorAndReachable
variable {V α : Type*} {G : SimpleGraph V} {t : ℕ}

/-- The color `f(x) = χ(P.predVert x, x)` of the predecessor edge of `x ∉ P.startSet` under
`χ`. -/
noncomputable def predColor (P : PathForest G t) (χ : G.EdgeLabeling α) (x : V)
    (hx : x ∉ P.startSet) : α :=
  χ ⟨P.predEdge x, P.predEdge_mem_graph_edgeSet hx⟩

lemma predColor_def (P : PathForest G t) (χ : G.EdgeLabeling α) (x : V)
    (hx : x ∉ P.startSet) :
    P.predColor χ x hx = χ ⟨P.predEdge x, P.predEdge_mem_graph_edgeSet hx⟩ := (rfl)

theorem predColor_congr (P : PathForest G t) (χ : G.EdgeLabeling α) {x y : V}
    (hx : x ∉ P.startSet) (hy : y ∉ P.startSet) (h : x = y) :
    P.predColor χ x hx = P.predColor χ y hy := by subst h; rfl

theorem predColor_mem_subgraphColorSet (P : PathForest G t) (χ : G.EdgeLabeling α) {x : V}
    (hx : x ∉ P.startSet) : P.predColor χ x hx ∈ subgraphColorSet P.toSubgraph χ :=
  mem_subgraphColorSet_iff.mpr
    ⟨⟨P.predEdge x, P.predEdge_mem_graph_edgeSet hx⟩, P.predEdge_mem_edgeSet hx, rfl⟩

theorem mem_subgraphColorSet_toSubgraph_iff (P : PathForest G t) (χ : G.EdgeLabeling α)
    {c : α} :
    c ∈ subgraphColorSet P.toSubgraph χ ↔
      ∃ (x : V) (hx : x ∉ P.startSet), P.predColor χ x hx = c := by
  rw [mem_subgraphColorSet_iff]
  refine ⟨fun ⟨e, he, hc⟩ ↦ ?_, fun ⟨x, hx, hc⟩ ↦ ⟨_, P.predEdge_mem_edgeSet hx, hc⟩⟩
  rw [← P.image_predEdge_compl_startSet] at he
  obtain ⟨x, hx, hEq⟩ := he
  exact ⟨x, hx, hc ▸ congrArg χ (Subtype.ext hEq)⟩

/-- The color set of `P.toSubgraph` equals the range of `P.predColor χ` over `P.startSetᶜ`. -/
theorem subgraphColorSet_toSubgraph_eq_range_predColor (P : PathForest G t)
    (χ : G.EdgeLabeling α) :
    subgraphColorSet P.toSubgraph χ =
      Set.range (fun x : (P.startSetᶜ : Set V) ↦ P.predColor χ x.1 x.2) := by
  ext c; simp [P.mem_subgraphColorSet_toSubgraph_iff, Subtype.exists]

/-- Under a rainbow path-forest subgraph, `P.predColor χ` is injective on `P.startSetᶜ`. -/
theorem predColor_inj_of_isRainbowSubgraph (P : PathForest G t) {χ : G.EdgeLabeling α}
    (hrain : IsRainbowSubgraph P.toSubgraph χ) {x y : V} (hx : x ∉ P.startSet)
    (hy : y ∉ P.startSet) (hc : P.predColor χ x hx = P.predColor χ y hy) : x = y :=
  P.predEdge_eq_imp hx hy (congrArg Subtype.val
    (isRainbowSubgraph_iff.mp hrain (P.predEdge_mem_edgeSet hx) (P.predEdge_mem_edgeSet hy) hc))

/-- Iterative family of reachable color sets `C₀ ⊆ C₁ ⊆ … ⊆ Cₜ` associated to `P` and `χ`,
stabilizing at step `t` for `k ≥ t`. -/
def reachableColors (P : PathForest G t) (χ : G.EdgeLabeling α) : ℕ → Set α
  | 0 => allColorSet G χ \ subgraphColorSet P.toSubgraph χ
  | k + 1 =>
    if hk : k < t then P.reachableColors χ k ∪
      {c : α | ∃ (x : V)
        (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ k) (P.startPt ⟨k, hk⟩) \
          P.startSet),
        P.predColor χ x hx.2 = c}
    else P.reachableColors χ k

lemma reachableColors_def (P : PathForest G t) (χ : G.EdgeLabeling α) (k : ℕ) :
    P.reachableColors χ k = match k with
      | 0 => allColorSet G χ \ subgraphColorSet P.toSubgraph χ
      | k + 1 => if hk : k < t then P.reachableColors χ k ∪
          {c : α | ∃ (x : V) (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ k)
            (P.startPt ⟨k, hk⟩) \ P.startSet), P.predColor χ x hx.2 = c}
        else P.reachableColors χ k := by cases k <;> rfl

@[simp] theorem reachableColors_zero (P : PathForest G t) (χ : G.EdgeLabeling α) :
    P.reachableColors χ 0 = allColorSet G χ \ subgraphColorSet P.toSubgraph χ := (rfl)

lemma reachableColors_succ (P : PathForest G t) (χ : G.EdgeLabeling α) (k : ℕ) :
    P.reachableColors χ (k + 1) = if hk : k < t then P.reachableColors χ k ∪
        {c : α | ∃ (x : V) (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ k)
          (P.startPt ⟨k, hk⟩) \ P.startSet), P.predColor χ x hx.2 = c}
      else P.reachableColors χ k := (rfl)

theorem reachableColors_succ_of_lt (P : PathForest G t) (χ : G.EdgeLabeling α) {k : ℕ}
    (hk : k < t) : P.reachableColors χ (k + 1) = P.reachableColors χ k ∪
      {c : α | ∃ (x : V)
        (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ k) (P.startPt ⟨k, hk⟩) \
          P.startSet),
        P.predColor χ x hx.2 = c} := by
  rw [P.reachableColors_succ, dite_eq_left_of_eq_true (eq_true hk)]

@[simp] theorem reachableColors_succ_fin (P : PathForest G t) (χ : G.EdgeLabeling α)
    (i : Fin t) :
    P.reachableColors χ (i.val + 1) = P.reachableColors χ i.val ∪
      {c : α | ∃ (x : V)
        (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet),
        P.predColor χ x hx.2 = c} := by
  simpa using P.reachableColors_succ_of_lt χ i.isLt

theorem reachableColors_succ_of_ge (P : PathForest G t) (χ : G.EdgeLabeling α) {k : ℕ}
    (hk : t ≤ k) : P.reachableColors χ (k + 1) = P.reachableColors χ k := by
  rw [P.reachableColors_succ, dite_eq_right_of_eq_false (eq_false (not_lt_of_ge hk))]

theorem reachableColors_eq_of_ge (P : PathForest G t) (χ : G.EdgeLabeling α) {k : ℕ}
    (hk : t ≤ k) : P.reachableColors χ k = P.reachableColors χ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, P.reachableColors_succ_of_ge χ (Nat.le_add_right t d),
      ih (Nat.le_add_right t d)]

theorem reachableColors_subset_succ (P : PathForest G t) (χ : G.EdgeLabeling α) (k : ℕ) :
    P.reachableColors χ k ⊆ P.reachableColors χ (k + 1) := by
  rw [P.reachableColors_succ]; split_ifs
  · exact Set.subset_union_left
  · exact Set.Subset.rfl

/-- Monotonicity of `P.reachableColors χ`. -/
theorem reachableColors_mono (P : PathForest G t) (χ : G.EdgeLabeling α) :
    Monotone (P.reachableColors χ) :=
  monotone_nat_of_le_succ (P.reachableColors_subset_succ χ)

theorem reachableColors_zero_subset (P : PathForest G t) (χ : G.EdgeLabeling α) (k : ℕ) :
    P.reachableColors χ 0 ⊆ P.reachableColors χ k :=
  P.reachableColors_mono χ (Nat.zero_le k)

/-- Every reachable color set `P.reachableColors χ k` lies in `allColorSet G χ`. -/
theorem reachableColors_subset_allColorSet (P : PathForest G t) (χ : G.EdgeLabeling α) (k : ℕ) :
    P.reachableColors χ k ⊆ allColorSet G χ := by
  induction k with
  | zero => exact Set.sdiff_subset
  | succ k ih =>
    rw [P.reachableColors_succ]; split_ifs with hk
    · refine Set.union_subset ih fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸
        subgraphColorSet_subset_allColorSet P.toSubgraph χ (P.predColor_mem_subgraphColorSet χ hx.2)
    · exact ih

/-- Newly reached colors `P.reachableColors χ k \ P.reachableColors χ 0` all appear on
`P.toSubgraph`. -/
theorem reachableColors_sdiff_zero_subset_colorSet (P : PathForest G t) (χ : G.EdgeLabeling α)
    (k : ℕ) :
    P.reachableColors χ k \ P.reachableColors χ 0 ⊆ subgraphColorSet P.toSubgraph χ :=
  fun _ ⟨hc, hc0⟩ ↦ by_contra fun hcF ↦ hc0 ⟨P.reachableColors_subset_allColorSet χ k hc, hcF⟩

/-- Cardinality bound relating non-start reachable neighbors of `P.startPt i` to newly reached
colors at step `i + 1` whenever `P.predColor χ` is injective on that set. -/
theorem ncard_sdiff_startSet_le_reachableColors_sdiff [Finite V] (P : PathForest G t)
    (χ : G.EdgeLabeling α) (i : Fin t)
    (hinj : ∀ ⦃x y : V⦄
      (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
      (hy : y ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet),
      P.predColor χ x hx.2 = P.predColor χ y hy.2 → x = y) :
    (coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet).ncard ≤
      (P.reachableColors χ (i.val + 1) \ P.reachableColors χ 0).ncard := by
  let S := coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet
  let f : S → α := fun u ↦ P.predColor χ u.1 u.2.2
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ Subtype.ext (hinj u₁.2 u₂.2 h)
  have hSub : Set.range f ⊆ P.reachableColors χ (i.val + 1) \ P.reachableColors χ 0 := by
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, fun hc0 ↦ hc0.2 (P.predColor_mem_subgraphColorSet χ u.2.2)⟩
    rw [P.reachableColors_succ_fin]; exact .inr ⟨u.1, u.2, rfl⟩
  have hFin : (P.reachableColors χ (i.val + 1) \ P.reachableColors χ 0).Finite :=
    (finite_subgraphColorSet P.toSubgraph χ).subset
      (P.reachableColors_sdiff_zero_subset_colorSet χ (i.val + 1))
  have hCard : (Set.range f).ncard = S.ncard := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq]
  exact hCard ▸ Set.ncard_le_ncard hSub hFin

end PredColorAndReachable

end PathForest

end Papers.arxiv_2602_23801
