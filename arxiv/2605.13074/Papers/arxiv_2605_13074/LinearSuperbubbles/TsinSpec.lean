module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCSpec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Tsin's Reverse-Preorder Absorb-Eject 3-ECC Algorithm Specification

Pure functional specification and exact correctness proof of Tsin's linear-time absorb-eject
3-edge-connected components algorithm (`tsinRun`, `tsinRoot`) on any DFS spanning tree
`T : DFSTree U` of a 2-edge-connected loopless multigraph `U : MultiGraph`.

Instead of tracking an auxiliary contracted virtual multigraph, we prove the exact algebraic
cut-degree invariant `st.curDeg w = U.cutDeg (T.cutBlock w (st.tail w))` directly via telescoping
sums over surviving paths, establishing soundness (`U.ThreeEdgeConn x (dsuParent x)`) and
completeness (every non-root fixed point `r` has `curDeg r = 2`, producing a 2-edge-cut side
`T.cutBlock r (st.tail r)` separating `r` from every vertex with strictly smaller `tin`).

## Main definitions

* `Papers.«arxiv-2605.13074».DFSTree.hiEp`, `Papers.«arxiv-2605.13074».DFSTree.loEp`: ancestor
  and descendant endpoints of an edge in `T`.
* `Papers.«arxiv-2605.13074».MultiGraph.cutDeg`, `Papers.«arxiv-2605.13074».DFSTree.cutBlock`:
  cut size and surviving subtree-difference block.
* `Papers.«arxiv-2605.13074».TsinLists`, `Papers.«arxiv-2605.13074».TsinState`,
  `Papers.«arxiv-2605.13074».tsinProcessVertex`, `Papers.«arxiv-2605.13074».tsinRun`,
  `Papers.«arxiv-2605.13074».tsinRoot`: pure specification of Tsin's absorb-eject pass.

## Main results

* `Papers.«arxiv-2605.13074».MultiGraph.cutDeg_union_disjoint`,
  `Papers.«arxiv-2605.13074».MultiGraph.cutDeg_subtree`,
  `Papers.«arxiv-2605.13074».MultiGraph.cutDeg_sdiff_subtree`: cut-degree algebra on DFS subtrees.
* `Papers.«arxiv-2605.13074».chainOK_telescope`: telescoping sum of `curDeg v - 2` over surviving
  chains.
* `Papers.«arxiv-2605.13074».threeEdgeConn_of_absorb_child`,
  `Papers.«arxiv-2605.13074».threeEdgeConn_of_absorb_inBack`: 3-edge-connectivity soundness of
  absorption steps.
-/

public section

namespace Papers.arxiv_2605_13074

/-! ### Ancestor/descendant endpoints, `outBackEdges`, and cut-degree algebra -/

namespace DFSTree

/-- Ancestor (smaller `tin`) endpoint of edge `e` in `T`. -/
@[expose] def hiEp {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) : Fin U.n :=
  if T.tin (U.ep1 e) < T.tin (U.ep2 e) then U.ep1 e else U.ep2 e

theorem hiEp_eq {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) :
    T.hiEp e = if T.tin (U.ep1 e) < T.tin (U.ep2 e) then U.ep1 e else U.ep2 e := rfl

/-- Descendant (larger `tin`) endpoint of edge `e` in `T`. -/
@[expose] def loEp {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) : Fin U.n :=
  if T.tin (U.ep1 e) < T.tin (U.ep2 e) then U.ep2 e else U.ep1 e

theorem loEp_eq {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) :
    T.loEp e = if T.tin (U.ep1 e) < T.tin (U.ep2 e) then U.ep2 e else U.ep1 e := rfl

theorem hiEp_loEp_props {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) :
    T.tin (T.hiEp e) < T.tin (T.loEp e) ∧
    T.loEp e ∈ T.subtree (T.hiEp e) ∧
    U.Joins e (T.hiEp e) (T.loEp e) := by
  have hne : T.tin (U.ep1 e) ≠ T.tin (U.ep2 e) := fun h => U.no_loop e (T.tin_inj h)
  have hnc := T.no_cross e
  unfold hiEp loEp
  split_ifs with hlt
  · refine ⟨hlt, (T.mem_subtree_iff _ _).mpr ?_, Or.inl ⟨rfl, rfl⟩⟩
    rcases hnc with h1 | h2
    · exact h1
    · omega
  · have hgt : T.tin (U.ep2 e) < T.tin (U.ep1 e) := by omega
    refine ⟨hgt, (T.mem_subtree_iff _ _).mpr ?_, Or.inr ⟨rfl, rfl⟩⟩
    rcases hnc with h1 | h2
    · omega
    · exact h2

theorem mem_outBackEdges_iff {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) (e : Fin U.m) :
    e ∈ T.outBackEdges v ↔
      ¬T.IsTreeEdge e ∧ T.loEp e ∈ T.subtree v ∧ T.tin (T.hiEp e) < T.tin v := by
  classical
  have hhl := T.hiEp_loEp_props e
  have hcr_iff : U.Crosses (T.subtree v) e ↔
      (T.hiEp e ∈ T.subtree v ∧ T.loEp e ∉ T.subtree v) ∨
      (T.hiEp e ∉ T.subtree v ∧ T.loEp e ∈ T.subtree v) := by
    rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [MultiGraph.crosses_iff, h1, h2]
    · simp [MultiGraph.crosses_iff, h1, h2, or_comm, and_comm]
  rw [T.mem_outBackEdges v e, hcr_iff]
  constructor
  · rintro ⟨hnt, ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩⟩
    · exfalso
      exact hlo (T.subtree_subset_of_mem hhi hhl.2.1)
    · refine ⟨hnt, hlo, ?_⟩
      have hlo' := (T.mem_subtree_iff v _).mp hlo
      have hlo_hi := (T.mem_subtree_iff _ _).mp hhl.2.1
      rw [inSubtree_iff] at hlo' hlo_hi
      by_contra hge
      have hhi_in : T.hiEp e ∈ T.subtree v := (T.mem_subtree_iff v _).mpr ⟨by omega, by omega⟩
      exact hhi hhi_in
  · rintro ⟨hnt, hlo, hlt⟩
    refine ⟨hnt, Or.inr ⟨fun hhi => ?_, hlo⟩⟩
    have hhi' := (T.mem_subtree_iff v _).mp hhi
    rw [inSubtree_iff] at hhi'; omega

theorem outBackEdges_nonempty_of_twoEdgeConn {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    (T : DFSTree U) {v : Fin U.n} (hv : v ≠ T.root) : (T.outBackEdges v).Nonempty := by
  have hroot_not : T.root ∉ T.subtree v := fun h => by
    have h1 := (T.mem_subtree_iff v T.root).mp h
    rw [inSubtree_iff] at h1; have := T.tin_root; exact hv (T.tin_inj (by omega))
  obtain ⟨e, he_ne, hcr⟩ :=
    U.exists_crossing_of_reachWithout (h2 (T.parentEdge v) v T.root) (T.self_mem_subtree v)
      hroot_not
  have hnt : ¬T.IsTreeEdge e := by
    rintro ⟨w, hw, rfl⟩
    have hwv := (T.parentEdge_crosses_subtree_iff hw).mp hcr
    subst hwv; exact he_ne (Finset.mem_singleton_self _)
  exact ⟨e, (T.mem_outBackEdges v e).mpr ⟨hnt, hcr⟩⟩

/-- Specification of `lowpt v`: minimum `tin (hiEp e)` over `e ∈ T.outBackEdges v` (or `T.tin v`
when `outBackEdges v = ∅`, which only happens at `T.root`). -/
noncomputable def lowSpec {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) : ℕ := by
  classical
  exact if h : (T.outBackEdges v).Nonempty then
    ((T.outBackEdges v).image fun e => T.tin (T.hiEp e)).min' (h.image _)
  else T.tin v

theorem lowSpec_le_tin {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) :
    T.lowSpec v ≤ T.tin v := by
  classical
  unfold lowSpec
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    have h1 := Finset.min'_le ((T.outBackEdges v).image fun e => T.tin (T.hiEp e))
      (T.tin (T.hiEp e)) (Finset.mem_image_of_mem _ he)
    have h2 := ((T.mem_outBackEdges_iff v e).mp he).2.2
    omega
  · exact le_rfl

theorem lowSpec_le_of_mem_outBackEdges {U : MultiGraph} (T : DFSTree U) {v : Fin U.n}
    {e : Fin U.m} (he : e ∈ T.outBackEdges v) : T.lowSpec v ≤ T.tin (T.hiEp e) := by
  classical
  have hne : (T.outBackEdges v).Nonempty := ⟨e, he⟩
  simp only [lowSpec, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

theorem exists_outBackEdge_eq_lowSpec {U : MultiGraph} (h2 : U.IsTwoEdgeConnected) (T : DFSTree U)
    {v : Fin U.n} (hv : v ≠ T.root) :
    ∃ e ∈ T.outBackEdges v, T.tin (T.hiEp e) = T.lowSpec v := by
  classical
  have hne := T.outBackEdges_nonempty_of_twoEdgeConn h2 hv
  have hmem := Finset.min'_mem ((T.outBackEdges v).image fun e => T.tin (T.hiEp e)) (hne.image _)
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨e, he, by simp only [lowSpec, hne, ↓reduceDIte]; exact heq⟩

theorem lowSpec_lt_tin {U : MultiGraph} (h2 : U.IsTwoEdgeConnected) (T : DFSTree U)
    {v : Fin U.n} (hv : v ≠ T.root) : T.lowSpec v < T.tin v := by
  obtain ⟨e, he, heq⟩ := T.exists_outBackEdge_eq_lowSpec h2 hv
  rw [← heq]; exact ((T.mem_outBackEdges_iff v e).mp he).2.2

theorem lowSpec_root {U : MultiGraph} (T : DFSTree U) : T.lowSpec T.root = 0 := by
  have hle := T.lowSpec_le_tin T.root
  rw [T.tin_root] at hle; omega

/-- The cut block `T_w \ T_{head(tail)}` associated with `w` and its surviving downward path. -/
@[expose] def cutBlock {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) (tail : List (Fin U.n)) :
    Finset (Fin U.n) :=
  match tail with
  | [] => T.subtree w
  | v :: _ => T.subtree w \ T.subtree v

theorem cutBlock_nil {U : MultiGraph} (T : DFSTree U) (w : Fin U.n) :
    T.cutBlock w [] = T.subtree w := rfl

theorem cutBlock_cons {U : MultiGraph} (T : DFSTree U) (w v : Fin U.n) (rest : List (Fin U.n)) :
    T.cutBlock w (v :: rest) = T.subtree w \ T.subtree v := rfl

/-- Children of `u` in `T`. -/
def childrenSet {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) : Finset (Fin U.n) :=
  Finset.univ.filter fun c => c ≠ T.root ∧ T.parent c = u

theorem mem_childrenSet {U : MultiGraph} (T : DFSTree U) (u c : Fin U.n) :
    c ∈ T.childrenSet u ↔ c ≠ T.root ∧ T.parent c = u := by
  simp [childrenSet]

/-- Upward non-tree edges starting at `u` (`loEp e = u`). -/
noncomputable def upBackSet {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) : Finset (Fin U.m) := by
  classical
  exact Finset.univ.filter fun e => ¬T.IsTreeEdge e ∧ T.loEp e = u

theorem mem_upBackSet {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) (e : Fin U.m) :
    e ∈ T.upBackSet u ↔ ¬T.IsTreeEdge e ∧ T.loEp e = u := by
  classical
  simp [upBackSet]

/-- Incoming non-tree edges ending at `u` (`hiEp e = u`). -/
noncomputable def inBackSet {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) : Finset (Fin U.m) := by
  classical
  exact Finset.univ.filter fun e => ¬T.IsTreeEdge e ∧ T.hiEp e = u

theorem mem_inBackSet {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) (e : Fin U.m) :
    e ∈ T.inBackSet u ↔ ¬T.IsTreeEdge e ∧ T.hiEp e = u := by
  classical
  simp [inBackSet]

/-- Every vertex `x ∈ T.subtree w \ {w}` lies in `T.subtree c` for a unique child `c` of `w`. -/
theorem exists_unique_child_subtree {U : MultiGraph} (T : DFSTree U) {w x : Fin U.n}
    (hx : x ∈ T.subtree w) (hxw : x ≠ w) :
    ∃ c ∈ T.childrenSet w, x ∈ T.subtree c := by
  suffices ∀ d (y : Fin U.n), y ∈ T.subtree w → y ≠ w → T.tin y - T.tin w ≤ d →
      ∃ c ∈ T.childrenSet w, y ∈ T.subtree c from
    this (T.tin x - T.tin w) x hx hxw le_rfl
  intro d
  induction d with
  | zero =>
    intro y hy hyw hd
    have hy' := (T.mem_subtree_iff w y).mp hy
    rw [inSubtree_iff] at hy'
    exact absurd (T.tin_inj (by omega)) hyw
  | succ d ih =>
    intro y hy hyw hd
    have hy_ne_r : y ≠ T.root := fun hr => by
      subst hr
      have hy' := (T.mem_subtree_iff w T.root).mp hy
      rw [inSubtree_iff] at hy'; have := T.tin_root
      exact hyw (T.tin_inj (by omega)).symm
    by_cases hp : T.parent y = w
    · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ne_r, hp⟩, T.self_mem_subtree y⟩
    · have hy' := (T.mem_subtree_iff w y).mp hy
      have hpy_in : T.parent y ∈ T.subtree w :=
        (T.mem_subtree_iff w _).mpr (T.parent_step_in w y hy_ne_r hy'.1 hy'.2 hyw.symm)
      have hpp := T.parent_props y hy_ne_r
      have hpy' := (T.mem_subtree_iff w _).mp hpy_in
      rw [inSubtree_iff] at hy' hpy'
      obtain ⟨c, hc, hpyc⟩ := ih (T.parent y) hpy_in hp (by omega)
      have hpy_c' := (T.mem_subtree_iff c _).mp hpyc
      have ht := T.laminar c (T.parent y) hpy_c'
      exact ⟨c, hc, (T.mem_subtree_iff c y).mpr
        ⟨le_trans hpy_c'.1 (Nat.le_of_lt hpp.1),
          lt_of_lt_of_le (T.tin_lt_tout y).1 (le_trans hpp.2.1 ht)⟩⟩

theorem disjoint_subtree_children {U : MultiGraph} (T : DFSTree U) {w c₁ c₂ : Fin U.n}
    (hc₁ : c₁ ∈ T.childrenSet w) (hc₂ : c₂ ∈ T.childrenSet w) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  have h1 := (Finset.mem_filter.mp hc₁).2
  have h2 := (Finset.mem_filter.mp hc₂).2
  rcases T.subtree_disjoint_or_nested c₁ c₂ with hd | hsub | hsub
  · exact hd
  · exfalso
    have hc1_in := (T.mem_subtree_iff c₂ c₁).mp (hsub (T.self_mem_subtree c₁))
    have hpc1 := T.parent_step_in c₂ c₁ h1.1 hc1_in.1 hc1_in.2 hne.symm
    rw [h1.2] at hpc1
    have hp2 := (T.parent_props c₂ h2.1).1
    rw [h2.2] at hp2; omega
  · exfalso
    have hc2_in := (T.mem_subtree_iff c₁ c₂).mp (hsub (T.self_mem_subtree c₂))
    have hpc2 := T.parent_step_in c₁ c₂ h2.1 hc2_in.1 hc2_in.2 hne
    rw [h2.2] at hpc2
    have hp1 := (T.parent_props c₁ h1.1).1
    rw [h1.2] at hp1; omega

end DFSTree

namespace MultiGraph

/-- Number of edges of `U` crossing vertex set `A`. -/
noncomputable def cutDeg (U : MultiGraph) (A : Finset (Fin U.n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin U.m => U.Crosses A e).card

/-- Number of edges of `U` with one endpoint in `X` and the other in `Y`. -/
noncomputable def betweenDeg (U : MultiGraph) (X Y : Finset (Fin U.n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin U.m =>
    (U.ep1 e ∈ X ∧ U.ep2 e ∈ Y) ∨ (U.ep1 e ∈ Y ∧ U.ep2 e ∈ X)).card

theorem betweenDeg_eq_card (U : MultiGraph) (X Y : Finset (Fin U.n)) :
    U.betweenDeg X Y = (Finset.univ.filter fun e : Fin U.m =>
      (U.ep1 e ∈ X ∧ U.ep2 e ∈ Y) ∨ (U.ep1 e ∈ Y ∧ U.ep2 e ∈ X)).card := by
  unfold betweenDeg
  congr 1

/-- Cut-degree addition identity for disjoint sets `X` and `Y`. -/
theorem cutDeg_union_disjoint (U : MultiGraph) {X Y : Finset (Fin U.n)} (hd : Disjoint X Y) :
    U.cutDeg (X ∪ Y) + 2 * U.betweenDeg X Y = U.cutDeg X + U.cutDeg Y := by
  classical
  unfold cutDeg betweenDeg
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : U.ep1 e ∈ X → U.ep1 e ∉ Y := fun hx hy => Finset.disjoint_left.mp hd hx hy
  have h2 : U.ep2 e ∈ X → U.ep2 e ∉ Y := fun hx hy => Finset.disjoint_left.mp hd hx hy
  by_cases h1X : U.ep1 e ∈ X <;> by_cases h1Y : U.ep1 e ∈ Y <;>
  by_cases h2X : U.ep2 e ∈ X <;> by_cases h2Y : U.ep2 e ∈ Y
  all_goals
    first
    | exact absurd h1Y (h1 h1X)
    | exact absurd h2Y (h2 h2X)
    | simp [crosses_iff, h1X, h1Y, h2X, h2Y]

theorem cutDeg_singleton (U : MultiGraph) (w : Fin U.n) :
    U.cutDeg {w} = (Finset.univ.filter fun e : Fin U.m => U.ep1 e = w ∨ U.ep2 e = w).card := by
  classical
  unfold cutDeg
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, crosses_iff, Finset.mem_singleton]
  have hne := U.no_loop e
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h2 => hne (h.trans h2.symm)⟩
    · exact Or.inr ⟨fun h1 => hne (h1.trans h.symm), h⟩

theorem cutDeg_subtree (U : MultiGraph) (T : DFSTree U) (w : Fin U.n) :
    U.cutDeg (T.subtree w) = (if w = T.root then 0 else 1) + (T.outBackEdges w).card := by
  classical
  unfold cutDeg
  by_cases hw : w = T.root
  · subst hw
    have huniv : T.subtree T.root = Finset.univ := by
      ext x; simp only [DFSTree.mem_subtree_iff, DFSTree.inSubtree_iff, T.tin_root, T.tout_root,
        Finset.mem_univ, iff_true]; exact ⟨Nat.zero_le _, T.tin_lt x⟩
    have hnc : ∀ e : Fin U.m, ¬U.Crosses (T.subtree T.root) e := by
      intro e h; rw [huniv] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 (Finset.mem_univ _)
      · exact h1 (Finset.mem_univ _)
    have hout_empty : T.outBackEdges T.root = ∅ := by
      ext e; simp [T.mem_outBackEdges, hnc e]
    simp [hnc, hout_empty]
  · simp only [hw, ↓reduceIte]
    have hpe : U.Crosses (T.subtree w) (T.parentEdge w) :=
      (T.parentEdge_crosses_subtree_iff hw).mpr rfl
    have hsplit : (Finset.univ.filter fun e : Fin U.m => U.Crosses (T.subtree w) e) =
        insert (T.parentEdge w) (T.outBackEdges w) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        T.mem_outBackEdges]
      constructor
      · intro hcr
        by_cases ht : T.IsTreeEdge e
        · obtain ⟨u, hu, rfl⟩ := ht
          exact Or.inl (congrArg T.parentEdge ((T.parentEdge_crosses_subtree_iff hu).mp hcr))
        · exact Or.inr ⟨ht, hcr⟩
      · rintro (rfl | ⟨_, hcr⟩)
        · exact hpe
        · exact hcr
    rw [hsplit, Finset.card_insert_of_notMem]
    · omega
    · rw [T.mem_outBackEdges]; rintro ⟨hnt, _⟩; exact hnt ⟨w, hw, rfl⟩

theorem cutDeg_sdiff_subtree (U : MultiGraph) (T : DFSTree U) {w v : Fin U.n}
    (hv : v ∈ T.subtree w) (hvw : v ≠ w) (hsub : T.outBackEdges v ⊆ T.outBackEdges w) :
    U.cutDeg (T.subtree w \ T.subtree v) =
      (if w = T.root then 0 else 1) + 1 + ((T.outBackEdges w).card - (T.outBackEdges v).card) := by
  classical
  have hsub_t : T.subtree v ⊆ T.subtree w := T.subtree_subset_of_mem hv
  have hv_ne_r : v ≠ T.root := fun hr => by
    subst hr; have h1 := (T.mem_subtree_iff w T.root).mp hv
    rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root; exact hvw (T.tin_inj (by omega)).symm
  have hd : Disjoint (T.subtree w \ T.subtree v) (T.subtree v) := Finset.sdiff_disjoint
  have hunion : (T.subtree w \ T.subtree v) ∪ T.subtree v = T.subtree w :=
    Finset.sdiff_union_of_subset hsub_t
  have hadd := U.cutDeg_union_disjoint hd
  rw [hunion, U.cutDeg_subtree T w, U.cutDeg_subtree T v] at hadd
  simp only [hv_ne_r, ↓reduceIte] at hadd
  -- The ONLY edge between `T_w \ T_v` and `T_v` is `T.parentEdge v`!
  have hbet : U.betweenDeg (T.subtree w \ T.subtree v) (T.subtree v) = 1 := by
    unfold betweenDeg
    have heq : (Finset.univ.filter fun e : Fin U.m =>
        (U.ep1 e ∈ T.subtree w \ T.subtree v ∧ U.ep2 e ∈ T.subtree v) ∨
        (U.ep1 e ∈ T.subtree v ∧ U.ep2 e ∈ T.subtree w \ T.subtree v)) = {T.parentEdge v} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hcr_v : U.Crosses (T.subtree v) e := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨(Finset.mem_sdiff.mp h1).2, h2⟩
          · exact Or.inl ⟨h1, (Finset.mem_sdiff.mp h2).2⟩
        by_cases ht : T.IsTreeEdge e
        · obtain ⟨u, hu, rfl⟩ := ht
          exact congrArg T.parentEdge ((T.parentEdge_crosses_subtree_iff hu).mp hcr_v)
        · exfalso
          have hev : e ∈ T.outBackEdges v := (T.mem_outBackEdges v e).mpr ⟨ht, hcr_v⟩
          have hew := hsub hev
          have hhi_not : T.hiEp e ∉ T.subtree w := by
            have hlt := ((T.mem_outBackEdges_iff w e).mp hew).2.2
            intro hin; have := (T.mem_subtree_iff w _).mp hin; rw [DFSTree.inSubtree_iff] at this
            omega
          have hhl := T.hiEp_loEp_props e
          rcases hhl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hhi_not (h1 ▸ (Finset.mem_sdiff.mp ha).1)
          · exact hhi_not (h1 ▸ hsub_t ha)
          · exact hhi_not (h2 ▸ hsub_t hb)
          · exact hhi_not (h2 ▸ (Finset.mem_sdiff.mp hb).1)
      · rintro rfl
        have hpv := T.parent_props v hv_ne_r
        have hpar_in : T.parent v ∈ T.subtree w \ T.subtree v := by
          refine Finset.mem_sdiff.mpr ⟨(T.mem_subtree_iff w _).mpr
            (T.parent_step_in w v hv_ne_r ((T.mem_subtree_iff w v).mp hv).1
              ((T.mem_subtree_iff w v).mp hv).2 hvw.symm), fun h => ?_⟩
          have h1 := (T.mem_subtree_iff v _).mp h; rw [DFSTree.inSubtree_iff] at h1; omega
        rcases hpv.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [h1]; exact hpar_in, by rw [h2]; exact T.self_mem_subtree v⟩
        · exact Or.inr ⟨by rw [h1]; exact T.self_mem_subtree v, by rw [h2]; exact hpar_in⟩
    rw [heq, Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [hbet] at hadd
  omega

/-- If `U` is 2-edge-connected and a proper nonempty set `A` has `U.cutDeg A = 2`, then the two
crossing edges form a 2-edge-cut with side `A`. -/
theorem exists_isTwoEdgeCut_of_cutDeg_eq_two {U : MultiGraph} {A : Finset (Fin U.n)}
    (hne : A.Nonempty) (hprop : A ≠ Finset.univ) (hdeg : U.cutDeg A = 2) :
    ∃ e₁ e₂ : Fin U.m, IsTwoEdgeCut U e₁ e₂ A := by
  classical
  unfold cutDeg at hdeg
  obtain ⟨e₁, e₂, hne12, heq⟩ := Finset.card_eq_two.mp hdeg
  refine ⟨e₁, e₂, hne, hprop, hne12, fun e => ?_⟩
  have hm : e ∈ (Finset.univ.filter fun e : Fin U.m => U.Crosses A e) ↔
      e ∈ ({e₁, e₂} : Finset (Fin U.m)) := by rw [heq]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using hm

end MultiGraph

/-! ### Pure specification of Tsin's reverse-preorder absorb-eject algorithm -/

/-- Precomputed per-vertex adjacency lists (children, upward back-edges, incoming back-edges) and
DFS preorder list for running Tsin's absorb-eject pass on `(U, T)`. -/
structure TsinLists (U : MultiGraph) (T : DFSTree U) where
  /-- DFS preorder list (`order[t]` has `T.tin (order[t]) = t`). -/
  order : List (Fin U.n)
  /-- Children of each vertex `u` (in any order, duplicate-free). -/
  children : Fin U.n → List (Fin U.n)
  /-- Upward non-tree edges from `u` (`loEp e = u`, duplicate-free). -/
  upBack : Fin U.n → List (Fin U.m)
  /-- Incoming non-tree edges into `u` (`hiEp e = u`, duplicate-free). -/
  inBack : Fin U.n → List (Fin U.m)
  /-- `order` has length `U.n`. -/
  order_length : order.length = U.n
  /-- `order[t]` is the unique vertex with discovery time `t`. -/
  tin_order : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t
  /-- `children u` is duplicate-free and matches `T.childrenSet u`. -/
  children_nodup : ∀ u, (children u).Nodup
  /-- Exact membership of `children u`. -/
  mem_children_iff : ∀ u c, c ∈ children u ↔ c ∈ T.childrenSet u
  /-- `upBack u` is duplicate-free and matches `T.upBackSet u`. -/
  upBack_nodup : ∀ u, (upBack u).Nodup
  /-- Exact membership of `upBack u`. -/
  mem_upBack_iff : ∀ u e, e ∈ upBack u ↔ e ∈ T.upBackSet u
  /-- `inBack u` is duplicate-free and matches `T.inBackSet u`. -/
  inBack_nodup : ∀ u, (inBack u).Nodup
  /-- Exact membership of `inBack u`. -/
  mem_inBack_iff : ∀ u e, e ∈ inBack u ↔ e ∈ T.inBackSet u

/-- State of Tsin's reverse-preorder absorb-eject pass. -/
structure TsinState (U : MultiGraph) where
  /-- Current cut-degree of each processed vertex `w`. -/
  curDeg : Fin U.n → ℕ
  /-- Minimum discovery time of an upper back-edge endpoint leaving `T_w`. -/
  lowpt : Fin U.n → ℕ
  /-- Surviving strictly descending chain below each processed vertex `w`. -/
  tail : Fin U.n → List (Fin U.n)
  /-- Ancestor absorption pointer (`dsuParent x = x` or `T.tin (dsuParent x) < T.tin x`). -/
  dsuParent : Fin U.n → Fin U.n

/-- Initial state before processing any vertices. -/
@[expose] def tsinInit (U : MultiGraph) : TsinState U where
  curDeg := fun _ => 0
  lowpt := fun _ => 0
  tail := fun _ => []
  dsuParent := id

/-- Active surviving chain returned by a processed child `c`: eject `c` when `curDeg c = 2`. -/
@[expose] def tsinActive {U : MultiGraph} (st : TsinState U) (c : Fin U.n) : List (Fin U.n) :=
  if st.curDeg c = 2 then st.tail c else c :: st.tail c

/-- Absorb every vertex `v ∈ Q` into `w`, updating `(deg, par)`. -/
@[expose] def tsinAbsorbList {U : MultiGraph} (w : Fin U.n) (curDeg : Fin U.n → ℕ)
    (acc : ℕ × (Fin U.n → Fin U.n)) (Q : List (Fin U.n)) : ℕ × (Fin U.n → Fin U.n) :=
  Q.foldl (fun ⟨deg, par⟩ v => (deg + curDeg v - 2, Function.update par v w)) acc

/-- Update `low` over upward back-edges leaving `w`. -/
@[expose] def tsinUpBackStep {U : MultiGraph} (T : DFSTree U) (low : ℕ) (e : Fin U.m) : ℕ :=
  min low (T.tin (T.hiEp e))

/-- Process one child `c` of `w`: keep the lower-`lowpt` chain and absorb the other chain into `w`.
-/
@[expose] def tsinChildStep {U : MultiGraph} (st : TsinState U) (w : Fin U.n)
    (acc : ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)) (c : Fin U.n) :
    ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n) :=
  let (deg, low, P, par) := acc
  let Pc := tsinActive st c
  if st.lowpt c < low then
    let (deg', par') := tsinAbsorbList w st.curDeg (deg, par) P
    (deg', st.lowpt c, Pc, par')
  else
    let (deg', par') := tsinAbsorbList w st.curDeg (deg, par) Pc
    (deg', low, P, par')

/-- Absorb the longest prefix of `P` whose subtrees contain `x`, updating `(deg, P, par)`. -/
@[expose] def tsinAbsorbPrefix {U : MultiGraph} (T : DFSTree U) (w x : Fin U.n)
    (curDeg : Fin U.n → ℕ) (deg : ℕ) :
    List (Fin U.n) → (Fin U.n → Fin U.n) → ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)
  | [], par => (deg, [], par)
  | v :: rest, par =>
    if T.InSubtree v x then
      tsinAbsorbPrefix T w x curDeg (deg + curDeg v - 2) rest (Function.update par v w)
    else (deg, v :: rest, par)

/-- Process one incoming back-edge `e ∈ inBack w`: absorb the prefix of `P` containing `loEp e`,
then delete the resulting self-loop (`deg - 2`). -/
@[expose] def tsinInBackStep {U : MultiGraph} (T : DFSTree U) (st : TsinState U) (w : Fin U.n)
    (acc : ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)) (e : Fin U.m) :
    ℕ × List (Fin U.n) × (Fin U.n → Fin U.n) :=
  let (deg, P, par) := acc
  let (deg1, P1, par1) := tsinAbsorbPrefix T w (T.loEp e) st.curDeg deg P par
  (deg1 - 2, P1, par1)

/-- Process a single vertex `w` in Tsin's reverse-preorder pass. -/
@[expose] noncomputable def tsinProcessVertex {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (st : TsinState U) (w : Fin U.n) : TsinState U :=
  let deg0 := U.cutDeg {w}
  let low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
  let (deg2, low2, P2, par2) :=
    (L.children w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
  let (deg3, P3, par3) := (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2)
  { curDeg := Function.update st.curDeg w deg3
    lowpt := Function.update st.lowpt w low2
    tail := Function.update st.tail w P3
    dsuParent := par3 }

/-- Full reverse-preorder Tsin absorb-eject pass. -/
@[expose] noncomputable def tsinRun {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T) :
    TsinState U :=
  L.order.reverse.foldl (tsinProcessVertex L) (tsinInit U)

/-- Canonical 3-ECC representative of `x` obtained by iterating `dsuParent` `n` times. -/
@[expose] def tsinRoot {n : ℕ} (par : Fin n → Fin n) (steps : ℕ) (x : Fin n) : Fin n :=
  par^[steps] x

theorem tsinActive_eq {U : MultiGraph} (st : TsinState U) (c : Fin U.n) :
    tsinActive st c = if st.curDeg c = 2 then st.tail c else c :: st.tail c := rfl

theorem tsinAbsorbList_eq {U : MultiGraph} (w : Fin U.n) (curDeg : Fin U.n → ℕ)
    (acc : ℕ × (Fin U.n → Fin U.n)) (Q : List (Fin U.n)) :
    tsinAbsorbList w curDeg acc Q =
      Q.foldl (fun ⟨deg, par⟩ v => (deg + curDeg v - 2, Function.update par v w)) acc := rfl

theorem tsinUpBackStep_eq {U : MultiGraph} (T : DFSTree U) (low : ℕ) (e : Fin U.m) :
    tsinUpBackStep T low e = min low (T.tin (T.hiEp e)) := rfl

theorem tsinChildStep_eq {U : MultiGraph} (st : TsinState U) (w : Fin U.n)
    (acc : ℕ × ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)) (c : Fin U.n) :
    tsinChildStep st w acc c =
      let Pc := tsinActive st c
      if st.lowpt c < acc.2.1 then
        let (deg', par') := tsinAbsorbList w st.curDeg (acc.1, acc.2.2.2) acc.2.2.1
        (deg', st.lowpt c, Pc, par')
      else
        let (deg', par') := tsinAbsorbList w st.curDeg (acc.1, acc.2.2.2) Pc
        (deg', acc.2.1, acc.2.2.1, par') := rfl

theorem tsinAbsorbPrefix_nil {U : MultiGraph} (T : DFSTree U) (w x : Fin U.n)
    (curDeg : Fin U.n → ℕ) (deg : ℕ) (par : Fin U.n → Fin U.n) :
    tsinAbsorbPrefix T w x curDeg deg [] par = (deg, [], par) := rfl

theorem tsinAbsorbPrefix_cons {U : MultiGraph} (T : DFSTree U) (w x v : Fin U.n)
    (curDeg : Fin U.n → ℕ) (deg : ℕ) (rest : List (Fin U.n)) (par : Fin U.n → Fin U.n) :
    tsinAbsorbPrefix T w x curDeg deg (v :: rest) par =
      if T.InSubtree v x then
        tsinAbsorbPrefix T w x curDeg (deg + curDeg v - 2) rest (Function.update par v w)
      else (deg, v :: rest, par) := rfl

theorem tsinInBackStep_eq {U : MultiGraph} (T : DFSTree U) (st : TsinState U) (w : Fin U.n)
    (acc : ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)) (e : Fin U.m) :
    tsinInBackStep T st w acc e =
      let (deg1, P1, par1) := tsinAbsorbPrefix T w (T.loEp e) st.curDeg acc.1 acc.2.1 acc.2.2
      (deg1 - 2, P1, par1) := rfl

theorem tsinProcessVertex_eq {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    (st : TsinState U) (w : Fin U.n) :
    tsinProcessVertex L st w =
      let deg0 := U.cutDeg {w}
      let low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
      let (deg2, low2, P2, par2) :=
        (L.children w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
      let (deg3, P3, par3) := (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2)
      { curDeg := Function.update st.curDeg w deg3
        lowpt := Function.update st.lowpt w low2
        tail := Function.update st.tail w P3
        dsuParent := par3 } := rfl

theorem tsinRun_eq {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T) :
    tsinRun L = L.order.reverse.foldl (tsinProcessVertex L) (tsinInit U) := rfl

theorem tsinRoot_eq {n : ℕ} (par : Fin n → Fin n) (steps : ℕ) (x : Fin n) :
    tsinRoot par steps x = par^[steps] x := rfl

/-! ### Auxiliary list & absorption lemmas -/

theorem tsinAbsorbList_props {U : MultiGraph} (w : Fin U.n) (curDeg : Fin U.n → ℕ)
    (deg : ℕ) (par : Fin U.n → Fin U.n) (Q : List (Fin U.n)) (hge : ∀ v ∈ Q, 2 ≤ curDeg v) :
    let res := tsinAbsorbList w curDeg (deg, par) Q
    res.1 = deg + (Q.map fun v => curDeg v - 2).sum ∧
    (∀ v ∈ Q, res.2 v = w) ∧
    (∀ x, x ∉ Q → res.2 x = par x) := by
  induction Q generalizing deg par with
  | nil => exact ⟨by simp [tsinAbsorbList], fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons v rest ih =>
    have hv := hge v List.mem_cons_self
    have hrest := fun u hu => hge u (List.mem_cons_of_mem _ hu)
    have h1 := ih (deg + curDeg v - 2) (Function.update par v w) hrest
    dsimp only [tsinAbsorbList, List.foldl_cons] at h1 ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [h1.1, List.map_cons, List.sum_cons]; omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hur
      · by_cases hmem : u ∈ rest
        · exact h1.2.1 u hmem
        · rw [h1.2.2 u hmem, Function.update_self]
      · exact h1.2.1 u hur
    · intro x hx
      have hne : x ≠ v := fun h => hx (h ▸ List.mem_cons_self)
      have hnr : x ∉ rest := fun h => hx (List.mem_cons_of_mem _ h)
      rw [h1.2.2 x hnr, Function.update_of_ne hne]

theorem tsinAbsorbPrefix_props {U : MultiGraph} (T : DFSTree U) (w x : Fin U.n)
    (curDeg : Fin U.n → ℕ) (deg : ℕ) (P : List (Fin U.n)) (par : Fin U.n → Fin U.n)
    (hge : ∀ v ∈ P, 2 ≤ curDeg v) :
    ∃ pref rem, P = pref ++ rem ∧
      (∀ v ∈ pref, T.InSubtree v x) ∧
      (∀ v rest, rem = v :: rest → ¬T.InSubtree v x) ∧
      tsinAbsorbPrefix T w x curDeg deg P par =
        ((tsinAbsorbList w curDeg (deg, par) pref).1, rem,
          (tsinAbsorbList w curDeg (deg, par) pref).2) := by
  induction P generalizing deg par with
  | nil => exact ⟨[], [], rfl, fun _ h => by simp at h, fun _ _ h => by simp at h, rfl⟩
  | cons v rest ih =>
    unfold tsinAbsorbPrefix
    by_cases hin : T.InSubtree v x
    · simp only [hin, ↓reduceIte]
      have hrest := fun u hu => hge u (List.mem_cons_of_mem _ hu)
      obtain ⟨pref, rem, heq, hpin, hrem, hres⟩ :=
        ih (deg + curDeg v - 2) (Function.update par v w) hrest
      refine ⟨v :: pref, rem, by simp [heq], ?_, hrem, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hin
        · exact hpin u hu'
      · simpa [tsinAbsorbList, List.foldl_cons] using hres
    · simp only [hin, ↓reduceIte]
      refine ⟨[], v :: rest, rfl, fun _ h => by simp at h, ?_, rfl⟩
      intro u r heq; cases heq; exact hin

/-! ### Chain structure, telescoping, and 3-edge-connectivity soundness -/

/-- Valid descending chain `P` strictly below `w` (or `active(c)` starting at `c`):
each `v ∈ P` has `curDeg v ≥ 3`, consecutive nodes satisfy strict subtree nesting and
`outBackEdges` inclusion, and every node's stored `st.tail u` equals the suffix after `u`. -/
@[expose] def ChainOK {U : MultiGraph} (T : DFSTree U) (st : TsinState U) (top : Fin U.n) :
    List (Fin U.n) → Prop
  | [] => True
  | v :: rest =>
    v ∈ T.subtree top ∧ v ≠ top ∧ 3 ≤ st.curDeg v ∧
    T.outBackEdges v ⊆ T.outBackEdges top ∧
    st.tail v = rest ∧
    ChainOK T st v rest

theorem chainOK_mem_props {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)} (h : ChainOK T st top P) :
    ∀ v ∈ P, v ∈ T.subtree top ∧ v ≠ top ∧ 3 ≤ st.curDeg v ∧
      T.outBackEdges v ⊆ T.outBackEdges top := by
  induction P generalizing top with
  | nil => intro _ hm; simp at hm
  | cons u rest ih =>
    obtain ⟨hu_sub, hu_ne, hu_deg, hu_out, _, hrest⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨hu_sub, hu_ne, hu_deg, hu_out⟩
    · obtain ⟨hv_u, hv_ne_u, hv_deg, hv_out⟩ := ih hrest v hv'
      have hv_top := T.subtree_subset_of_mem hu_sub hv_u
      have hv_ne_top : v ≠ top := fun heq => by
        subst v
        have h1 := (T.mem_subtree_iff top u).mp hu_sub
        have h2 := (T.mem_subtree_iff u top).mp hv_u
        rw [DFSTree.inSubtree_iff] at h1 h2
        exact hu_ne (T.tin_inj (le_antisymm h2.1 h1.1))
      exact ⟨hv_top, hv_ne_top, hv_deg, Finset.Subset.trans hv_out hu_out⟩

theorem chainOK_suffix {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)} (h : ChainOK T st top P) {pref rem : List (Fin U.n)}
    (heq : P = pref ++ rem) : ChainOK T st top rem := by
  induction pref generalizing top P with
  | nil => simpa [heq] using h
  | cons u pref' ih =>
    subst heq
    obtain ⟨hu_sub, hu_ne, _, hu_out, _, hrest⟩ := h
    have hrem := ih hrest rfl
    cases rem with
    | nil => trivial
    | cons v rest' =>
      obtain ⟨hv_u, hv_ne_u, hv_deg, hv_out, hv_tail, hrest'⟩ := hrem
      have hv_top := T.subtree_subset_of_mem hu_sub hv_u
      have hv_ne_top : v ≠ top := fun h' => by
        subst v
        have h1 := (T.mem_subtree_iff top u).mp hu_sub
        have h2 := (T.mem_subtree_iff u top).mp hv_u
        rw [DFSTree.inSubtree_iff] at h1 h2
        exact hu_ne (T.tin_inj (le_antisymm h2.1 h1.1))
      exact ⟨hv_top, hv_ne_top, hv_deg, Finset.Subset.trans hv_out hu_out, hv_tail, hrest'⟩

/-- Telescoping sum of `curDeg v - 2` over a nonempty prefix of a valid chain. -/
theorem chainOK_telescope {U : MultiGraph} (h2 : U.IsTwoEdgeConnected) {T : DFSTree U}
    {st : TsinState U} {top : Fin U.n} {P : List (Fin U.n)}
    (hch : ChainOK T st top P)
    (hdeg : ∀ v ∈ P, st.curDeg v = U.cutDeg (T.cutBlock v (st.tail v)))
    {pref rem : List (Fin U.n)} (heq : P = pref ++ rem)
    {v₁ : Fin U.n} {pref' : List (Fin U.n)} (hpref : pref = v₁ :: pref') :
    match rem with
    | [] => (pref.map fun v => st.curDeg v - 2).sum = (T.outBackEdges v₁).card - 1 ∧
        1 ≤ (T.outBackEdges v₁).card
    | u :: _ => (pref.map fun v => st.curDeg v - 2).sum =
        (T.outBackEdges v₁).card - (T.outBackEdges u).card ∧
        T.outBackEdges u ⊆ T.outBackEdges v₁ := by
  induction pref' generalizing top P pref v₁ with
  | nil =>
    subst hpref; subst heq
    obtain ⟨hv1_sub, hv1_ne, _, _, hv1_tail, hrest⟩ := hch
    have hv1_ne_r : v₁ ≠ T.root := fun hr => by
      subst hr; have h1 := (T.mem_subtree_iff top T.root).mp hv1_sub
      rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root
      exact hv1_ne (T.tin_inj (by omega)).symm
    have hd1 := hdeg v₁ List.mem_cons_self
    rw [hv1_tail] at hd1
    cases rem with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      change st.curDeg v₁ = U.cutDeg (T.subtree v₁) at hd1
      rw [U.cutDeg_subtree T v₁] at hd1
      simp only [hv1_ne_r, ↓reduceIte] at hd1
      have hne := (T.outBackEdges_nonempty_of_twoEdgeConn h2 hv1_ne_r).card_pos
      exact ⟨by omega, hne⟩
    | cons u rest =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      obtain ⟨hu_sub, hu_ne, _, hu_out, _, _⟩ := hrest
      change st.curDeg v₁ = U.cutDeg (T.subtree v₁ \ T.subtree u) at hd1
      rw [U.cutDeg_sdiff_subtree T hu_sub hu_ne hu_out] at hd1
      simp only [hv1_ne_r, ↓reduceIte] at hd1
      exact ⟨by omega, hu_out⟩
  | cons v₂ pref'' ih =>
    subst hpref; subst heq
    obtain ⟨hv1_sub, hv1_ne, _, _, hv1_tail, hrest1⟩ := hch
    have hv1_ne_r : v₁ ≠ T.root := fun hr => by
      subst hr; have h1 := (T.mem_subtree_iff top T.root).mp hv1_sub
      rw [DFSTree.inSubtree_iff] at h1; have := T.tin_root
      exact hv1_ne (T.tin_inj (by omega)).symm
    have hd1 := hdeg v₁ List.mem_cons_self
    rw [hv1_tail] at hd1
    have ⟨hv2_sub, hv2_ne, _, hv2_out, _, _⟩ := hrest1
    change st.curDeg v₁ = U.cutDeg (T.subtree v₁ \ T.subtree v₂) at hd1
    rw [U.cutDeg_sdiff_subtree T hv2_sub hv2_ne hv2_out] at hd1
    simp only [hv1_ne_r, ↓reduceIte] at hd1
    have hrec := ih hrest1 (fun v hv => hdeg v (List.mem_cons_of_mem _ hv)) rfl rfl
    have hle12 := Finset.card_le_card hv2_out
    cases rem with
    | nil =>
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      exact ⟨by omega, by omega⟩
    | cons u rest =>
      simp only [List.map_cons, List.sum_cons] at hrec ⊢
      have hle2u := Finset.card_le_card hrec.2
      exact ⟨by omega, Finset.Subset.trans hrec.2 hv2_out⟩

/-- No 2-edge-cut side `A ⊆ T.subtree c` (avoiding `T.root`) contains `v`. -/
@[expose] def NoInnerCut {U : MultiGraph} (T : DFSTree U) (c v : Fin U.n) : Prop :=
  ∀ e₁ e₂ A, IsTwoEdgeCut U e₁ e₂ A → T.root ∉ A → A ⊆ T.subtree c → v ∉ A

/-- Soundness of absorbing `v ∈ T.subtree c` into `w` when `w = T.root` or `w` has another
branch/back-edge outside `T.subtree c` reaching `≤ T.lowSpec c`. -/
theorem threeEdgeConn_of_absorb_child {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    (T : DFSTree U) {w c v : Fin U.n} (hc : c ∈ T.childrenSet w) (hv_c : v ∈ T.subtree c)
    (hno : NoInnerCut T c v)
    (hother : w = T.root ∨
      ∃ e₀ : Fin U.m, ¬T.IsTreeEdge e₀ ∧ T.loEp e₀ ∈ T.subtree w \ T.subtree c ∧
        T.tin (T.hiEp e₀) ≤ T.lowSpec c) :
    U.ThreeEdgeConn v w := by
  classical
  have hc_p := (Finset.mem_filter.mp hc).2
  have hc_w : c ∈ T.subtree w := by
    have hp := T.parent_props c hc_p.1
    rw [hc_p.2] at hp
    exact (T.mem_subtree_iff w c).mpr
      ⟨Nat.le_of_lt hp.1, lt_of_lt_of_le (T.tin_lt_tout c).1 hp.2.1⟩
  have hv_w : v ∈ T.subtree w := T.subtree_subset_of_mem hc_w hv_c
  rw [threeEdgeConn_iff_forall_cut h2]
  intro e₁ e₂ A hcut
  suffices hnoroot : ∀ B, IsTwoEdgeCut U e₁ e₂ B → T.root ∉ B → (v ∈ B ↔ w ∈ B) by
    by_cases hr : T.root ∈ A
    · let B := Finset.univ \ A
      have hB_cut : IsTwoEdgeCut U e₁ e₂ B := by
        refine ⟨?_, ?_, hcut.2.2.1, fun e => ?_⟩
        · by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hcut.2.1 (Finset.eq_univ_iff_forall.mpr fun x => by
            by_contra hx
            have : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hne] at this; exact Finset.notMem_empty x this)
        · intro heq; have : T.root ∈ B := heq ▸ Finset.mem_univ T.root
          exact (Finset.mem_sdiff.mp this).2 hr
        · rw [← hcut.2.2.2 e]; simp only [MultiGraph.crosses_iff]
          simp [B, or_comm]
      have hB_nr : T.root ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hr
      have := hnoroot B hB_cut hB_nr
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      exact not_iff_not.mp this
    · exact hnoroot A hcut hr
  intro B hB hrB
  rcases twoEdgeCut_classification h2 T hB hrB with
    ⟨u, hu, b, _, _, rfl⟩ | ⟨u, z, hu, hz, hzu, hzu_ne, _, hout_eq, rfl⟩
  · constructor
    · intro hvu
      by_contra hwu
      have hu_c : u ∈ T.subtree c := by
        rcases T.subtree_disjoint_or_nested u c with hd | hsub | hsub
        · exact absurd hv_c (Finset.disjoint_left.mp hd hvu)
        · exact hsub (T.self_mem_subtree u)
        · exfalso
          have hwc : w ∈ T.subtree u := by
            have hc_u := (T.mem_subtree_iff u c).mp (hsub (T.self_mem_subtree c))
            by_cases hcu : c = u
            · subst hcu; exact (hno e₁ e₂ (T.subtree c) hB hrB (Finset.Subset.refl _) hvu).elim
            · have := T.parent_step_in u c hc_p.1 hc_u.1 hc_u.2 (Ne.symm hcu)
              rw [hc_p.2] at this; exact (T.mem_subtree_iff u w).mpr this
          exact hwu hwc
      exact hno e₁ e₂ (T.subtree u) hB hrB (T.subtree_subset_of_mem hu_c) hvu
    · intro hwu; exact T.subtree_subset_of_mem hwu hv_w
  · constructor
    · intro hvB
      obtain ⟨hvu, hvz⟩ := Finset.mem_sdiff.mp hvB
      by_contra hwB
      by_cases hwu : w ∈ T.subtree u
      · have hwz : w ∈ T.subtree z := by
          by_contra hnwz; exact hwB (Finset.mem_sdiff.mpr ⟨hwu, hnwz⟩)
        exact hvz (T.subtree_subset_of_mem hwz hv_w)
      · have hu_c : u ∈ T.subtree c := by
          rcases T.subtree_disjoint_or_nested u c with hd | hsub | hsub
          · exact absurd hv_c (Finset.disjoint_left.mp hd hvu)
          · exact hsub (T.self_mem_subtree u)
          · exfalso
            have hc_u := (T.mem_subtree_iff u c).mp (hsub (T.self_mem_subtree c))
            by_cases hcu : c = u
            · subst hcu
              exact hno e₁ e₂ (T.subtree c \ T.subtree z) hB hrB Finset.sdiff_subset hvB
            · have := T.parent_step_in u c hc_p.1 hc_u.1 hc_u.2 (Ne.symm hcu)
              rw [hc_p.2] at this; exact hwu ((T.mem_subtree_iff u w).mpr this)
        exact hno e₁ e₂ (T.subtree u \ T.subtree z) hB hrB
          (Finset.Subset.trans Finset.sdiff_subset (T.subtree_subset_of_mem hu_c)) hvB
    · intro hwB
      obtain ⟨hwu, hwz⟩ := Finset.mem_sdiff.mp hwB
      have hvu : v ∈ T.subtree u := T.subtree_subset_of_mem hwu hv_w
      refine Finset.mem_sdiff.mpr ⟨hvu, fun hvz => ?_⟩
      rcases hother with rfl | ⟨e₀, hnt0, hlo0, hhi0⟩
      · exact hrB hwB
      · have hz_c : z ∈ T.subtree c := by
          rcases T.subtree_disjoint_or_nested z c with hd | hsub | hsub
          · exact absurd hv_c (Finset.disjoint_left.mp hd hvz)
          · exact hsub (T.self_mem_subtree z)
          · by_cases hcz : c = z
            · exact hcz ▸ T.self_mem_subtree c
            · exfalso
              have hc_z := (T.mem_subtree_iff z c).mp (hsub (T.self_mem_subtree c))
              have := T.parent_step_in z c hc_p.1 hc_z.1 hc_z.2 (Ne.symm hcz)
              rw [hc_p.2] at this; exact hwz ((T.mem_subtree_iff z w).mpr this)
        have hsub_zc : T.outBackEdges z ⊆ T.outBackEdges c := by
          intro e he
          have heu : e ∈ T.outBackEdges u := hout_eq ▸ he
          obtain ⟨hnt, hlo, hhi⟩ := (T.mem_outBackEdges_iff z e).mp he
          have hhi_u := ((T.mem_outBackEdges_iff u e).mp heu).2.2
          have hc_u := (T.mem_subtree_iff u c).mp (T.subtree_subset_of_mem hwu hc_w)
          rw [DFSTree.inSubtree_iff] at hc_u
          exact (T.mem_outBackEdges_iff c e).mpr
            ⟨hnt, T.subtree_subset_of_mem hz_c hlo, by omega⟩
        obtain ⟨eu, heu, heu_eq⟩ := T.exists_outBackEdge_eq_lowSpec h2 hu
        have hec : eu ∈ T.outBackEdges c := hsub_zc (hout_eq ▸ heu)
        have hlc_le : T.lowSpec c ≤ T.lowSpec u :=
          heu_eq ▸ T.lowSpec_le_of_mem_outBackEdges hec
        have hlu_lt : T.lowSpec u < T.tin u := T.lowSpec_lt_tin h2 hu
        have he0_u : e₀ ∈ T.outBackEdges u :=
          (T.mem_outBackEdges_iff u e₀).mpr
            ⟨hnt0, T.subtree_subset_of_mem hwu (Finset.mem_sdiff.mp hlo0).1, by omega⟩
        have he0_z : e₀ ∈ T.outBackEdges z := hout_eq ▸ he0_u
        have hlo0_z := ((T.mem_outBackEdges_iff z e₀).mp he0_z).2.1
        exact (Finset.mem_sdiff.mp hlo0).2 (T.subtree_subset_of_mem hz_c hlo0_z)

/-- Soundness of absorbing `v ∈ T.subtree c` into `w` when an incoming back-edge `e ∈ inBack w`
starts inside `T.subtree v`. -/
theorem threeEdgeConn_of_absorb_inBack {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    (T : DFSTree U) {w c v : Fin U.n} (hc : c ∈ T.childrenSet w) (hv_c : v ∈ T.subtree c)
    (hno : NoInnerCut T c v) {e : Fin U.m} (he : e ∈ T.inBackSet w) (hlo : T.loEp e ∈ T.subtree v) :
    U.ThreeEdgeConn v w := by
  classical
  have hc_p := (Finset.mem_filter.mp hc).2
  have hc_w : c ∈ T.subtree w := by
    have hp := T.parent_props c hc_p.1; rw [hc_p.2] at hp
    exact (T.mem_subtree_iff w c).mpr
      ⟨Nat.le_of_lt hp.1, lt_of_lt_of_le (T.tin_lt_tout c).1 hp.2.1⟩
  have hv_w : v ∈ T.subtree w := T.subtree_subset_of_mem hc_w hv_c
  rw [threeEdgeConn_iff_forall_cut h2]
  intro e₁ e₂ A hcut
  suffices hnoroot : ∀ B, IsTwoEdgeCut U e₁ e₂ B → T.root ∉ B → (v ∈ B ↔ w ∈ B) by
    by_cases hr : T.root ∈ A
    · let B := Finset.univ \ A
      have hB_cut : IsTwoEdgeCut U e₁ e₂ B := by
        refine ⟨?_, ?_, hcut.2.2.1, fun e => ?_⟩
        · by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact hcut.2.1 (Finset.eq_univ_iff_forall.mpr fun x => by
            by_contra hx
            have : x ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
            rw [hne] at this; exact Finset.notMem_empty x this)
        · intro heq; exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ T.root)).2 hr
        · rw [← hcut.2.2.2 e]; simp only [MultiGraph.crosses_iff]
          simp [B, or_comm]
      have := hnoroot B hB_cut (fun h => (Finset.mem_sdiff.mp h).2 hr)
      simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      exact not_iff_not.mp this
    · exact hnoroot A hcut hr
  intro B hB hrB
  rcases twoEdgeCut_classification h2 T hB hrB with
    ⟨u, hu, b, _, _, rfl⟩ | ⟨u, z, hu, hz, hzu, _, _, hout_eq, rfl⟩
  · constructor
    · intro hvu
      by_contra hwu
      have hu_c : u ∈ T.subtree c := by
        rcases T.subtree_disjoint_or_nested u c with hd | hsub | hsub
        · exact absurd hv_c (Finset.disjoint_left.mp hd hvu)
        · exact hsub (T.self_mem_subtree u)
        · exfalso
          have hc_u := (T.mem_subtree_iff u c).mp (hsub (T.self_mem_subtree c))
          by_cases hcu : c = u
          · subst hcu; exact hno e₁ e₂ (T.subtree c) hB hrB (Finset.Subset.refl _) hvu
          · have := T.parent_step_in u c hc_p.1 hc_u.1 hc_u.2 (Ne.symm hcu)
            rw [hc_p.2] at this; exact hwu ((T.mem_subtree_iff u w).mpr this)
      exact hno e₁ e₂ (T.subtree u) hB hrB (T.subtree_subset_of_mem hu_c) hvu
    · intro hwu; exact T.subtree_subset_of_mem hwu hv_w
  · constructor
    · intro hvB
      obtain ⟨hvu, hvz⟩ := Finset.mem_sdiff.mp hvB
      by_contra hwB
      by_cases hwu : w ∈ T.subtree u
      · have hwz : w ∈ T.subtree z := by
          by_contra hnwz; exact hwB (Finset.mem_sdiff.mpr ⟨hwu, hnwz⟩)
        exact hvz (T.subtree_subset_of_mem hwz hv_w)
      · have hu_c : u ∈ T.subtree c := by
          rcases T.subtree_disjoint_or_nested u c with hd | hsub | hsub
          · exact absurd hv_c (Finset.disjoint_left.mp hd hvu)
          · exact hsub (T.self_mem_subtree u)
          · exfalso
            have hc_u := (T.mem_subtree_iff u c).mp (hsub (T.self_mem_subtree c))
            by_cases hcu : c = u
            · subst hcu; exact hno e₁ e₂ (T.subtree c \ T.subtree z) hB hrB Finset.sdiff_subset hvB
            · have := T.parent_step_in u c hc_p.1 hc_u.1 hc_u.2 (Ne.symm hcu)
              rw [hc_p.2] at this; exact hwu ((T.mem_subtree_iff u w).mpr this)
        exact hno e₁ e₂ (T.subtree u \ T.subtree z) hB hrB
          (Finset.Subset.trans Finset.sdiff_subset (T.subtree_subset_of_mem hu_c)) hvB
    · intro hwB
      obtain ⟨hwu, hwz⟩ := Finset.mem_sdiff.mp hwB
      refine Finset.mem_sdiff.mpr ⟨T.subtree_subset_of_mem hwu hv_w, fun hvz => ?_⟩
      obtain ⟨hnt, hhi⟩ := (Finset.mem_filter.mp he).2
      have hlo_z : T.loEp e ∈ T.subtree z := T.subtree_subset_of_mem hvz hlo
      have hhi_lt_z : T.tin (T.hiEp e) < T.tin z := by
        rw [hhi]
        have hz_w := (T.mem_subtree_iff w z).mp (by
          rcases T.subtree_disjoint_or_nested z w with hd | hsub | hsub
          · exact absurd hv_w (Finset.disjoint_left.mp hd hvz)
          · exact hsub (T.self_mem_subtree z)
          · exact absurd (hsub (T.self_mem_subtree w)) hwz)
        rw [DFSTree.inSubtree_iff] at hz_w
        have hne : w ≠ z := fun h => hwz (h ▸ T.self_mem_subtree z)
        have htin_ne : T.tin w ≠ T.tin z := fun h => hne (T.tin_inj h)
        omega
      have he_z : e ∈ T.outBackEdges z := (T.mem_outBackEdges_iff z e).mpr ⟨hnt, hlo_z, hhi_lt_z⟩
      have he_u : e ∈ T.outBackEdges u := hout_eq ▸ he_z
      have hhi_lt_u := ((T.mem_outBackEdges_iff u e).mp he_u).2.2
      rw [hhi] at hhi_lt_u
      have hwu' := (T.mem_subtree_iff u w).mp hwu; rw [DFSTree.inSubtree_iff] at hwu'
      omega

end Papers.arxiv_2605_13074
