module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Breadth First Search and Spanning Trees in Directed Graphs", arXiv:2604.12370,
   https://arxiv.org/abs/2604.12370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12370.Decremental
public import Papers.arxiv_2604_12370.IncrementalScan

/-!
# Decremental BFS Stage 1 (Subtree Pre-Scan) Correctness

This file proves the complete correctness and work-accounting specification of Stage 1
(`decPreScanLoop`, `main.tex` lines 555–574) of Algorithm 2 (`alg:dec-bfs-remove-edge`).

## Main definitions

* `Papers.arxiv_2604_12370.InSubtree`: reachability in `S.treeDigraph` from the detached root `y`.
* `Papers.arxiv_2604_12370.PreScanCore`: Stage 1 invariant maintained across every edge, vertex,
  and BFS layer of the detached subtree `S_y`.

## Main results

* `Papers.arxiv_2604_12370.isTreeDescendant_spec`: `isTreeDescendant S y S.bfsRevInt.length z`
  decides `InSubtree S y z` on any valid BFS state.
* `Papers.arxiv_2604_12370.dist_delEdge_eq_of_not_inSubtree`: vertices outside the detached
  subtree keep their exact BFS distance after deleting `(x, y)`.
* `Papers.arxiv_2604_12370.decPreScanLoop_spec`: complete post-condition of Stage 1 (`Nodup`
  enumeration of `InSubtree S₀ y`, exact edge scan count `∑ q ∈ S_y, (A.adjPred q).length`,
  disjoint `monitor`/`unreachable` partition of `S_y`, reachability of `monitor`, exact `addLevel`
  buckets, and `Nodup` `unreachord`).
-/

namespace Papers.arxiv_2604_12370

public section

section PreScan

universe u
variable {V : Type u}

/-- Membership in the BFS-tree subtree rooted at `y` in state `S`. -/
@[expose] def InSubtree (S : BFSState V) (y q : V) : Prop :=
  Relation.ReflTransGen S.treeDigraph.Adj y q

/-- In any valid BFS state, `bfsLevel.length ≤ bfsRevInt.length`. -/
theorem bfsLevel_length_le_revInt_length {G : Digraph V} {r : V} {S : BFSState V}
    (hS : ValidBFSState G r S) : S.bfsLevel.length ≤ S.bfsRevInt.length := by
  have hle : ∀ l (hl : l < S.bfsLevel.length), l ≤ S.bfsLevel[l] := by
    intro l
    induction l with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hS.invI2.bfsLevel_strictMono (l₁ := m) (l₂ := m + 1) (by omega) hm (by omega)
      omega
  have hne := hS.invI2.bfsLevel_nonempty
  have hlast := hS.invI2.bfsLevel_last
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
  have hlast_eq : S.bfsLevel[S.bfsLevel.length - 1] = S.bfsRevInt.length - 1 :=
    Option.some.inj hlast
  have hrev_pos : 0 < S.bfsRevInt.length := by
    cases h : S.bfsRevInt with
    | nil => have := hS.bfsRevInt_zero; simp [h] at this
    | cons _ _ => simp
  have := hle (S.bfsLevel.length - 1) (by omega)
  omega

/-- Every vertex `q` in the subtree rooted at `y` has level `≥ ly` (and `= ly` iff `q = y`). -/
theorem InSubtree.level_ge {G : Digraph V} {r y q : V} {S : BFSState V} {ly : ℕ}
    (hS : ValidBFSState G r S) (hly : S.level y = some ly) (hq : InSubtree S y q) :
    ∃ dq, S.level q = some dq ∧ ly ≤ dq ∧ (dq = ly ↔ q = y) := by
  induction hq with
  | refl => exact ⟨ly, hly, le_rfl, by simp⟩
  | @tail a b _ hab ih =>
    rcases ih with ⟨da, hla, hge, _⟩
    have hpb : S.pred b = some a := (BFSState.treeDigraph_adj S a b).mp hab
    rcases (hS.invI1.pred_spec hpb).2 with ⟨d, hda, hdb⟩
    rw [hla] at hda
    have hdeq : da = d := Option.some.inj hda
    subst hdeq
    refine ⟨da + 1, hdb, by omega, ?_⟩
    constructor
    · intro h; omega
    · intro hby; subst hby; rw [hly] at hdb; have := Option.some.inj hdb; omega

/-- If `S.pred y = some x`, no vertex in `InSubtree S y` is equal to the root `r` (nor to `x`). -/
theorem InSubtree.ne_root_and_parent {G : Digraph V} {r x y q : V} {S : BFSState V}
    (hS : ValidBFSState G r S) (hpy : S.pred y = some x) (hq : InSubtree S y q) :
    q ≠ r ∧ q ≠ x := by
  rcases (hS.invI1.pred_spec hpy).2 with ⟨lx, hlx, hly⟩
  rcases hq.level_ge hS hly with ⟨dq, hlq, hge, _⟩
  refine ⟨fun hr ↦ ?_, fun hx ↦ ?_⟩
  · subst hr; rw [hS.invI1.level_root] at hlq; have := Option.some.inj hlq; omega
  · subst hx; rw [hlx] at hlq; have := Option.some.inj hlq; omega

/-- Every non-root vertex `q ≠ y` in `InSubtree S y` has its tree parent in `InSubtree S y`. -/
theorem InSubtree.pred_inSubtree {S : BFSState V} {y q p : V}
    (hq : InSubtree S y q) (hne : q ≠ y) (hp : S.pred q = some p) :
    InSubtree S y p := by
  rcases Relation.ReflTransGen.cases_tail hq with rfl | ⟨a, ha, hab⟩
  · exact (hne rfl).elim
  · have hpa : S.pred q = some a := (BFSState.treeDigraph_adj S a q).mp hab
    rw [hp] at hpa
    exact Option.some.inj hpa ▸ ha

/-- Extending `InSubtree S y` by a tree child in `S.succ`. -/
theorem InSubtree.step_succ {G : Digraph V} {r y p q : V} {S : BFSState V}
    (hS : ValidBFSState G r S) (hp : InSubtree S y p) (hq : q ∈ S.succ p) :
    InSubtree S y q :=
  hp.tail ((BFSState.treeDigraph_adj S p q).mpr ((hS.mem_succ_iff p q).mp hq))

/-- In `delEdge G x y`, the root `r` has no outgoing edge into the detached subtree `S_y`.
Consequently, for every `q ∈ S_y` and `z` with `(delEdge G x y).Adj z q`, `z ≠ r`, so
`(S.pred z).isNone ↔ (S.level z).isNone` — justifying Algorithm 2 line 561 (`z ∉ bfs_tree.pred`). -/
theorem not_adj_root_of_inSubtree {G : Digraph V} {r x y q : V} {S : BFSState V}
    (hS : ValidBFSState G r S) (hpy : S.pred y = some x) (hq : InSubtree S y q) :
    ¬ (delEdge G x y).Adj r q := by
  intro hadj
  rcases delEdge_adj.mp hadj with ⟨hG, hne⟩
  rcases (hS.invI1.pred_spec hpy).2 with ⟨lx, hlx, hly⟩
  rcases hq.level_ge hS hly with ⟨dq, hlq, hge, hiff⟩
  have hdq : dist G r q = dq := (hS.level_eq_some_iff_dist q dq).mp hlq
  have hle1 : dist G r q ≤ 1 := by
    have := dist_le_dist_add_one hG (r := r)
    rw [dist_self] at this
    simpa using this
  rw [hdq] at hle1
  have hdq_le1 : dq ≤ 1 := Nat.cast_le.mp hle1
  have hlx0 : lx = 0 := by omega
  have hdq1 : dq = 1 := by omega
  have hqy : q = y := hiff.mp (by omega)
  subst hlx0
  have hx_eq_r : x = r := by
    have hbi := (hS.bfsInt_isSome_iff x).mpr (by rw [hlx]; rfl)
    rcases Option.isSome_iff_exists.mp hbi with ⟨ix, hix⟩
    have hrev := (hS.bfsInt_iff_revInt x ix).mp hix
    have hix_lt : ix < S.bfsRevInt.length := by
      by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hrev; cases hrev
    have hbl0 : S.bfsLevel[0]'(hS.invI2.bfsLevel_nonempty) = 0 := by
      have := hS.invI2.bfsLevel_zero
      rw [List.getElem?_eq_getElem hS.invI2.bfsLevel_nonempty] at this
      exact Option.some.inj this
    have hblk := (hS.invI2.level_block_iff 0 hS.invI2.bfsLevel_nonempty ix hix_lt).mp (by
      have heq : S.bfsRevInt[ix] = x := by
        rw [List.getElem?_eq_getElem hix_lt] at hrev; exact Option.some.inj hrev
      rw [heq]; exact hlx)
    have hix0 : ix = 0 := by omega
    subst hix0
    rw [hS.bfsRevInt_zero] at hrev
    exact (Option.some.inj hrev).symm
  exact hne ⟨hx_eq_r.symm, hqy⟩

/-- Every vertex outside `InSubtree S y` keeps its exact BFS distance in `delEdge G x y`. -/
theorem dist_delEdge_eq_of_not_inSubtree {G : Digraph V} {r x y : V} {S : BFSState V}
    (hS : ValidBFSState G r S) :
    ∀ dv v, ¬ InSubtree S y v → S.level v = some dv →
      dist (delEdge G x y) r v = dv := by
  intro dv
  induction dv with
  | zero =>
    intro v _ hlv
    have hv : v = r := by
      have hbi := (hS.bfsInt_isSome_iff v).mpr (by rw [hlv]; rfl)
      rcases Option.isSome_iff_exists.mp hbi with ⟨iv, hiv⟩
      have hrev := (hS.bfsInt_iff_revInt v iv).mp hiv
      have hiv_lt : iv < S.bfsRevInt.length := by
        by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hrev; cases hrev
      have hbl0 : S.bfsLevel[0]'(hS.invI2.bfsLevel_nonempty) = 0 := by
        have := hS.invI2.bfsLevel_zero
        rw [List.getElem?_eq_getElem hS.invI2.bfsLevel_nonempty] at this
        exact Option.some.inj this
      have hblk := (hS.invI2.level_block_iff 0 hS.invI2.bfsLevel_nonempty iv hiv_lt).mp (by
        have heq : S.bfsRevInt[iv] = v := by
          rw [List.getElem?_eq_getElem hiv_lt] at hrev; exact Option.some.inj hrev
        rw [heq]; exact hlv)
      have hiv0 : iv = 0 := by omega
      subst hiv0
      rw [hS.bfsRevInt_zero] at hrev
      exact (Option.some.inj hrev).symm
    subst hv
    simp [dist_self]
  | succ d ih =>
    intro v hnot hlv
    have hvr : v ≠ r := by
      intro hr; subst hr; rw [hS.invI1.level_root] at hlv; cases hlv
    rcases Option.isSome_iff_exists.mp
      (hS.invI1.pred_isSome_of_ne_root (by rw [hlv]; rfl) hvr) with ⟨p, hp⟩
    rcases hS.invI1.pred_spec hp with ⟨hGpv, d', hlp, hlv'⟩
    rw [hlv] at hlv'
    have hd' : d' = d := by have := Option.some.inj hlv'; omega
    subst d'
    have hv_ne_y : v ≠ y := fun h ↦ hnot (h ▸ Relation.ReflTransGen.refl)
    have hnot_p : ¬ InSubtree S y p := fun hp_in ↦
      hnot (hp_in.tail ((BFSState.treeDigraph_adj S p v).mpr hp))
    have hdp := ih p hnot_p hlp
    have hadj' : (delEdge G x y).Adj p v := delEdge_adj.mpr ⟨hGpv, fun ⟨_, h⟩ ↦ hv_ne_y h⟩
    have hle : dist (delEdge G x y) r v ≤ ((d + 1 : ℕ) : ℕ∞) := by
      have := dist_le_dist_add_one hadj' (r := r)
      rw [hdp] at this
      exact_mod_cast this
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤ dist (delEdge G x y) r v := by
      rw [← (hS.level_eq_some_iff_dist v (d + 1)).mp hlv]
      exact dist_le_delEdge G r x y v
    exact le_antisymm hle hge

/-- Bounded ancestor walk `isTreeDescendant` decides `InSubtree` whenever `fuel` exceeds the depth
of `z`. -/
theorem isTreeDescendant_iff [DecidableEq V] {G : Digraph V} {r x y : V} {S : BFSState V}
    (hS : ValidBFSState G r S) (hpy : S.pred y = some x) :
    ∀ fuel z, (∀ d, S.level z = some d → d ≤ fuel) →
      (isTreeDescendant S y fuel z = true ↔ InSubtree S y z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro z hbound
    rw [isTreeDescendant_zero]
    by_cases hzy : z = y
    · subst hzy; exact ⟨fun _ ↦ .refl, fun _ ↦ by simp⟩
    · simp only [beq_iff_eq, hzy, false_iff]
      intro hin
      rcases (hS.invI1.pred_spec hpy).2 with ⟨lx, _, hly⟩
      rcases hin.level_ge hS hly with ⟨dz, hlz, hge, _⟩
      have := hbound dz hlz
      omega
  | succ fuel ih =>
    intro z hbound
    rw [isTreeDescendant_succ]
    by_cases hzy : z = y
    · subst hzy; exact ⟨fun _ ↦ .refl, fun _ ↦ by simp⟩
    · simp only [beq_iff_eq, hzy, ↓reduceIte]
      cases hp : S.pred z with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        intro hin
        rcases Relation.ReflTransGen.cases_tail hin with rfl | ⟨a, _, hab⟩
        · exact hzy rfl
        · have := (BFSState.treeDigraph_adj S a z).mp hab
          rw [hp] at this; cases this
      | some p =>
        rcases (hS.invI1.pred_spec hp).2 with ⟨dp, hlp, hlz⟩
        have hbp : ∀ d, S.level p = some d → d ≤ fuel := by
          intro d hd
          rw [hlp] at hd
          have := Option.some.inj hd
          have := hbound (dp + 1) hlz
          omega
        rw [ih p hbp]
        constructor
        · intro hinp; exact hinp.tail ((BFSState.treeDigraph_adj S p z).mpr hp)
        · intro hinz; exact hinz.pred_inSubtree hzy hp

/-- Full-budget `isTreeDescendant S y S.bfsRevInt.length z` decides `InSubtree S y z`. -/
theorem isTreeDescendant_spec [DecidableEq V] {G : Digraph V} {r x y : V} {S : BFSState V}
    (hS : ValidBFSState G r S) (hpy : S.pred y = some x) (z : V) :
    isTreeDescendant S y S.bfsRevInt.length z = true ↔ InSubtree S y z :=
  isTreeDescendant_iff hS hpy S.bfsRevInt.length z fun d hd ↦ by
    have h1 := hS.invI2.level_lt_length hd
    have h2 := bfsLevel_length_le_revInt_length hS
    omega

/-- Core invariant maintained throughout Stage 1 (`decPreScanLoop`). -/
structure PreScanCore (G : Digraph V) (r x y : V) (adjPred : V → List V) (S₀ : BFSState V)
    (st : DecPreScanState V) : Prop where
  /-- Visited subtree vertices are distinct. -/
  visited_nodup : st.work.preScanVertices.Nodup
  /-- Every visited vertex belongs to the detached subtree `S_y`. -/
  visited_sub : ∀ q ∈ st.work.preScanVertices, InSubtree S₀ y q
  /-- `preScanVisited` counts `preScanVertices`. -/
  visited_len : st.work.preScanVisited = st.work.preScanVertices.length
  /-- `preScanEdges` equals the sum of predecessor list lengths over visited vertices. -/
  edges_eq : st.work.preScanEdges = (st.work.preScanVertices.map fun q ↦ (adjPred q).length).sum
  /-- `monitor` and `unreachable` are disjoint. -/
  mon_unreach_disj : ∀ v, ¬ (st.monitor v = true ∧ st.unreachable v = true)
  /-- `monitor ∪ unreachable` equals the visited set. -/
  mon_or_unreach_iff : ∀ v,
    (st.monitor v = true ∨ st.unreachable v = true) ↔ v ∈ st.work.preScanVertices
  /-- Every `monitor` vertex is reachable from `r` in `delEdge G x y`. -/
  mon_reach : ∀ v, st.monitor v = true → Relation.ReflTransGen (delEdge G x y).Adj r v
  /-- `unreachord` has no duplicates. -/
  unreachord_nodup : st.unreachord.Nodup
  /-- `unreachord` enumerates `unreachable`. -/
  unreachord_iff : ∀ v, v ∈ st.unreachord ↔ st.unreachable v = true
  /-- `addLevel` records exact candidate edges from `S₀`-reachable non-self predecessors. -/
  addLevel_iff : ∀ z q, InMapBucket st.addLevel z q ↔
    (q ∈ st.work.preScanVertices ∧ (delEdge G x y).Adj z q ∧ (S₀.level z).isSome ∧ z ≠ q)
  /-- Stage 2/3 counters are untouched during Stage 1. -/
  stage23_zero :
    st.work.sweepParentsVisited = 0 ∧ st.work.sweepEmitted = 0 ∧ st.work.cleanupRemoved = 0

/-- Helper characterizing the inner edge-scan fold `(zs).foldl (decPreScanEdge S₀ y q) st0`. -/
private theorem decPreScanEdge_foldl [DecidableEq V] {G : Digraph V} {r x y q : V}
    {S₀ : BFSState V} (hS₀ : ValidBFSState G r S₀) (hpy : S₀.pred y = some x)
    (hq_sub : InSubtree S₀ y q) :
    ∀ (zs : List V) (st : DecPreScanState V),
      (∀ z ∈ zs, (delEdge G x y).Adj z q) →
      let st' := zs.foldl (decPreScanEdge S₀ y q) st
      st'.work.preScanVertices = st.work.preScanVertices ∧
      st'.work.preScanVisited = st.work.preScanVisited ∧
      st'.work.preScanEdges = st.work.preScanEdges + zs.length ∧
      st'.work.sweepParentsVisited = st.work.sweepParentsVisited ∧
      st'.work.sweepEmitted = st.work.sweepEmitted ∧
      st'.work.cleanupRemoved = st.work.cleanupRemoved ∧
      st'.unreachable = st.unreachable ∧
      st'.unreachord = st.unreachord ∧
      (∀ v, v ≠ q → st'.monitor v = st.monitor v) ∧
      (st'.monitor q = true ↔
        st.monitor q = true ∨
        ∃ z ∈ zs, z ≠ q ∧ (S₀.level z).isSome ∧
          (¬ InSubtree S₀ y z ∨ (st.monitor z = true ∧ st.unreachable z = false))) ∧
      (∀ z v, InMapBucket st'.addLevel z v ↔
        InMapBucket st.addLevel z v ∨
        (v = q ∧ z ∈ zs ∧ z ≠ q ∧ (S₀.level z).isSome)) := by
  intro zs
  induction zs with
  | nil =>
    intro st _
    simp [List.foldl]
  | cons z₀ zs ih =>
    intro st hzs
    have hz₀_adj : (delEdge G x y).Adj z₀ q := hzs z₀ (by simp)
    have hz₀_ne_r : z₀ ≠ r := fun h ↦ not_adj_root_of_inSubtree hS₀ hpy hq_sub (h ▸ hz₀_adj)
    have hpred_iff_lvl : (S₀.pred z₀).isNone = !(S₀.level z₀).isSome := by
      cases hl : S₀.level z₀ with
      | none =>
        cases hp : S₀.pred z₀ with
        | none => rfl
        | some p =>
          rcases (hS₀.invI1.pred_spec hp).2 with ⟨_, _, hlv⟩
          rw [hl] at hlv; cases hlv
      | some d =>
        have hps := hS₀.invI1.pred_isSome_of_ne_root (by rw [hl]; rfl) hz₀_ne_r
        cases hp : S₀.pred z₀ <;> simp_all
    let st1 := decPreScanEdge S₀ y q st z₀
    have hst1_fields :
        st1.work.preScanVertices = st.work.preScanVertices ∧
        st1.work.preScanVisited = st.work.preScanVisited ∧
        st1.work.preScanEdges = st.work.preScanEdges + 1 ∧
        st1.work.sweepParentsVisited = st.work.sweepParentsVisited ∧
        st1.work.sweepEmitted = st.work.sweepEmitted ∧
        st1.work.cleanupRemoved = st.work.cleanupRemoved ∧
        st1.unreachable = st.unreachable ∧
        st1.unreachord = st.unreachord ∧
        (∀ v, v ≠ q → st1.monitor v = st.monitor v) := by
      by_cases hskip : (z₀ == q || (S₀.pred z₀).isNone) = true
      · rw [show st1 = _ from decPreScanEdge_of_skip S₀ y q st z₀ hskip]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
      · have hskip_f : (z₀ == q || (S₀.pred z₀).isNone) = false := Bool.eq_false_iff.mpr hskip
        rw [show st1 = _ from decPreScanEdge_of_noskip S₀ y q st z₀ hskip_f]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun v hv ↦ ?_⟩
        split_ifs <;> simp [hv]
    have hst1_mon_q : st1.monitor q = true ↔
        st.monitor q = true ∨
        (z₀ ≠ q ∧ (S₀.level z₀).isSome ∧
          (¬ InSubtree S₀ y z₀ ∨ (st.monitor z₀ = true ∧ st.unreachable z₀ = false))) := by
      by_cases hskip : (z₀ == q || (S₀.pred z₀).isNone) = true
      · rw [show st1 = _ from decPreScanEdge_of_skip S₀ y q st z₀ hskip]
        simp only [iff_self_or]
        intro ⟨hne, hls, _⟩
        rw [Bool.or_eq_true, beq_iff_eq, hpred_iff_lvl] at hskip
        rcases hskip with rfl | hnone
        · exact (hne rfl).elim
        · rw [hls] at hnone; cases hnone
      · have hskip_f : (z₀ == q || (S₀.pred z₀).isNone) = false := Bool.eq_false_iff.mpr hskip
        have hne : z₀ ≠ q := by
          intro h; subst h; simp at hskip_f
        have hls : (S₀.level z₀).isSome = true := by
          have : (S₀.pred z₀).isNone = false := by
            cases h : (S₀.pred z₀).isNone <;> simp_all
          rw [hpred_iff_lvl] at this
          cases h2 : (S₀.level z₀).isSome <;> simp_all
        rw [show st1 = _ from decPreScanEdge_of_noskip S₀ y q st z₀ hskip_f]
        dsimp only
        split_ifs with hcond
        · simp only [beq_self_eq_true, ↓reduceIte, true_iff]
          right
          refine ⟨hne, hls, ?_⟩
          rw [Bool.or_eq_true] at hcond
          rcases hcond with hnd | hm
          · left
            intro hin
            have := (isTreeDescendant_spec hS₀ hpy z₀).mpr hin
            simp [this] at hnd
          · right
            rw [Bool.and_eq_true] at hm
            exact ⟨hm.1, by cases h : st.unreachable z₀ <;> simp_all⟩
        · simp only [iff_self_or]
          rintro ⟨_, _, hdisj⟩
          exfalso; apply hcond
          rw [Bool.or_eq_true]
          rcases hdisj with hnot | ⟨hm, hu⟩
          · left
            have hf : isTreeDescendant S₀ y S₀.bfsRevInt.length z₀ = false :=
              Bool.eq_false_iff.mpr fun ht ↦ hnot ((isTreeDescendant_spec hS₀ hpy z₀).mp ht)
            simp [hf]
          · right; simp [hm, hu]
    have hst1_add : ∀ z v, InMapBucket st1.addLevel z v ↔
        InMapBucket st.addLevel z v ∨ (v = q ∧ z = z₀ ∧ z ≠ q ∧ (S₀.level z).isSome) := by
      intro z v
      by_cases hskip : (z₀ == q || (S₀.pred z₀).isNone) = true
      · rw [show st1 = _ from decPreScanEdge_of_skip S₀ y q st z₀ hskip]
        simp only [iff_self_or]
        rintro ⟨rfl, rfl, hne, hls⟩
        rw [Bool.or_eq_true, beq_iff_eq, hpred_iff_lvl] at hskip
        rcases hskip with rfl | hnone
        · exact (hne rfl).elim
        · rw [hls] at hnone; cases hnone
      · have hskip_f : (z₀ == q || (S₀.pred z₀).isNone) = false := Bool.eq_false_iff.mpr hskip
        have hne : z₀ ≠ q := fun h ↦ by subst h; simp at hskip_f
        have hls : (S₀.level z₀).isSome = true := by
          have : (S₀.pred z₀).isNone = false := by
            cases h : (S₀.pred z₀).isNone <;> simp_all
          rw [hpred_iff_lvl] at this
          cases h2 : (S₀.level z₀).isSome <;> simp_all
        rw [show st1 = _ from decPreScanEdge_of_noskip S₀ y q st z₀ hskip_f]
        dsimp only
        rw [inMapBucket_push]
        constructor
        · rintro (hmem | ⟨rfl, rfl⟩)
          · exact Or.inl hmem
          · exact Or.inr ⟨rfl, rfl, hne, hls⟩
        · rintro (hmem | ⟨rfl, rfl, _, _⟩)
          · exact Or.inl hmem
          · exact Or.inr ⟨rfl, rfl⟩
    rcases ih st1 (fun z hz ↦ hzs z (List.mem_cons_of_mem z₀ hz)) with
      ⟨hv, hvl, hed, hsp, hse, hcl, hun, huo, hmon_ne, hmon_q, hadd⟩
    simp only [List.foldl_cons]
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨hv.trans hst1_fields.1, hvl.trans hst1_fields.2.1,
      by change (List.foldl (decPreScanEdge S₀ y q) st1 zs).work.preScanEdges = _
         rw [hed, hst1_fields.2.2.1]; simp; omega,
      hsp.trans hst1_fields.2.2.2.1, hse.trans hst1_fields.2.2.2.2.1,
      hcl.trans hst1_fields.2.2.2.2.2.1, hun.trans hst1_fields.2.2.2.2.2.2.1,
      huo.trans hst1_fields.2.2.2.2.2.2.2.1,
      fun v hvq ↦ (hmon_ne v hvq).trans (hst1_fields.2.2.2.2.2.2.2.2 v hvq), ?_, ?_⟩
    · change (List.foldl (decPreScanEdge S₀ y q) st1 zs).monitor q = true ↔ _
      rw [hmon_q, hst1_mon_q]
      constructor
      · rintro ((hm | h0) | ⟨z, hz, hzq, hzl, hdisj⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨z₀, List.mem_cons_self, h0⟩
        · rw [hst1_fields.2.2.2.2.2.2.2.2 z hzq, hst1_fields.2.2.2.2.2.2.1] at hdisj
          exact Or.inr ⟨z, List.mem_cons_of_mem z₀ hz, hzq, hzl, hdisj⟩
      · rintro (hm | ⟨z, hz, hzq, hzl, hdisj⟩)
        · exact Or.inl (Or.inl hm)
        · rcases List.mem_cons.mp hz with rfl | hzt
          · exact Or.inl (Or.inr ⟨hzq, hzl, hdisj⟩)
          · right
            refine ⟨z, hzt, hzq, hzl, ?_⟩
            rwa [hst1_fields.2.2.2.2.2.2.2.2 z hzq, hst1_fields.2.2.2.2.2.2.1]
    · intro z v
      change InMapBucket (List.foldl (decPreScanEdge S₀ y q) st1 zs).addLevel z v ↔ _
      rw [hadd, hst1_add]
      constructor
      · rintro ((h | ⟨rfl, rfl, hne, hls⟩) | ⟨rfl, hz, hne, hls⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, List.mem_cons_self, hne, hls⟩
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem z₀ hz, hne, hls⟩
      · rintro (h | ⟨rfl, hz, hne, hls⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hz with rfl | hzt
          · exact Or.inl (Or.inr ⟨rfl, rfl, hne, hls⟩)
          · exact Or.inr ⟨rfl, hzt, hne, hls⟩

/-- Processing one detached-subtree vertex `q` preserves `PreScanCore` and appends `q` to
`preScanVertices`. -/
private theorem decPreScanVertex_preserves [DecidableEq V] {G : Digraph V} {r x y node q : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} {st : DecPreScanState V}
    (hS₀ : ValidBFSState G r S₀) (hpy : S₀.pred y = some x)
    (hC : PreScanCore G r x y A.adjPred S₀ st)
    (hq_sub : InSubtree S₀ y q) (hq_new : q ∉ st.work.preScanVertices)
    (hpred : S₀.pred q = some node) :
    let st' := decPreScanVertex A.adjPred S₀ y node q st
    PreScanCore G r x y A.adjPred S₀ st' ∧
    st'.work.preScanVertices = st.work.preScanVertices ++ [q] := by
  let st0 : DecPreScanState V :=
    { st with
      work :=
        { st.work with
          preScanVisited := st.work.preScanVisited + 1
          preScanVertices := st.work.preScanVertices ++ [q] } }
  let st1 := (A.adjPred q).foldl (decPreScanEdge S₀ y q) st0
  rcases decPreScanEdge_foldl hS₀ hpy hq_sub (A.adjPred q) st0
    (fun z hz ↦ (A.mem_pred_iff z q).mp hz) with
    ⟨hv1, hvl1, hed1, hsp1, hse1, hcl1, hun1, huo1, hmon1_ne, hmon1_q, hadd1⟩
  have hq_mon0 : st.monitor q = false := Bool.eq_false_iff.mpr fun hm ↦
    hq_new ((hC.mon_or_unreach_iff q).mp (Or.inl hm))
  have hq_unr0 : st.unreachable q = false := Bool.eq_false_iff.mpr fun hu ↦
    hq_new ((hC.mon_or_unreach_iff q).mp (Or.inr hu))
  have hmon1_q_iff : st1.monitor q = true ↔
      ∃ z ∈ A.adjPred q, z ≠ q ∧ (S₀.level z).isSome ∧
        (¬ InSubtree S₀ y z ∨ (st.monitor z = true ∧ st.unreachable z = false)) := by
    rw [hmon1_q]; change st.monitor q = true ∨ _ ↔ _; rw [hq_mon0]; simp [st0]
  have hnode_ne_q : node ≠ q := by
    intro h; subst h
    rcases (hS₀.invI1.pred_spec hpred).2 with ⟨d, h1, h2⟩
    rw [h1] at h2; have := Option.some.inj h2; omega
  have hmon1_node : st1.monitor node = st.monitor node := hmon1_ne node hnode_ne_q
  -- Key property: if `node ∈ monitor`, then `(node, q) ∈ delEdge G x y` puts `q ∈ monitor`!
  have hmon_of_node : st1.monitor node = true → st1.monitor q = true := by
    intro hmn
    rw [hmon1_node] at hmn
    have hnode_vis : node ∈ st.work.preScanVertices := (hC.mon_or_unreach_iff node).mp (Or.inl hmn)
    have hnode_sub : InSubtree S₀ y node := hC.visited_sub node hnode_vis
    have hnode_ne_x : node ≠ x := (hnode_sub.ne_root_and_parent hS₀ hpy).2
    have hG_nq : G.Adj node q := (hS₀.invI1.pred_spec hpred).1
    have hG'_nq : (delEdge G x y).Adj node q := delEdge_adj.mpr ⟨hG_nq, fun ⟨h1, _⟩ ↦ hnode_ne_x h1⟩
    have hnode_mem : node ∈ A.adjPred q := (A.mem_pred_iff node q).mpr hG'_nq
    have hnode_lvl : (S₀.level node).isSome = true := by
      rcases (hS₀.invI1.pred_spec hpred).2 with ⟨d, hln, _⟩; rw [hln]; rfl
    have hnode_unr : st.unreachable node = false :=
      Bool.eq_false_iff.mpr fun hu ↦ hC.mon_unreach_disj node ⟨hmn, hu⟩
    exact hmon1_q_iff.mpr ⟨node, hnode_mem, hnode_ne_q, hnode_lvl, Or.inr ⟨hmn, hnode_unr⟩⟩
  have hmon1_reach : ∀ v, st1.monitor v = true → Relation.ReflTransGen (delEdge G x y).Adj r v := by
    intro v hmv
    by_cases hvq : v = q
    · subst hvq
      rcases hmon1_q_iff.mp hmv with ⟨z, hz_mem, _, hzl, hdisj⟩
      have hadj : (delEdge G x y).Adj z v := (A.mem_pred_iff z v).mp hz_mem
      have hz_reach : Relation.ReflTransGen (delEdge G x y).Adj r z := by
        rcases hdisj with hnot | ⟨hmz, _⟩
        · rcases Option.isSome_iff_exists.mp hzl with ⟨dz, hdz⟩
          exact dist_ne_top_iff.mp (by
            rw [dist_delEdge_eq_of_not_inSubtree hS₀ dz z hnot hdz]
            exact ENat.natCast_ne_top dz)
        · exact hC.mon_reach z hmz
      exact hz_reach.tail hadj
    · rw [hmon1_ne v hvq] at hmv
      exact hC.mon_reach v hmv
  have hvis1 : st1.work.preScanVertices = st.work.preScanVertices ++ [q] := hv1
  have hvis_nodup : (st.work.preScanVertices ++ [q]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hC.visited_nodup, List.nodup_singleton q, fun a ha b hb hab ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact hq_new (hab ▸ ha)⟩
  have hadd1_iff : ∀ z v, InMapBucket st1.addLevel z v ↔
      (v ∈ st.work.preScanVertices ++ [q] ∧ (delEdge G x y).Adj z v ∧
        (S₀.level z).isSome ∧ z ≠ v) := by
    intro z v
    rw [hadd1]
    change InMapBucket st.addLevel z v ∨ _ ↔ _
    rw [hC.addLevel_iff, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨hv, hadj, hl, hne⟩ | ⟨rfl, hz, hne, hl⟩)
      · exact ⟨Or.inl hv, hadj, hl, hne⟩
      · exact ⟨Or.inr rfl, (A.mem_pred_iff z v).mp hz, hl, hne⟩
    · rintro ⟨hv | rfl, hadj, hl, hne⟩
      · exact Or.inl ⟨hv, hadj, hl, hne⟩
      · exact Or.inr ⟨rfl, (A.mem_pred_iff z v).mpr hadj, hne, hl⟩
  have hun1' : st1.unreachable = st.unreachable := hun1
  have huo1' : st1.unreachord = st.unreachord := huo1
  have hmon1_ne' : ∀ v, v ≠ q → st1.monitor v = st.monitor v := hmon1_ne
  by_cases hcond : (!st1.monitor node && !st1.monitor q) = true
  · rw [decPreScanVertex_of_unreach A.adjPred S₀ y node q st hcond]
    have hq_mon1_f : st1.monitor q = false := by
      cases h : st1.monitor q <;> simp_all
    refine ⟨?_, hvis1⟩
    exact
      { visited_nodup := by change st1.work.preScanVertices.Nodup; rw [hvis1]; exact hvis_nodup
        visited_sub := fun v hv ↦ by
          rw [hvis1, List.mem_append, List.mem_singleton] at hv
          rcases hv with h | rfl
          · exact hC.visited_sub v h
          · exact hq_sub
        visited_len := by
          rw [hvis1, hvl1]; change st.work.preScanVisited + 1 = _; simp [hC.visited_len]
        edges_eq := by
          rw [hvis1, hed1]; change st.work.preScanEdges + (A.adjPred q).length = _
          simp [hC.edges_eq]
        mon_unreach_disj := fun v ⟨hm, hu⟩ ↦ by
          by_cases hvq : v = q
          · subst hvq; rw [hq_mon1_f] at hm; cases hm
          · simp only [beq_iff_eq, hvq, ↓reduceIte] at hu
            rw [hun1'] at hu
            rw [hmon1_ne' v hvq] at hm
            exact hC.mon_unreach_disj v ⟨hm, hu⟩
        mon_or_unreach_iff := fun v ↦ by
          rw [hvis1, List.mem_append, List.mem_singleton]
          by_cases hvq : v = q
          · subst hvq; simp
          · simp only [beq_iff_eq, hvq, ↓reduceIte, or_false]
            rw [hmon1_ne' v hvq, hun1']
            exact hC.mon_or_unreach_iff v
        mon_reach := hmon1_reach
        unreachord_nodup := by
          rw [huo1', List.nodup_append]
          refine ⟨hC.unreachord_nodup, List.nodup_singleton q, fun a ha b hb hab ↦ ?_⟩
          simp only [List.mem_singleton] at hb; subst hb; subst hab
          have := (hC.unreachord_iff a).mp ha
          rw [hq_unr0] at this; cases this
        unreachord_iff := fun v ↦ by
          rw [huo1', List.mem_append, List.mem_singleton]
          by_cases hvq : v = q
          · subst hvq; simp
          · simp only [hvq, or_false, beq_iff_eq, ↓reduceIte]
            rw [hun1']
            exact hC.unreachord_iff v
        addLevel_iff := fun z v ↦ by rw [hvis1]; exact hadd1_iff z v
        stage23_zero := ⟨hsp1.trans hC.stage23_zero.1, hse1.trans hC.stage23_zero.2.1,
          hcl1.trans hC.stage23_zero.2.2⟩ }
  · have hcond_f : (!st1.monitor node && !st1.monitor q) = false := Bool.eq_false_iff.mpr hcond
    rw [decPreScanVertex_of_monitor A.adjPred S₀ y node q st hcond_f]
    change PreScanCore G r x y A.adjPred S₀ st1 ∧
      st1.work.preScanVertices = st.work.preScanVertices ++ [q]
    have hq_mon1_t : st1.monitor q = true := by
      cases hq1 : st1.monitor q with
      | true => rfl
      | false =>
        exfalso
        cases hn1 : st1.monitor node with
        | true => have := hmon_of_node hn1; rw [hq1] at this; cases this
        | false => exact hcond (by simp [hn1, hq1])
    refine ⟨?_, hvis1⟩
    exact
      { visited_nodup := by rw [hvis1]; exact hvis_nodup
        visited_sub := fun v hv ↦ by
          rw [hvis1, List.mem_append, List.mem_singleton] at hv
          rcases hv with h | rfl
          · exact hC.visited_sub v h
          · exact hq_sub
        visited_len := by
          rw [hvis1, hvl1]; change st.work.preScanVisited + 1 = _; simp [hC.visited_len]
        edges_eq := by
          rw [hvis1, hed1]; change st.work.preScanEdges + (A.adjPred q).length = _
          simp [hC.edges_eq]
        mon_unreach_disj := fun v ⟨hm, hu⟩ ↦ by
          rw [hun1'] at hu
          by_cases hvq : v = q
          · subst hvq; rw [hq_unr0] at hu; cases hu
          · rw [hmon1_ne' v hvq] at hm
            exact hC.mon_unreach_disj v ⟨hm, hu⟩
        mon_or_unreach_iff := fun v ↦ by
          rw [hvis1, List.mem_append, List.mem_singleton]
          by_cases hvq : v = q
          · subst hvq; simp [hq_mon1_t]
          · simp only [hvq, or_false]
            rw [hmon1_ne' v hvq, hun1']
            exact hC.mon_or_unreach_iff v
        mon_reach := hmon1_reach
        unreachord_nodup := huo1' ▸ hC.unreachord_nodup
        unreachord_iff := fun v ↦ by rw [huo1', hun1']; exact hC.unreachord_iff v
        addLevel_iff := fun z v ↦ by rw [hvis1]; exact hadd1_iff z v
        stage23_zero := ⟨hsp1.trans hC.stage23_zero.1, hse1.trans hC.stage23_zero.2.1,
          hcl1.trans hC.stage23_zero.2.2⟩ }

/-- Inner fold over `qs` inside `decPreScanLevel`. -/
private theorem decPreScanLevel_inner [DecidableEq V] {G : Digraph V} {r x y node : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} (hS₀ : ValidBFSState G r S₀)
    (hpy : S₀.pred y = some x) :
    ∀ (qs : List V) (st : DecPreScanState V) (nextF : List (V × List V)),
      PreScanCore G r x y A.adjPred S₀ st →
      qs.Nodup →
      (∀ q ∈ qs, InSubtree S₀ y q ∧ q ∉ st.work.preScanVertices ∧ S₀.pred q = some node) →
      let res := qs.foldl (fun (acc', nextF') q ↦
        let acc'' := decPreScanVertex A.adjPred S₀ y node q acc'
        let cs := S₀.succ q
        let nextF'' := if cs.isEmpty then nextF' else nextF' ++ [(q, cs)]
        (acc'', nextF'')) (st, nextF)
      PreScanCore G r x y A.adjPred S₀ res.1 ∧
      res.1.work.preScanVertices = st.work.preScanVertices ++ qs ∧
      (res.2.flatMap Prod.snd = nextF.flatMap Prod.snd ++ qs.flatMap S₀.succ) ∧
      (∀ p cs, (p, cs) ∈ res.2 →
        (p, cs) ∈ nextF ∨ (p ∈ qs ∧ cs = S₀.succ p ∧ cs ≠ [])) := by
  intro qs
  induction qs with
  | nil =>
    intro st nextF hC _ _
    exact ⟨hC, by simp, by simp, fun _ _ h ↦ Or.inl h⟩
  | cons q₀ qs ih =>
    intro st nextF hC hnd hqs
    rcases List.nodup_cons.mp hnd with ⟨hq₀_not, hqs_nd⟩
    rcases hqs q₀ List.mem_cons_self with ⟨hq₀_sub, hq₀_new, hq₀_pred⟩
    rcases decPreScanVertex_preserves hS₀ hpy hC hq₀_sub hq₀_new hq₀_pred with ⟨hC1, hvis1⟩
    let st1 := decPreScanVertex A.adjPred S₀ y node q₀ st
    let nextF1 := if (S₀.succ q₀).isEmpty then nextF else nextF ++ [(q₀, S₀.succ q₀)]
    have hqs1 : ∀ q ∈ qs, InSubtree S₀ y q ∧ q ∉ st1.work.preScanVertices ∧
        S₀.pred q = some node := by
      intro q hq
      rcases hqs q (List.mem_cons_of_mem q₀ hq) with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [hvis1, List.mem_append, List.mem_singleton]
      rintro (h | rfl)
      · exact h2 h
      · exact hq₀_not hq
    rcases ih st1 nextF1 hC1 hqs_nd hqs1 with ⟨hC2, hvis2, hflat2, hmem2⟩
    simp only [List.foldl_cons]
    refine ⟨hC2, ?_, ?_, ?_⟩
    · exact hvis2.trans (by rw [hvis1, List.append_assoc]; rfl)
    · rw [hflat2]
      dsimp only [nextF1]
      cases hcs : S₀.succ q₀ with
      | nil => simp [hcs]
      | cons c cs' => simp [hcs, List.flatMap_append]
    · intro p cs hmem
      rcases hmem2 p cs hmem with h1 | ⟨hpq, hcs, hne⟩
      · dsimp only [nextF1] at h1
        split_ifs at h1 with hemp
        · exact Or.inl h1
        · rw [List.mem_append, List.mem_singleton] at h1
          rcases h1 with h1 | hpair
          · exact Or.inl h1
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact Or.inr ⟨List.mem_cons_self, rfl, by
              cases h : S₀.succ p with
              | nil => simp [h] at hemp
              | cons _ _ => simp⟩
      · exact Or.inr ⟨List.mem_cons_of_mem q₀ hpq, hcs, hne⟩

/-- Outer fold over `frontier` in `decPreScanLevel`. -/
private theorem decPreScanLevel_fold [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} (hS₀ : ValidBFSState G r S₀)
    (hpy : S₀.pred y = some x) :
    ∀ (frontier : List (V × List V)) (st : DecPreScanState V) (nextF : List (V × List V)),
      PreScanCore G r x y A.adjPred S₀ st →
      (frontier.flatMap Prod.snd).Nodup →
      (∀ node qs, (node, qs) ∈ frontier →
        ∀ q ∈ qs, InSubtree S₀ y q ∧ q ∉ st.work.preScanVertices ∧ S₀.pred q = some node) →
      let res := frontier.foldl (fun (acc, nextF') (node, qs) ↦
        qs.foldl (fun (acc', nextF'') q ↦
          let acc''' := decPreScanVertex A.adjPred S₀ y node q acc'
          let cs := S₀.succ q
          let nextF''' := if cs.isEmpty then nextF'' else nextF'' ++ [(q, cs)]
          (acc''', nextF''')) (acc, nextF')) (st, nextF)
      PreScanCore G r x y A.adjPred S₀ res.1 ∧
      res.1.work.preScanVertices = st.work.preScanVertices ++ frontier.flatMap Prod.snd ∧
      res.2.flatMap Prod.snd = nextF.flatMap Prod.snd ++
        (frontier.flatMap Prod.snd).flatMap S₀.succ ∧
      (∀ p cs, (p, cs) ∈ res.2 →
        (p, cs) ∈ nextF ∨ (p ∈ frontier.flatMap Prod.snd ∧ cs = S₀.succ p ∧ cs ≠ [])) := by
  intro frontier
  induction frontier with
  | nil =>
    intro st nextF hC _ _
    exact ⟨hC, by simp, by simp, fun _ _ h ↦ Or.inl h⟩
  | cons hd tl ih =>
    rcases hd with ⟨node, qs⟩
    intro st nextF hC hnd hfr
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hqs_nd, htl_nd, hdisj⟩
    rcases decPreScanLevel_inner hS₀ hpy qs st nextF hC hqs_nd
      (hfr node qs List.mem_cons_self) with ⟨hC1, hvis1, hflat1, hmem1⟩
    let res1 := qs.foldl (fun (acc', nextF'') q ↦
      let acc''' := decPreScanVertex A.adjPred S₀ y node q acc'
      let cs := S₀.succ q
      let nextF''' := if cs.isEmpty then nextF'' else nextF'' ++ [(q, cs)]
      (acc''', nextF''')) (st, nextF)
    have htl_fr : ∀ node' qs', (node', qs') ∈ tl →
        ∀ q ∈ qs', InSubtree S₀ y q ∧ q ∉ res1.1.work.preScanVertices ∧ S₀.pred q = some node' := by
      intro node' qs' hmem q hq
      rcases hfr node' qs' (List.mem_cons_of_mem _ hmem) q hq with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [hvis1, List.mem_append]
      rintro (hv | hq_in_qs)
      · exact h2 hv
      · exact hdisj q hq_in_qs q (List.mem_flatMap.mpr ⟨(node', qs'), hmem, hq⟩) rfl
    rcases ih res1.1 res1.2 hC1 htl_nd htl_fr with ⟨hC2, hvis2, hflat2, hmem2⟩
    simp only [List.foldl_cons]
    refine ⟨hC2, ?_, ?_, ?_⟩
    · exact hvis2.trans (by rw [hvis1, List.append_assoc, List.flatMap_cons])
    · exact hflat2.trans (by rw [hflat1, List.append_assoc, List.flatMap_cons, List.flatMap_append])
    · intro p cs hmem
      rcases hmem2 p cs hmem with h1 | ⟨hp, hcs, hne⟩
      · rcases hmem1 p cs h1 with h0 | ⟨hp0, hcs0, hne0⟩
        · exact Or.inl h0
        · exact Or.inr ⟨List.mem_append_left _ hp0, hcs0, hne0⟩
      · exact Or.inr ⟨List.mem_append_right _ hp, hcs, hne⟩

/-- Layer invariant for `decPreScanLoop` at depth `d ≥ lx + 1`: visited vertices are precisely
`InSubtree` at level `< d`, and `frontier` enumerates `InSubtree` at level `= d`. -/
private theorem decPreScanLoop_inv [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} {lx : ℕ} (hS₀ : ValidBFSState G r S₀)
    (hpy : S₀.pred y = some x) (hlx : S₀.level x = some lx) :
    ∀ (fuel d : ℕ) (frontier : List (V × List V)) (st : DecPreScanState V),
      lx + 1 ≤ d →
      PreScanCore G r x y A.adjPred S₀ st →
      (∀ q, q ∈ st.work.preScanVertices ↔ InSubtree S₀ y q ∧ ∃ dq < d, S₀.level q = some dq) →
      (frontier.flatMap Prod.snd).Nodup →
      (∀ q, q ∈ frontier.flatMap Prod.snd ↔ InSubtree S₀ y q ∧ S₀.level q = some d) →
      (∀ node qs, (node, qs) ∈ frontier → qs ≠ [] ∧ ∀ q ∈ qs, S₀.pred q = some node) →
      S₀.bfsLevel.length - d + 1 ≤ fuel →
      let res := decPreScanLoop A.adjPred S₀ y fuel frontier st
      PreScanCore G r x y A.adjPred S₀ res ∧
      (∀ q, q ∈ res.work.preScanVertices ↔ InSubtree S₀ y q) := by
  intro fuel
  have hly : S₀.level y = some (lx + 1) := by
    rcases (hS₀.invI1.pred_spec hpy).2 with ⟨d', h1, h2⟩
    rw [hlx] at h1; exact Option.some.inj h1 ▸ h2
  induction fuel with
  | zero =>
    intro d _ _ _ _ _ _ _ _ hfuel
    omega
  | succ fuel ih =>
    intro d frontier st hd_ge hC hvis_iff hfr_nd hfr_iff hfr_pred hfuel
    rw [decPreScanLoop_succ]
    by_cases hemp : frontier.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hfr_nil : frontier = [] := List.isEmpty_iff.mp hemp
      refine ⟨hC, fun q ↦ ?_⟩
      constructor
      · exact hC.visited_sub q
      · intro hq_sub
        rcases hq_sub.level_ge hS₀ hly with ⟨dq, hlq, _, _⟩
        apply (hvis_iff q).mpr
        refine ⟨hq_sub, dq, ?_, hlq⟩
        by_contra hge
        have hle : d ≤ dq := Nat.le_of_not_lt hge
        have hex_d : ∀ k (w : V), InSubtree S₀ y w → S₀.level w = some (d + k) →
            ∃ u, InSubtree S₀ y u ∧ S₀.level u = some d := by
          intro k
          induction k with
          | zero => intro w hw hlw; exact ⟨w, hw, by simpa using hlw⟩
          | succ k' ihk =>
            intro w hw hlw
            have hwy : w ≠ y := by
              intro h; subst h; rw [hly] at hlw; have := Option.some.inj hlw; omega
            have hwr : w ≠ r := (hw.ne_root_and_parent hS₀ hpy).1
            rcases Option.isSome_iff_exists.mp
              (hS₀.invI1.pred_isSome_of_ne_root (by rw [hlw]; rfl) hwr) with ⟨p, hp⟩
            rcases (hS₀.invI1.pred_spec hp).2 with ⟨dp, hlp, hlw'⟩
            rw [hlw] at hlw'
            have hdp : dp = d + k' := by have := Option.some.inj hlw'; omega
            exact ihk p (hw.pred_inSubtree hwy hp) (hdp ▸ hlp)
        rcases hex_d (dq - d) q hq_sub (by rwa [Nat.add_sub_cancel' hle]) with ⟨u, hu_sub, hlu⟩
        have hu_mem := (hfr_iff u).mpr ⟨hu_sub, hlu⟩
        simp [hfr_nil] at hu_mem
    · have hemp_f : frontier.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
      have hd_lt : d < S₀.bfsLevel.length := by
        cases hf : frontier with
        | nil => simp [hf] at hemp_f
        | cons hd tl =>
          rcases hd with ⟨node, qs⟩
          rcases hfr_pred node qs (by simp [hf]) with ⟨hqs_ne, _⟩
          rcases List.exists_cons_of_ne_nil hqs_ne with ⟨q₀, qs', hqeq⟩
          have hq₀_in : q₀ ∈ frontier.flatMap Prod.snd :=
            List.mem_flatMap.mpr ⟨(node, qs), by simp [hf], by simp [hqeq]⟩
          exact hS₀.invI2.level_lt_length ((hfr_iff q₀).mp hq₀_in).2
      have hfr_for_fold : ∀ node qs, (node, qs) ∈ frontier →
          ∀ q ∈ qs, InSubtree S₀ y q ∧ q ∉ st.work.preScanVertices ∧ S₀.pred q = some node := by
        intro node qs hmem q hq
        have hq_flat : q ∈ frontier.flatMap Prod.snd := List.mem_flatMap.mpr ⟨(node, qs), hmem, hq⟩
        rcases (hfr_iff q).mp hq_flat with ⟨hq_sub, hlq⟩
        refine ⟨hq_sub, fun hvis ↦ ?_, (hfr_pred node qs hmem).2 q hq⟩
        rcases ((hvis_iff q).mp hvis).2 with ⟨dq, hdq_lt, hlq'⟩
        rw [hlq] at hlq'; have := Option.some.inj hlq'; omega
      rcases decPreScanLevel_fold hS₀ hpy frontier st [] hC hfr_nd hfr_for_fold with
        ⟨hC1, hvis1, hflat1, hmem1⟩
      set res1 := decPreScanLevel A.adjPred S₀ y frontier st
      have hres1_eq : res1 = frontier.foldl (fun (acc, nextF') (node, qs) ↦
          qs.foldl (fun (acc', nextF'') q ↦
            let acc''' := decPreScanVertex A.adjPred S₀ y node q acc'
            let cs := S₀.succ q
            let nextF''' := if cs.isEmpty then nextF'' else nextF'' ++ [(q, cs)]
            (acc''', nextF''')) (acc, nextF')) (st, []) := rfl
      rw [← hres1_eq] at hC1 hvis1 hflat1 hmem1
      have hvis1_iff : ∀ q, q ∈ res1.1.work.preScanVertices ↔
          InSubtree S₀ y q ∧ ∃ dq < d + 1, S₀.level q = some dq := by
        intro q
        rw [hvis1, List.mem_append, hvis_iff, hfr_iff]
        constructor
        · rintro (⟨h1, dq, hdq, hlq⟩ | ⟨h1, hlq⟩)
          · exact ⟨h1, dq, by omega, hlq⟩
          · exact ⟨h1, d, by omega, hlq⟩
        · rintro ⟨h1, dq, hdq, hlq⟩
          by_cases hlt : dq < d
          · exact Or.inl ⟨h1, dq, hlt, hlq⟩
          · have : dq = d := by omega
            subst this; exact Or.inr ⟨h1, hlq⟩
      have hflat1' : res1.2.flatMap Prod.snd = (frontier.flatMap Prod.snd).flatMap S₀.succ := by
        simpa using hflat1
      have hnext_nd : (res1.2.flatMap Prod.snd).Nodup := by
        rw [hflat1', List.nodup_flatMap]
        refine ⟨fun p _ ↦ hS₀.succ_nodup p, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ hfr_nd
        intro a b _ _ hne z hza hzb
        have h1 := (hS₀.mem_succ_iff a z).mp hza
        have h2 := (hS₀.mem_succ_iff b z).mp hzb
        rw [h1] at h2
        exact hne (Option.some.inj h2)
      have hnext_iff : ∀ q, q ∈ res1.2.flatMap Prod.snd ↔
          InSubtree S₀ y q ∧ S₀.level q = some (d + 1) := by
        intro q
        rw [hflat1', List.mem_flatMap]
        constructor
        · rintro ⟨p, hp, hqp⟩
          rcases (hfr_iff p).mp hp with ⟨hp_sub, hlp⟩
          have hpred_q := (hS₀.mem_succ_iff p q).mp hqp
          rcases (hS₀.invI1.pred_spec hpred_q).2 with ⟨dp, hlp', hlq⟩
          rw [hlp] at hlp'
          have hdp : dp = d := (Option.some.inj hlp').symm
          exact ⟨hp_sub.step_succ hS₀ hqp, hdp ▸ hlq⟩
        · rintro ⟨hq_sub, hlq⟩
          have hqy : q ≠ y := by
            intro h; subst h; rw [hly] at hlq; have := Option.some.inj hlq; omega
          have hqr : q ≠ r := (hq_sub.ne_root_and_parent hS₀ hpy).1
          rcases Option.isSome_iff_exists.mp
            (hS₀.invI1.pred_isSome_of_ne_root (by rw [hlq]; rfl) hqr) with ⟨p, hp⟩
          rcases (hS₀.invI1.pred_spec hp).2 with ⟨dp, hlp, hlq'⟩
          rw [hlq] at hlq'
          have hdp : dp = d := by have := Option.some.inj hlq'; omega
          exact ⟨p, (hfr_iff p).mpr ⟨hq_sub.pred_inSubtree hqy hp, hdp ▸ hlp⟩,
            (hS₀.mem_succ_iff p q).mpr hp⟩
      have hnext_pred : ∀ node qs, (node, qs) ∈ res1.2 →
          qs ≠ [] ∧ ∀ q ∈ qs, S₀.pred q = some node := by
        intro node qs hmem
        rcases hmem1 node qs hmem with hnil | ⟨_, rfl, hne⟩
        · cases hnil
        · exact ⟨hne, fun q hq ↦ (hS₀.mem_succ_iff node q).mp hq⟩
      exact ih (d + 1) res1.2 res1.1 (by omega) hC1 hvis1_iff hnext_nd hnext_iff hnext_pred
        (by omega)

/-- Complete post-condition of Algorithm 2 Stage 1 (`decPreScanLoop`). -/
theorem decPreScanLoop_spec [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (delEdge G x y)} {S₀ : BFSState V} {lx : ℕ}
    (hS₀ : ValidBFSState G r S₀) (hpy : S₀.pred y = some x) (hlx : S₀.level x = some lx) :
    let initPre : DecPreScanState V :=
      { addLevel := IncMap.empty
        monitor := fun _ ↦ false
        unreachable := fun _ ↦ false
        unreachord := []
        work := DecWork.zero }
    let pre := decPreScanLoop A.adjPred S₀ y (S₀.bfsRevInt.length + 1) [(x, [y])] initPre
    PreScanCore G r x y A.adjPred S₀ pre ∧
    (∀ q, q ∈ pre.work.preScanVertices ↔ InSubtree S₀ y q) := by
  have hly : S₀.level y = some (lx + 1) := by
    rcases (hS₀.invI1.pred_spec hpy).2 with ⟨d', h1, h2⟩
    rw [hlx] at h1; exact Option.some.inj h1 ▸ h2
  have hC0 : PreScanCore G r x y A.adjPred S₀
      { addLevel := IncMap.empty
        monitor := fun _ ↦ false
        unreachable := fun _ ↦ false
        unreachord := []
        work := DecWork.zero } :=
    { visited_nodup := List.nodup_nil
      visited_sub := fun _ h ↦ by cases h
      visited_len := rfl
      edges_eq := rfl
      mon_unreach_disj := fun _ h ↦ by cases h.1
      mon_or_unreach_iff := fun _ ↦ by simp
      mon_reach := fun _ h ↦ by cases h
      unreachord_nodup := List.nodup_nil
      unreachord_iff := fun _ ↦ by simp
      addLevel_iff := fun z q ↦ by simp
      stage23_zero := ⟨rfl, rfl, rfl⟩ }
  have hvis0 : ∀ q, q ∈ ([] : List V) ↔ InSubtree S₀ y q ∧ ∃ dq < lx + 1, S₀.level q = some dq := by
    intro q
    simp only [List.not_mem_nil, false_iff, not_and, not_exists]
    intro hsub dq hdq hlq
    rcases hsub.level_ge hS₀ hly with ⟨dq', hlq', hge, _⟩
    rw [hlq] at hlq'; have := Option.some.inj hlq'; omega
  have hfr_iff : ∀ q, q ∈ ([(x, [y])] : List (V × List V)).flatMap Prod.snd ↔
      InSubtree S₀ y q ∧ S₀.level q = some (lx + 1) := by
    intro q
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Relation.ReflTransGen.refl, hly⟩
    · rintro ⟨hsub, hlq⟩
      rcases hsub.level_ge hS₀ hly with ⟨dq, hlq', _, hiff⟩
      rw [hlq] at hlq'
      exact hiff.mp (Option.some.inj hlq').symm
  have hfr_pred : ∀ node qs, (node, qs) ∈ ([(x, [y])] : List (V × List V)) →
      qs ≠ [] ∧ ∀ q ∈ qs, S₀.pred q = some node := by
    intro node qs hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨by simp, fun q hq ↦ by simp only [List.mem_singleton] at hq; exact hq ▸ hpy⟩
  have hlen_le := bfsLevel_length_le_revInt_length hS₀
  exact decPreScanLoop_inv hS₀ hpy hlx (S₀.bfsRevInt.length + 1) (lx + 1) [(x, [y])] _ le_rfl
    hC0 hvis0 (by simp) hfr_iff hfr_pred (by omega)

end PreScan

end

end Papers.arxiv_2604_12370
