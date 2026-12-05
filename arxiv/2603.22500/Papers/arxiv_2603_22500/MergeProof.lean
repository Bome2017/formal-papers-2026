module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.MergeState

import Mathlib.Tactic

/-!
# Invariant Preservation and Termination of the Local-Maximum Dual-Tree Merge

Proves that every transition of `MergeState.mergeStep` preserves `MergeInv`, strictly decreases
the potential `mergeMeasure`, and that `mergeRunFuel` terminates with `MergeInv` and an empty
`readySet` (so all active nodes are leaves and every point of `S₁ ∪ S₂` is placed).

## Main definitions

- `mergeMeasure`: natural-number potential that strictly decreases on every ready-node pop.

## Main results

- `mergeStep_inv`: preservation of `MergeInv` across tree-split, candidate-reblock, and
  candidate-placement transitions.
- `mergeStep_measure_lt`: strict decrease of `mergeMeasure` on every ready-node pop.
- `mergeRunFuel_inv_done`: termination of `mergeRunFuel` with `MergeInv` and `readySet = ∅`.
- `MergeInv.all_placed_of_readySet_empty`: when `readySet = ∅`, every point in `S₁ ∪ S₂` is
  placed and no active candidates or internal tree nodes remain.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Shared corollaries of `MergeInv` -/

/-- If `uid ∈ st.active` has `st.inDeg uid = 0`, no active node has an outgoing edge to `uid`. -/
public theorem MergeInv.not_mem_outEdges_of_inDeg_zero {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} (hact : uid ∈ st.active)
    (hdeg : st.inDeg uid = 0) :
    ∀ u ∈ st.active, uid ∉ st.outEdges u := by
  intro u hu hmem
  have heq := inv.inDeg_eq uid hact
  rw [hdeg] at heq
  have hpos : 0 < (st.active.filter fun w ↦ uid ∈ st.outEdges w).card :=
    Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hmem⟩⟩
  omega

/-- Every active node `v ≠ uid` within conflict distance of a ready node `uid` has strictly lower
priority than `uid` and lies in `st.outEdges uid`. -/
public theorem MergeInv.mem_outEdges_of_ready {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} {und : MergeNode P}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    {v : ℕ} {vnd : MergeNode P} (hv : v ∈ st.active) (hvne : v ≠ uid)
    (hnv : st.nodes v = some vnd) (hdist : dist und.pt vnd.pt ≤ und.rad + vnd.rad) :
    MergeNode.prioLt vnd und ∧ v ∈ st.outEdges uid := by
  have hid_ne : vnd.id ≠ und.id := by
    rw [inv.nodes_id v vnd hnv, inv.nodes_id uid und hnd]; exact hvne
  have hpr : MergeNode.prioLt vnd und := by
    rcases MergeNode.prioLt_trichotomy hid_ne with h | h
    · exact h
    · exfalso
      have hmem : uid ∈ st.outEdges v :=
        (inv.outEdges_iff v hv uid).2
          ⟨hact, vnd, und, hnv, hnd, by rw [dist_comm, add_comm]; exact hdist, h⟩
      exact inv.not_mem_outEdges_of_inDeg_zero hact hdeg v hv hmem
  exact ⟨hpr, (inv.outEdges_iff uid hact v).2 ⟨hv, und, vnd, hnd, hnv, hdist, hpr⟩⟩

/-- Every neighbor `v ∈ st.outEdges uid` of an active `uid` lies in `st.active.erase uid`. -/
public theorem MergeInv.outEdges_sub_erase {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} (hact : uid ∈ st.active) :
    st.outEdges uid ⊆ st.active.erase uid := by
  intro v hv
  obtain ⟨hv_act, und, vnd, hnu, hnv, _, hpr⟩ := (inv.outEdges_iff uid hact v).1 hv
  refine Finset.mem_erase.2 ⟨?_, hv_act⟩
  intro heq; subst heq
  rw [hnu] at hnv
  exact MergeNode.prioLt_irrefl und ((Option.some.inj hnv) ▸ hpr)

/-- Erasing a ready node `uid` (with `inDeg uid = 0`) and decrementing `inDeg` on `st.outEdges uid`
preserves exact `outEdges` and `inDeg` on `st.active.erase uid`. -/
public theorem MergeInv.erase_ready_graph {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} (hact : uid ∈ st.active)
    (hdeg : st.inDeg uid = 0) :
    let wired := st.active.erase uid
    let inDeg0 : ℕ → ℕ := fun id ↦ if id ∈ st.outEdges uid then st.inDeg id - 1 else st.inDeg id
    (∀ u ∈ wired, ∀ v,
      v ∈ st.outEdges u ↔
        v ∈ wired ∧ ∃ und vnd, st.nodes u = some und ∧ st.nodes v = some vnd ∧
          dist und.pt vnd.pt ≤ und.rad + vnd.rad ∧ MergeNode.prioLt vnd und) ∧
    (∀ v ∈ wired, inDeg0 v = (wired.filter fun u ↦ v ∈ st.outEdges u).card) := by
  classical
  dsimp only
  have hno_in := inv.not_mem_outEdges_of_inDeg_zero hact hdeg
  refine ⟨?_, ?_⟩
  · intro u hu v
    have hu_act : u ∈ st.active := Finset.mem_of_mem_erase hu
    rw [inv.outEdges_iff u hu_act v]
    constructor
    · rintro ⟨hv_act, rest⟩
      have hv_ne : v ≠ uid := by
        intro h; rw [h] at hv_act rest
        exact hno_in u hu_act ((inv.outEdges_iff u hu_act uid).2 ⟨hv_act, rest⟩)
      exact ⟨Finset.mem_erase.2 ⟨hv_ne, hv_act⟩, rest⟩
    · rintro ⟨hv_er, rest⟩
      exact ⟨Finset.mem_of_mem_erase hv_er, rest⟩
  · intro v hv
    have hv_act : v ∈ st.active := Finset.mem_of_mem_erase hv
    have hind := inv.inDeg_eq v hv_act
    have herase : ((st.active.erase uid).filter fun u ↦ v ∈ st.outEdges u) =
        (st.active.filter fun u ↦ v ∈ st.outEdges u).erase uid := by
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [herase]
    by_cases hvn : v ∈ st.outEdges uid
    · simp only [hvn, ↓reduceIte, hind]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hact, hvn⟩)]
    · simp only [hvn, ↓reduceIte, hind]
      rw [Finset.erase_eq_of_notMem (by simp [hvn])]

/-- Every non-center point `x ≠ bt.pt` of an active tree node `bt` has no active tree node
centered at `x`, and is therefore unplaced, has `lastBlocker x = none`, and has no active
candidate. -/
public theorem MergeInv.noncenter_unseen {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    {id : ℕ} {nd : MergeNode P} {s : Bool} {bt : BallTree P}
    (hid : id ∈ st.active) (hnd : st.nodes id = some nd) (hkind : nd.kind = .tree s bt)
    {x : P} (hx : x ∈ bt.ptList) (hxne : x ≠ bt.pt) :
    (∀ tid ∈ st.active, ∀ tnd s' bt',
      st.nodes tid = some tnd → tnd.kind = .tree s' bt' → tnd.pt ≠ x) ∧
    st.placedLvl x = none ∧
    st.lastBlocker x = none ∧
    (∀ cid ∈ st.active, ∀ cnd k, st.nodes cid = some cnd → cnd.kind = .cand k → cnd.pt ≠ x) := by
  have hts := inv.tree_sub id nd s bt hnd hkind
  have hno_tree : ∀ tid ∈ st.active, ∀ tnd s' bt',
      st.nodes tid = some tnd → tnd.kind = .tree s' bt' → tnd.pt ≠ x := by
    intro tid htid tnd s' bt' htnd htk hpt
    have htts := inv.tree_sub tid tnd s' bt' htnd htk
    have hbt'_pt : x ∈ bt'.ptList := by
      rw [← hpt, htts.1]
      cases s'
      · exact (subtree_spec T₂ (by simpa using htts.2.2)).1
      · exact (subtree_spec T₁ (by simpa using htts.2.2)).1
    cases s <;> cases s'
    · have hx2 : x ∈ S₂ := (subtree_spec T₂ (by simpa using hts.2.2)).2.1 x hx
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₂ x hx2
      have h1 : id = tid := (huniq id ⟨hid, nd, bt, hnd, hkind, hx⟩).trans
        (huniq tid ⟨htid, tnd, bt', htnd, htk, hbt'_pt⟩).symm
      subst h1; rw [hnd] at htnd; have := Option.some.inj htnd; subst this
      exact hxne (hpt.symm.trans hts.1)
    · have hx2 : x ∈ S₂ := (subtree_spec T₂ (by simpa using hts.2.2)).2.1 x hx
      have hx1 : x ∈ S₁ := (subtree_spec T₁ (by simpa using htts.2.2)).2.1 x hbt'_pt
      exact Finset.disjoint_left.1 hdisj hx1 hx2
    · have hx1 : x ∈ S₁ := (subtree_spec T₁ (by simpa using hts.2.2)).2.1 x hx
      have hx2 : x ∈ S₂ := (subtree_spec T₂ (by simpa using htts.2.2)).2.1 x hbt'_pt
      exact Finset.disjoint_left.1 hdisj hx1 hx2
    · have hx1 : x ∈ S₁ := (subtree_spec T₁ (by simpa using hts.2.2)).2.1 x hx
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₁ x hx1
      have h1 : id = tid := (huniq id ⟨hid, nd, bt, hnd, hkind, hx⟩).trans
        (huniq tid ⟨htid, tnd, bt', htnd, htk, hbt'_pt⟩).symm
      subst h1; rw [hnd] at htnd; have := Option.some.inj htnd; subst this
      exact hxne (hpt.symm.trans hts.1)
  refine ⟨hno_tree, ?_, ?_, ?_⟩
  · cases hl : st.placedLvl x with
    | none => rfl
    | some l =>
      obtain ⟨tid, htid, tnd, s', bt', htnd, htk, hpt⟩ := inv.placed_has_active_tree x l hl
      exact absurd hpt (hno_tree tid htid tnd s' bt' htnd htk)
  · cases hl : st.lastBlocker x with
    | none => rfl
    | some p =>
      obtain ⟨_, ⟨tid, htid, tnd, s', bt', htnd, htk, hpt⟩, _⟩ := inv.lastBlocker_spec x p.1 p.2 hl
      exact absurd hpt (hno_tree tid htid tnd s' bt' htnd htk)
  · intro cid hcid cnd k hcnd hck hpt
    obtain ⟨tid, htid, tnd, s', bt', htnd, htk, htpt⟩ := inv.active_cand_has_tree cid hcid cnd k
      hcnd hck
    exact hno_tree tid htid tnd s' bt' htnd htk (htpt.trans hpt)

/-- Both sides have at least one active tree node in any state satisfying `MergeInv`. -/
public theorem MergeInv.activeTreeCount_pos {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) :
    1 ≤ activeTreeCount st true ∧ 1 ≤ activeTreeCount st false := by
  classical
  constructor
  · obtain ⟨id, ⟨hid, nd, bt, hnd, hkind, _⟩, _⟩ := inv.active_tree_part₁ T₁.root T₁.root_mem
    rw [activeTreeCount_eq]
    refine Finset.card_pos.2 ⟨id, Finset.mem_filter.2 ⟨hid, ?_⟩⟩
    cases nd with | mk i p r k => simp only [hnd]; simp only at hkind; subst hkind; rfl
  · obtain ⟨id, ⟨hid, nd, bt, hnd, hkind, _⟩, _⟩ := inv.active_tree_part₂ T₂.root T₂.root_mem
    rw [activeTreeCount_eq]
    refine Finset.card_pos.2 ⟨id, Finset.mem_filter.2 ⟨hid, ?_⟩⟩
    cases nd with | mk i p r k => simp only [hnd]; simp only at hkind; subst hkind; rfl

/-- `activeTreeCount st true ≤ S₁.card` and `activeTreeCount st false ≤ S₂.card`, with strict
inequality whenever an internal tree node on that side is active. -/
public theorem MergeInv.activeTreeCount_le {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂) :
    activeTreeCount st true ≤ S₁.card ∧ activeTreeCount st false ≤ S₂.card ∧
    (∀ id ∈ st.active, ∀ nd side p r sl lt rt,
      st.nodes id = some nd → nd.kind = .tree side (.node p r sl lt rt) →
      if side then activeTreeCount st true < S₁.card else activeTreeCount st false < S₂.card) := by
  classical
  let A (side : Bool) := st.active.filter fun id ↦
    match st.nodes id with
    | some ⟨_, _, _, .tree s _⟩ => s = side
    | _ => false
  have hmemA : ∀ side id, id ∈ A side ↔
      id ∈ st.active ∧ ∃ nd bt, st.nodes id = some nd ∧ nd.kind = .tree side bt := by
    intro side id; simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨hid, h⟩
      cases hnd : st.nodes id with
      | none => simp only [hnd, Bool.false_eq_true] at h
      | some nd =>
        cases nd with | mk i p r k =>
          cases k with
          | cand _ => simp only [hnd, Bool.false_eq_true] at h
          | tree s bt =>
            simp only [hnd] at h
            subst h; exact ⟨hid, ⟨i, p, r, .tree s bt⟩, bt, rfl, rfl⟩
    · rintro ⟨hid, nd, bt, hnd, hkind⟩
      cases nd with | mk i p r k =>
        simp only at hkind; subst hkind; exact ⟨hid, by simp only [hnd]⟩
  let ptOf (id : ℕ) : P := match st.nodes id with | some nd => nd.pt | none => T₁.root
  have hinj : ∀ side, Set.InjOn ptOf (A side : Set ℕ) := by
    intro side id₁ h1 id₂ h2 hpt
    obtain ⟨ha1, nd₁, bt₁, hnd1, hk1⟩ := (hmemA side id₁).1 h1
    obtain ⟨ha2, nd₂, bt₂, hnd2, hk2⟩ := (hmemA side id₂).1 h2
    have heq : nd₁.pt = nd₂.pt := by simpa [ptOf, hnd1, hnd2] using hpt
    have hts1 := inv.tree_sub id₁ nd₁ side bt₁ hnd1 hk1
    have hts2 := inv.tree_sub id₂ nd₂ side bt₂ hnd2 hk2
    cases side
    · have hx1 : bt₁.pt ∈ bt₁.ptList := (subtree_spec T₂ (by simpa using hts1.2.2)).1
      have hx2 : bt₁.pt ∈ bt₂.ptList := by
        rw [← hts1.1, heq, hts2.1]; exact (subtree_spec T₂ (by simpa using hts2.2.2)).1
      have hxS : bt₁.pt ∈ S₂ := (subtree_spec T₂ (by simpa using hts1.2.2)).2.1 _ hx1
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₂ bt₁.pt hxS
      exact (huniq id₁ ⟨ha1, nd₁, bt₁, hnd1, hk1, hx1⟩).trans
        (huniq id₂ ⟨ha2, nd₂, bt₂, hnd2, hk2, hx2⟩).symm
    · have hx1 : bt₁.pt ∈ bt₁.ptList := (subtree_spec T₁ (by simpa using hts1.2.2)).1
      have hx2 : bt₁.pt ∈ bt₂.ptList := by
        rw [← hts1.1, heq, hts2.1]; exact (subtree_spec T₁ (by simpa using hts2.2.2)).1
      have hxS : bt₁.pt ∈ S₁ := (subtree_spec T₁ (by simpa using hts1.2.2)).2.1 _ hx1
      obtain ⟨_, _, huniq⟩ := inv.active_tree_part₁ bt₁.pt hxS
      exact (huniq id₁ ⟨ha1, nd₁, bt₁, hnd1, hk1, hx1⟩).trans
        (huniq id₂ ⟨ha2, nd₂, bt₂, hnd2, hk2, hx2⟩).symm
  have hsub1 : (A true).image ptOf ⊆ S₁ := by
    intro x hx
    obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, nd, bt, hnd, hk⟩ := (hmemA true id).1 hid
    have hts := inv.tree_sub id nd true bt hnd hk
    have hsp := subtree_spec T₁ (by simpa using hts.2.2)
    simpa [ptOf, hnd, hts.1] using hsp.2.1 bt.pt hsp.1
  have hsub2 : (A false).image ptOf ⊆ S₂ := by
    intro x hx
    obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, nd, bt, hnd, hk⟩ := (hmemA false id).1 hid
    have hts := inv.tree_sub id nd false bt hnd hk
    have hsp := subtree_spec T₂ (by simpa using hts.2.2)
    simpa [ptOf, hnd, hts.1] using hsp.2.1 bt.pt hsp.1
  refine ⟨?_, ?_, ?_⟩
  · rw [activeTreeCount_eq]; change (A true).card ≤ S₁.card
    rw [← Finset.card_image_of_injOn (hinj true)]
    exact Finset.card_le_card hsub1
  · rw [activeTreeCount_eq]; change (A false).card ≤ S₂.card
    rw [← Finset.card_image_of_injOn (hinj false)]
    exact Finset.card_le_card hsub2
  · intro id hid nd side p r sl lt rt hnd hk
    have hts := inv.tree_sub id nd side (.node p r sl lt rt) hnd hk
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
      have hrt_mem : rt.pt ∈ (BallTree.node p r sl lt rt).ptList := by
        rw [BallTree.ptList_node]
        exact List.mem_append_right _ (subtree_spec T₂ hns.2.2.2.2.2.2.2.2.2.2.2.1).1
      have hrt_ne : rt.pt ≠ (BallTree.node p r sl lt rt).pt := by
        rw [BallTree.pt_node]; intro h
        have hlt := T₂.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
        rw [hns.2.2.2.2.2.1, ← h] at hlt; exact lt_irrefl _ hlt
      have hun := inv.noncenter_unseen hdisj hid hnd hk hrt_mem hrt_ne
      have hnot : rt.pt ∉ (A false).image ptOf := by
        intro hmem; obtain ⟨tid, htid, hpt⟩ := Finset.mem_image.1 hmem
        obtain ⟨hta, tnd, bt', htnd, htk⟩ := (hmemA false tid).1 htid
        have : tnd.pt = rt.pt := by simpa [ptOf, htnd] using hpt
        exact hun.1 tid hta tnd false bt' htnd htk this
      rw [activeTreeCount_eq]; change (A false).card < S₂.card
      rw [← Finset.card_image_of_injOn (hinj false)]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsub2, fun h ↦ hnot (h ▸ hns.2.2.1)⟩)
    · simp only [↓reduceIte]
      have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
      have hrt_mem : rt.pt ∈ (BallTree.node p r sl lt rt).ptList := by
        rw [BallTree.ptList_node]
        exact List.mem_append_right _ (subtree_spec T₁ hns.2.2.2.2.2.2.2.2.2.2.2.1).1
      have hrt_ne : rt.pt ≠ (BallTree.node p r sl lt rt).pt := by
        rw [BallTree.pt_node]; intro h
        have hlt := T₁.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
        rw [hns.2.2.2.2.2.1, ← h] at hlt; exact lt_irrefl _ hlt
      have hun := inv.noncenter_unseen hdisj hid hnd hk hrt_mem hrt_ne
      have hnot : rt.pt ∉ (A true).image ptOf := by
        intro hmem; obtain ⟨tid, htid, hpt⟩ := Finset.mem_image.1 hmem
        obtain ⟨hta, tnd, bt', htnd, htk⟩ := (hmemA true tid).1 htid
        have : tnd.pt = rt.pt := by simpa [ptOf, htnd] using hpt
        exact hun.1 tid hta tnd true bt' htnd htk this
      rw [activeTreeCount_eq]; change (A true).card < S₁.card
      rw [← Finset.card_image_of_injOn (hinj true)]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsub1, fun h ↦ hnot (h ▸ hns.2.2.1)⟩)

/-- Helper: given a placed point `a` with `placedLvl a = some la`, `(k : WithTop ℤ) < la`,
and `dist und.pt a < 4 * 2^k`, when `uid` is a ready candidate `(und.pt, k)`, `a`'s active tree
node lies in `st.outEdges uid` and serves as a valid parent candidate. -/
private lemma exists_parCand_of_placed {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} {und : MergeNode P} {k : ℤ}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hkind : und.kind = .cand k) {a : P} {la : WithTop ℤ}
    (hpla : st.placedLvl a = some la) (hla : (k : WithTop ℤ) < la)
    (hdist : dist und.pt a < 4 * (2 : ℝ) ^ k) :
    ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
      st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
      (k : WithTop ℤ) < ql ∧ dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k := by
  obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree a la hpla
  have hrad_u : und.rad = 8 * (2 : ℝ) ^ k := (inv.cand_spec uid und k hnd hkind).1
  have hrad_t : 0 ≤ tnd.rad := by
    have hts := inv.tree_sub tid tnd s bt htnd htk
    rw [hts.1] at *
    cases s
    · rw [hts.2.1]; exact (subtree_spec T₂ (by simpa using hts.2.2)).2.2.1
    · rw [hts.2.1]; exact (subtree_spec T₁ (by simpa using hts.2.2)).2.2.1
  have hne : tid ≠ uid := by
    intro h; subst h; rw [hnd] at htnd
    have := Option.some.inj htnd; subst this; rw [hkind] at htk; simp at htk
  have hle : dist und.pt tnd.pt ≤ und.rad + tnd.rad := by
    rw [htpt, hrad_u]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith
  have hv_mem := (inv.mem_outEdges_of_ready hact hdeg hnd htid hne htnd hle).2
  exact ⟨tid, hv_mem, tnd, la, htnd, htpt ▸ hpla, hla, htpt ▸ hdist⟩

/-- When a ready candidate `uid = (y, k)` is popped, there always exists a valid parent candidate
in `st.outEdges uid`. -/
public theorem MergeInv.exists_parent_cand {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    {uid : ℕ} {und : MergeNode P} {k : ℤ}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hkind : und.kind = .cand k) :
    ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
      st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
      (k : WithTop ℤ) < ql ∧ dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k := by
  have hrad_u : und.rad = 8 * (2 : ℝ) ^ k := (inv.cand_spec uid und k hnd hkind).1
  cases hlb : st.lastBlocker und.pt with
  | some p =>
    rcases p with ⟨a, kPrev⟩
    obtain ⟨hne_a, _, ⟨la, hpla, hkPrev_la⟩, hd_lt, _, _, hk_eq, _⟩ :=
      inv.lastBlocker_spec und.pt a kPrev hlb
    have hk_fl : k = Int.floor (Real.logb 2 (dist und.pt a)) := hk_eq uid hact und k hnd hkind rfl
    have hd_pos : 0 < dist und.pt a := dist_pos.2 hne_a
    have hd_lt_2k : dist und.pt a < (2 : ℝ) ^ (k + 1) := by
      have h1 : Real.logb 2 (dist und.pt a) < ((k + 1 : ℤ) : ℝ) := by
        push_cast; rw [hk_fl]; exact Int.lt_floor_add_one _
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h2
      exact h2
    have hk_lt_kPrev : k < kPrev := by
      have h1 : (2 : ℝ) ^ k ≤ dist und.pt a := by
        have hfl : ((k : ℤ) : ℝ) ≤ Real.logb 2 (dist und.pt a) := by
          rw [hk_fl]; exact Int.floor_le _
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
        rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h2
        exact h2
      have hlt2 : (2 : ℝ) ^ k < (2 : ℝ) ^ kPrev := lt_of_le_of_lt h1 hd_lt
      by_contra hge; push Not at hge
      exact not_lt.2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hlt2
    have hkla : (k : WithTop ℤ) < la :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 hk_lt_kPrev) hkPrev_la
    have hd4 : dist und.pt a < 4 * (2 : ℝ) ^ k := by
      rw [zpow_add_one₀ (by norm_num)] at hd_lt_2k
      have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    exact exists_parCand_of_placed inv hact hdeg hnd hkind hpla hkla hd4
  | none =>
    have hunb := inv.unblocked_cand_lvl uid hact und k hnd hkind hlb
    have hL2_lt : dist T₁.root T₂.root <
        (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1) := by
      have hne : T₁.root ≠ T₂.root := fun h ↦
        Finset.disjoint_left.1 hdisj T₁.root_mem (h ▸ T₂.root_mem)
      have hd_pos : 0 < dist T₁.root T₂.root := dist_pos.2 hne
      have h1 : Real.logb 2 (dist T₁.root T₂.root) <
          ((Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one _
      have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos, Real.rpow_intCast] at h2
      exact h2
    -- Close from `level_coverage_status` on parent `par` at `k + 1` with `dist y par < 2*2^k`.
    have hfrom_cov : ∀ (par : P), dist und.pt par < 2 * (2 : ℝ) ^ k →
        ((∃ a la, st.placedLvl a = some la ∧ ((k + 1 : ℤ) : WithTop ℤ) ≤ la ∧
            dist par a < (2 : ℝ) ^ (k + 1)) ∨
         (∃ id ∈ st.active, ∃ nd k', st.nodes id = some nd ∧ nd.kind = .cand k' ∧
            nd.pt = par ∧ k + 1 ≤ k') ∨
         (∃ id ∈ st.active, ∃ nd s bt, st.nodes id = some nd ∧ nd.kind = .tree s bt ∧
            par ∈ bt.ptList ∧ par ≠ bt.pt ∧
            16 * (2 : ℝ) ^ (k + 1) ≤ bt.rad ∧ dist bt.pt par < bt.rad / 4)) →
        ∃ vid ∈ st.outEdges uid, ∃ vnd ql,
          st.nodes vid = some vnd ∧ st.placedLvl vnd.pt = some ql ∧
          (k : WithTop ℤ) < ql ∧ dist und.pt vnd.pt < 4 * (2 : ℝ) ^ k := by
      intro par hd_par hcov
      rcases hcov with ⟨a, la, hpla, hla, hpa⟩ | ⟨cid, hcid, cnd, k', hcnd, hck, hcpt, hk'⟩ |
        ⟨tid, htid, tnd, s, bt, htnd, htk, _, _, htrad, htdist⟩
      · have hkla : (k : WithTop ℤ) < la :=
          lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) hla
        have hd4 : dist und.pt a < 4 * (2 : ℝ) ^ k := by
          rw [zpow_add_one₀ (by norm_num)] at hpa
          calc dist und.pt a ≤ dist und.pt par + dist par a := dist_triangle _ _ _
            _ < 2 * (2 : ℝ) ^ k + (2 : ℝ) ^ k * 2 := add_lt_add hd_par hpa
            _ = 4 * (2 : ℝ) ^ k := by ring
        exact exists_parCand_of_placed inv hact hdeg hnd hkind hpla hkla hd4
      · exfalso
        have hrc : cnd.rad = 8 * (2 : ℝ) ^ k' := (inv.cand_spec cid cnd k' hcnd hck).1
        have hlt_rad : und.rad < cnd.rad := by
          rw [hrad_u, hrc]
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k' :=
            zpow_le_zpow_right₀ (by norm_num) hk'
          rw [zpow_add_one₀ (by norm_num)] at hpow
          have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          linarith
        have hdist_le : dist und.pt cnd.pt ≤ und.rad + cnd.rad := by
          rw [hcpt, hrad_u, hrc]
          have h1 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h2 : (0 : ℝ) < (2 : ℝ) ^ k' := by positivity
          linarith
        have hne : cid ≠ uid := by
          intro h; subst h; rw [hnd] at hcnd
          rw [Option.some.inj hcnd] at hlt_rad; exact lt_irrefl _ hlt_rad
        have hpr := (inv.mem_outEdges_of_ready hact hdeg hnd hcid hne hcnd hdist_le).1
        exact not_le.2 hlt_rad (MergeNode.prioLt_rad_le hpr)
      · exfalso
        have hts := inv.tree_sub tid tnd s bt htnd htk
        have hlt_rad : und.rad < tnd.rad := by
          rw [hrad_u, hts.2.1]
          rw [zpow_add_one₀ (by norm_num)] at htrad
          have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          linarith
        have hdist_le : dist und.pt tnd.pt ≤ und.rad + tnd.rad := by
          rw [hts.1, hts.2.1, hrad_u]
          have htri : dist und.pt bt.pt ≤ dist und.pt par + dist par bt.pt := dist_triangle _ _ _
          rw [dist_comm par bt.pt] at htri
          have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have : 0 ≤ bt.rad := by linarith
          linarith
        have hne : tid ≠ uid := by
          intro h; subst h; rw [hnd] at htnd
          rw [Option.some.inj htnd] at hlt_rad; exact lt_irrefl _ hlt_rad
        have hpr := (inv.mem_outEdges_of_ready hact hdeg hnd htid hne htnd hdist_le).1
        exact not_le.2 hlt_rad (MergeNode.prioLt_rad_le hpr)
    rcases hunb with ⟨hr2, hkL⟩ | ⟨hy1, hlev1⟩ | ⟨hy2, hlev2⟩
    · have hd4 : dist und.pt T₁.root < 4 * (2 : ℝ) ^ k := by
        rw [hr2, dist_comm, hkL]
        rw [zpow_add_one₀ (by norm_num)] at hL2_lt
        have : (0 : ℝ) < (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root))) := by
          positivity
        linarith
      exact exists_parCand_of_placed inv hact hdeg hnd hkind inv.placed_root₁
        (WithTop.coe_lt_top k) hd4
    · have hy_ne : und.pt ≠ T₁.root := (inv.cand_spec uid und k hnd hkind).2.2.1
      set par := T₁.parent und.pt
      have hpar_mem : par ∈ S₁ := T₁.parent_mem und.pt hy1 hy_ne
      have hd_par : dist und.pt par < 2 * (2 : ℝ) ^ k := by
        have h1 := T₁.dist_parent_lt und.pt hy1 hy_ne (k - 1) hlev1
        have h2 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
          rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega
        linarith
      by_cases hpr1 : par = T₁.root
      · have hd4 : dist und.pt T₁.root < 4 * (2 : ℝ) ^ k := by
          rw [← hpr1]
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          linarith
        exact exists_parCand_of_placed inv hact hdeg hnd hkind inv.placed_root₁
          (WithTop.coe_lt_top k) hd4
      · have hlev_par : ((k + 1 - 1 : ℤ) : WithTop ℤ) ≤ T₁.level par := by
          have hlt := T₁.level_lt_parent und.pt hy1 hy_ne
          rw [hlev1] at hlt
          cases hlp : T₁.level par with
          | top => exact le_top
          | coe l =>
            rw [hlp] at hlt
            have := WithTop.coe_lt_coe.1 hlt
            exact WithTop.coe_le_coe.2 (by omega)
        exact hfrom_cov par hd_par
          (inv.level_coverage_status par (k + 1) (Or.inl ⟨hpar_mem, hpr1, hlev_par⟩))
    · have hy_ne : und.pt ≠ T₂.root := by
        intro h; rw [h, T₂.level_root] at hlev2
        exact absurd hlev2 (WithTop.top_ne_coe)
      set par := T₂.parent und.pt
      have hpar_mem : par ∈ S₂ := T₂.parent_mem und.pt hy2 hy_ne
      have hd_par : dist und.pt par < 2 * (2 : ℝ) ^ k := by
        have h1 := T₂.dist_parent_lt und.pt hy2 hy_ne (k - 1) hlev2
        have h2 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
          rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega
        linarith
      by_cases hpr2 : par = T₂.root
      · by_cases hkL : k + 1 ≤ Int.floor (Real.logb 2 (dist T₁.root T₂.root))
        · exact hfrom_cov par hd_par
            (inv.level_coverage_status par (k + 1) (Or.inr (Or.inr ⟨hpr2, hkL⟩)))
        · push Not at hkL
          have hpow : (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1) ≤
              2 * (2 : ℝ) ^ k := by
            calc (2 : ℝ) ^ (Int.floor (Real.logb 2 (dist T₁.root T₂.root)) + 1)
                ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 2 * (2 : ℝ) ^ k := by rw [zpow_add_one₀ (by norm_num)]; ring
          have hd4 : dist und.pt T₁.root < 4 * (2 : ℝ) ^ k := by
            have htri := dist_triangle und.pt T₂.root T₁.root
            rw [dist_comm T₂.root T₁.root] at htri
            rw [hpr2] at hd_par
            linarith
          exact exists_parCand_of_placed inv hact hdeg hnd hkind inv.placed_root₁
            (WithTop.coe_lt_top k) hd4
      · have hlev_par : ((k + 1 - 1 : ℤ) : WithTop ℤ) ≤ T₂.level par := by
          have hlt := T₂.level_lt_parent und.pt hy2 hy_ne
          rw [hlev2] at hlt
          cases hlp : T₂.level par with
          | top => exact le_top
          | coe l =>
            rw [hlp] at hlt
            have := WithTop.coe_lt_coe.1 hlt
            exact WithTop.coe_le_coe.2 (by omega)
        exact hfrom_cov par hd_par
          (inv.level_coverage_status par (k + 1) (Or.inr (Or.inl ⟨hpar_mem, hpr2, hlev_par⟩)))

/-! ### Reusable `(M4)` past-pop priority-monotonicity step lemma -/

/-- Reusable `(M4)` past-pop priority-monotonicity step lemma across all `mergeStep` branches. -/
public theorem past_pop_prio_step {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st st' : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) {uid : ℕ} {und : MergeNode P}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hnodes_old : ∀ id < st.nextId, st'.nodes id = st.nodes id)
    (hpop_sub : ∀ p, p < st'.nextId → p ∉ st'.active →
      p = uid ∨ (p < st.nextId ∧ p ∉ st.active))
    (hact_new : ∀ v ∈ st'.active,
      v ∈ st.active.erase uid ∨
      (∃ vnd, st'.nodes v = some vnd ∧
        dist vnd.pt und.pt + vnd.rad ≤ und.rad ∧ MergeNode.prioLt vnd und)) :
    ∀ p, p < st'.nextId → p ∉ st'.active → ∀ v ∈ st'.active,
      ∀ pnd vnd, st'.nodes p = some pnd → st'.nodes v = some vnd →
        dist pnd.pt vnd.pt ≤ pnd.rad + vnd.rad → MergeNode.prioLt vnd pnd := by
  intro p hp_lt hp_na v hv pnd vnd hnp hnv hdist
  have huid_lt : uid < st.nextId := inv.active_lt uid hact
  rcases hpop_sub p hp_lt hp_na with hpu | ⟨hp_old_lt, hp_old_na⟩
  · rw [hpu] at hnp
    rw [hnodes_old uid huid_lt, hnd] at hnp
    have hpu_nd : pnd = und := Option.some.inj hnp.symm
    rw [hpu_nd] at hdist ⊢
    rcases hact_new v hv with hv_er | ⟨vnd', hnv', _, hpr⟩
    · have hv_act : v ∈ st.active := Finset.mem_of_mem_erase hv_er
      have hv_ne : v ≠ uid := (Finset.mem_erase.1 hv_er).1
      rw [hnodes_old v (inv.active_lt v hv_act)] at hnv
      exact (inv.mem_outEdges_of_ready hact hdeg hnd hv_act hv_ne hnv hdist).1
    · rw [hnv] at hnv'; exact (Option.some.inj hnv') ▸ hpr
  · rw [hnodes_old p hp_old_lt] at hnp
    rcases hact_new v hv with hv_er | ⟨vnd', hnv', htele, hpr⟩
    · have hv_act : v ∈ st.active := Finset.mem_of_mem_erase hv_er
      rw [hnodes_old v (inv.active_lt v hv_act)] at hnv
      exact inv.past_pop_prio p hp_old_lt hp_old_na v hv_act pnd vnd hnp hnv hdist
    · rw [hnv] at hnv'; have hv_eq : vnd = vnd' := Option.some.inj hnv'
      rw [hv_eq] at hdist ⊢
      have hdist_pu : dist pnd.pt und.pt ≤ pnd.rad + und.rad := by
        have htri := dist_triangle pnd.pt vnd'.pt und.pt
        linarith
      have hpr_up := inv.past_pop_prio p hp_old_lt hp_old_na uid hact pnd und hnp hnd hdist_pu
      exact MergeNode.prioLt_trans hpr hpr_up

/-! ### Branch 1: Internal tree-node split preserves `MergeInv` -/

/-- Branch 1 of `mergeStep_inv`: splitting an active internal tree node preserves `MergeInv`. -/
public theorem mergeStep_inv_tree_node {P : Type*} [MetricSpace P]
    {S₁ S₂ : Finset P} {T₁ : NetTree S₁} {T₂ : NetTree S₂} {kFloor : ℤ} {st : MergeState P}
    (inv : MergeInv T₁ T₂ kFloor st) (hdisj : Disjoint S₁ S₂)
    (hkFloor_lvl₁ : ∀ x ∈ S₁, x ≠ T₁.root → kFloor ≤ T₁.intLevel x)
    (hkFloor_lvl₂ : ∀ x ∈ S₂, x ≠ T₂.root → kFloor ≤ T₂.intLevel x)
    {uid : ℕ} {und : MergeNode P} {side : Bool} {p : P} {r : ℝ} {sl : ℤ} {lt rt : BallTree P}
    (hact : uid ∈ st.active) (hdeg : st.inDeg uid = 0) (hnd : st.nodes uid = some und)
    (hkind : und.kind = .tree side (.node p r sl lt rt)) :
    MergeInv T₁ T₂ kFloor (st.mergeStep uid und) := by
  classical
  have hstep := mergeStep_tree_node st uid und side p r sl lt rt hkind
  dsimp only at hstep
  set nbrs := st.outEdges uid
  set idL := st.nextId
  set idR := st.nextId + 1
  set idC := st.nextId + 2
  set nL : MergeNode P := ⟨idL, lt.pt, lt.rad, .tree side lt⟩
  set nR : MergeNode P := ⟨idR, rt.pt, rt.rad, .tree side rt⟩
  set nC : MergeNode P := ⟨idC, rt.pt, 8 * (2 : ℝ) ^ (sl + 1), .cand (sl + 1)⟩
  set st0 : MergeState P :=
    { st with
      active := st.active.erase uid
      inDeg := fun id ↦ if id ∈ nbrs then st.inDeg id - 1 else st.inDeg id
      steps := st.steps + (1 + nbrs.card)
      poppedLog := (uid, nbrs.card) :: st.poppedLog }
  set st1 : MergeState P :=
    { st0 with
      nextId := st.nextId + 3
      nodes := fun id ↦
        if id = idL then some nL else if id = idR then some nR
        else if id = idC then some nC else st.nodes id
      active := insert idC (insert idR (insert idL st0.active))
      outEdges := fun id ↦
        if id = idL ∨ id = idR ∨ id = idC then ∅ else st.outEdges id
      inDeg := fun id ↦
        if id = idL ∨ id = idR ∨ id = idC then 0 else st0.inDeg id
      spawnParent := fun id ↦
        if id = idL ∨ id = idR ∨ id = idC then some uid else st.spawnParent id }
  set st2 := st1.connectToSet idL nL nbrs
  set st3 := st2.connectToSet idR nR (insert idL nbrs)
  set st4 := st3.connectToSet idC nC (insert idR (insert idL nbrs))
  rw [hstep]
  -- Extract field equalities across the 3 `connectToSet` calls.
  have hf2 := connectToSet_fields st1 idL nL nbrs
  have hf3 := connectToSet_fields st2 idR nR (insert idL nbrs)
  have hf4 := connectToSet_fields st3 idC nC (insert idR (insert idL nbrs))
  have hnext : st4.nextId = st.nextId + 3 := hf4.1.trans (hf3.1.trans hf2.1)
  have hnodes : st4.nodes = st1.nodes := hf4.2.1.trans (hf3.2.1.trans hf2.2.1)
  have hact' : st4.active = st1.active := hf4.2.2.1.trans (hf3.2.2.1.trans hf2.2.2.1)
  have hplvl : st4.placedLvl = st.placedLvl := hf4.2.2.2.1.trans (hf3.2.2.2.1.trans hf2.2.2.2.1)
  have hppar : st4.placedPar = st.placedPar :=
    hf4.2.2.2.2.1.trans (hf3.2.2.2.2.1.trans hf2.2.2.2.2.1)
  have hpch : st4.placedCh = st.placedCh :=
    hf4.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.1.trans hf2.2.2.2.2.2.1)
  have hsteps : st4.steps = st.steps + (1 + nbrs.card) :=
    hf4.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.1.trans hf2.2.2.2.2.2.2.1)
  have hsp : st4.spawnParent = st1.spawnParent :=
    hf4.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.1.trans hf2.2.2.2.2.2.2.2.1)
  have hplog : st4.poppedLog = (uid, nbrs.card) :: st.poppedLog :=
    hf4.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.1.trans hf2.2.2.2.2.2.2.2.2.1)
  have hlb : st4.lastBlocker = st.lastBlocker :=
    hf4.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.1.trans hf2.2.2.2.2.2.2.2.2.2.1)
  have hrb : st4.reblockLog = st.reblockLog :=
    hf4.2.2.2.2.2.2.2.2.2.2.1.trans (hf3.2.2.2.2.2.2.2.2.2.2.1.trans hf2.2.2.2.2.2.2.2.2.2.2.1)
  have hfb : st4.firstBlockLog = st.firstBlockLog :=
    hf4.2.2.2.2.2.2.2.2.2.2.2.trans (hf3.2.2.2.2.2.2.2.2.2.2.2.trans hf2.2.2.2.2.2.2.2.2.2.2.2)
  -- Basic geometric and structural facts about the popped internal node `und`.
  have hts := inv.tree_sub uid und side (.node p r sl lt rt) hnd hkind
  have huid_lt : uid < st.nextId := inv.active_lt uid hact
  have hpt_u : und.pt = p := by simpa using hts.1
  have hrad_u : und.rad = r := by simpa using hts.2.1
  have hr_eq : r = 32 * (2 : ℝ) ^ sl := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).1
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).1
  have hlt_pt : lt.pt = p := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.1
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.1
  have hlt_rad : lt.rad ≤ r := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.1
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.1
  have hrt_rad : rt.rad ≤ 16 * (2 : ℝ) ^ sl := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.1
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.1
  have hdist_rt : dist p rt.pt < 4 * (2 : ℝ) ^ sl := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.1
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.1
  have hlt_sub : if side then lt ∈ T₁.toBallTree.subtrees else lt ∈ T₂.toBallTree.subtrees := by
    cases side
    · simpa using (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.1
    · simpa using (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.1
  have hrt_sub : if side then rt ∈ T₁.toBallTree.subtrees else rt ∈ T₂.toBallTree.subtrees := by
    cases side
    · simpa using (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.2.1
    · simpa using (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.2.1
  have hdisj_lr : ∀ z, z ∈ lt.ptList → z ∈ rt.ptList → False := by
    cases side
    · exact (subtree_node_spec T₂ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact (subtree_node_spec T₁ (by simpa using hts.2.2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrt_mem : rt.pt ∈ (BallTree.node p r sl lt rt).ptList := by
    rw [BallTree.ptList_node]
    refine List.mem_append_right _ ?_
    cases side
    · exact (subtree_spec T₂ (by simpa using hrt_sub)).1
    · exact (subtree_spec T₁ (by simpa using hrt_sub)).1
  have hrt_ne_p : rt.pt ≠ p := by
    intro h
    cases side
    · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
      have hlt := T₂.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
      rw [hns.2.2.2.2.2.1, ← h] at hlt; exact lt_irrefl _ hlt
    · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
      have hlt := T₁.level_lt_parent rt.pt hns.2.2.1 hns.2.2.2.1
      rw [hns.2.2.2.2.2.1, ← h] at hlt; exact lt_irrefl _ hlt
  have hrt_unseen := inv.noncenter_unseen hdisj hact hnd hkind hrt_mem (by simpa using hrt_ne_p)
  have hrt_ne_root₁ : rt.pt ≠ T₁.root := by
    intro h; rw [h, inv.placed_root₁] at hrt_unseen; simp at hrt_unseen
  have h2sl_pos : (0 : ℝ) < (2 : ℝ) ^ sl := by positivity
  -- Telescoping contraction and strict priority decrease for `nL, nR, nC` vs `und`.
  have hteleL : dist nL.pt und.pt + nL.rad ≤ und.rad := by
    simp only [nL, hpt_u, hlt_pt, dist_self, zero_add, hrad_u]; exact hlt_rad
  have hteleR : dist nR.pt und.pt + nR.rad ≤ und.rad := by
    simp only [nR, hpt_u, hrad_u, hr_eq]
    rw [dist_comm]; linarith
  have hteleC : dist nC.pt und.pt + nC.rad ≤ und.rad := by
    simp only [nC, hpt_u, hrad_u, hr_eq]
    rw [dist_comm, zpow_add_one₀ (by norm_num)]; linarith
  have hprL : MergeNode.prioLt nL und := by
    rcases lt_or_eq_of_le hlt_rad with hlt | heq
    · exact MergeNode.prioLt_of_rad_lt (by simpa [nL, hrad_u] using hlt)
    · exact MergeNode.prioLt_of_rad_eq_same_kind (by simpa [nL, hrad_u] using heq)
        (by simp [nL, hkind]) (by simp only [nL, idL, inv.nodes_id uid und hnd]; exact huid_lt)
  have hprR : MergeNode.prioLt nR und :=
    MergeNode.prioLt_of_rad_lt (by simp only [nR, hrad_u, hr_eq]; linarith)
  have hprC : MergeNode.prioLt nC und :=
    MergeNode.prioLt_of_rad_lt (by
      dsimp only [nC]; rw [hrad_u, hr_eq, zpow_add_one₀ (by norm_num)]; linarith)
  -- Any old active `v ∈ st0.active` within conflict distance of `c` (with `htele`) is in `nbrs`.
  have hcov_nbrs : ∀ (c : MergeNode P), dist c.pt und.pt + c.rad ≤ und.rad →
      ∀ v ∈ st0.active, ∀ vnd, st1.nodes v = some vnd →
        dist c.pt vnd.pt ≤ c.rad + vnd.rad → v ∈ nbrs := by
    intro c htele v hv vnd hnv hdist
    have hv_act : v ∈ st.active := Finset.mem_of_mem_erase hv
    have hv_ne : v ≠ uid := (Finset.mem_erase.1 hv).1
    have hv_lt : v < st.nextId := inv.active_lt v hv_act
    have hnv_old : st.nodes v = some vnd := by
      simpa [st1, idL, idR, idC, Nat.ne_of_lt hv_lt,
        Nat.ne_of_lt (by omega : v < st.nextId + 1),
        Nat.ne_of_lt (by omega : v < st.nextId + 2)] using hnv
    have hd_uv : dist und.pt vnd.pt ≤ und.rad + vnd.rad := by
      have htri := dist_triangle und.pt c.pt vnd.pt
      rw [dist_comm und.pt c.pt] at htri
      linarith
    exact (inv.mem_outEdges_of_ready hact hdeg hnd hv_act hv_ne hnv_old hd_uv).2
  -- Graph wiring via 3 applications of `connectToSet_graph_step`.
  have her := inv.erase_ready_graph hact hdeg
  have hst0_lt : ∀ v ∈ st0.active, v < st.nextId := fun v hv ↦
    inv.active_lt v (Finset.mem_of_mem_erase hv)
  have hst1_old : ∀ id < st.nextId,
      st1.nodes id = st.nodes id ∧ st1.outEdges id = st.outEdges id ∧
      st1.inDeg id = st0.inDeg id := fun id hid ↦ by
    have h1 : id ≠ idL := by omega
    have h2 : id ≠ idR := by omega
    have h3 : id ≠ idC := by omega
    simp [st1, h1, h2, h3]
  have hnbrs_sub : nbrs ⊆ st0.active := inv.outEdges_sub_erase hact
  have hR_not1 : idR ∉ insert idL st0.active := fun h ↦ by
    rcases Finset.mem_insert.1 h with h1 | h2
    · omega
    · have := hst0_lt idR h2; omega
  have hC_not2 : idC ∉ insert idR (insert idL st0.active) := fun h ↦ by
    rcases Finset.mem_insert.1 h with h1 | h2
    · omega
    · rcases Finset.mem_insert.1 h2 with h3 | h4
      · omega
      · have := hst0_lt idC h4; omega
  have hC_not1 : idC ∉ insert idL st0.active := fun h ↦ hC_not2 (Finset.mem_insert_of_mem h)
  have hgL := connectToSet_graph_step st1 st0.active nbrs idL nL
    (fun h ↦ by have := hst0_lt idL h; omega) hnbrs_sub
    (by simp [st1]) (by simp [st1]) (by simp [st1])
    (fun u hu hmem ↦ by
      rw [(hst1_old u (hst0_lt u hu)).2.1, her.1 u hu idL] at hmem
      have := hst0_lt idL hmem.1; omega)
    (hcov_nbrs nL hteleL)
    (fun u hu v ↦ by
      rw [(hst1_old u (hst0_lt u hu)).2.1, her.1 u hu v]
      refine and_congr_right fun hv ↦ ?_
      rw [(hst1_old u (hst0_lt u hu)).1, (hst1_old v (hst0_lt v hv)).1])
    (fun v hv ↦ by
      rw [(hst1_old v (hst0_lt v hv)).2.2]
      exact (her.2 v hv).trans (by
        congr 1; ext u; simp only [Finset.mem_filter]
        exact and_congr_right fun hu ↦ by rw [(hst1_old u (hst0_lt u hu)).2.1]))
  have hgR := connectToSet_graph_step st2 (insert idL st0.active) (insert idL nbrs) idR nR
    hR_not1 (Finset.insert_subset_insert idL hnbrs_sub)
    (by rw [hf2.2.1]; simp [st1, show idR ≠ idL by omega])
    (by rw [(hgL.2.2 idR hR_not1).1]; simp [st1])
    (by rw [(hgL.2.2 idR hR_not1).2]; simp [st1])
    (fun u hu hmem ↦ hR_not1 ((hgL.1 u hu idR).1 hmem).1)
    (fun v hv vnd hnv hdist ↦ by
      rcases Finset.mem_insert.1 hv with rfl | hv0
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (hcov_nbrs nR hteleR v hv0 vnd (hf2.2.1 ▸ hnv) hdist))
    hgL.1 hgL.2.1
  have hgC := connectToSet_graph_step st3 (insert idR (insert idL st0.active))
    (insert idR (insert idL nbrs)) idC nC
    hC_not2 (Finset.insert_subset_insert idR (Finset.insert_subset_insert idL hnbrs_sub))
    (by rw [hf3.2.1, hf2.2.1]; simp [st1, show idC ≠ idL by omega, show idC ≠ idR by omega])
    (by rw [(hgR.2.2 idC hC_not2).1, (hgL.2.2 idC hC_not1).1]; simp [st1])
    (by rw [(hgR.2.2 idC hC_not2).2, (hgL.2.2 idC hC_not1).2]; simp [st1])
    (fun u hu hmem ↦ hC_not2 ((hgR.1 u hu idC).1 hmem).1)
    (fun v hv vnd hnv hdist ↦ by
      rcases Finset.mem_insert.1 hv with rfl | hv1
      · exact Finset.mem_insert_self ..
      · rcases Finset.mem_insert.1 hv1 with rfl | hv0
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (hcov_nbrs nC hteleC v hv0 vnd (hf2.2.1 ▸ hf3.2.1 ▸ hnv) hdist)))
    hgR.1 hgR.2.1
  have hst1_n_old : ∀ id < st.nextId, st1.nodes id = st.nodes id := fun id hid ↦
    (hst1_old id hid).1
  -- Helper: `activeTreeCount` increments by `+1` on `side` and is unchanged on `!side`.
  have htree_cnt :
      activeTreeCount st4 side = activeTreeCount st side + 1 ∧
      activeTreeCount st4 (!side) = activeTreeCount st (!side) := by
    let F (stx : MergeState P) (s : Bool) := stx.active.filter fun id ↦
      match stx.nodes id with
      | some ⟨_, _, _, .tree s' _⟩ => s' = s
      | _ => false
    have hside_eq : F st4 side = insert idR (insert idL ((F st side).erase uid)) := by
      ext id; simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, hact', hnodes]
      by_cases hL : id = idL
      · subst hL; simp [st1, nL]
      · by_cases hR : id = idR
        · subst hR; simp [st1, nR, show idR ≠ idL by omega]
        · by_cases hC : id = idC
          · subst hC
            have hna : idC ∉ st.active := fun h ↦ by have := inv.active_lt idC h; omega
            simp [st1, nC, show idC ≠ idL by omega, show idC ≠ idR by omega, hna]
          · simp only [st1, st0, Finset.mem_insert, Finset.mem_erase, hL, hR, hC, ↓reduceIte,
              false_or]
            tauto
    have hother_eq : F st4 (!side) = F st (!side) := by
      ext id; simp only [F, Finset.mem_filter, hact', hnodes]
      by_cases hL : id = idL
      · subst hL
        have hna : idL ∉ st.active := fun h ↦ by have := inv.active_lt idL h; omega
        simp [st1, nL, hna]
      · by_cases hR : id = idR
        · subst hR
          have hna : idR ∉ st.active := fun h ↦ by have := inv.active_lt idR h; omega
          simp [st1, nR, show idR ≠ idL by omega, hna]
        · by_cases hC : id = idC
          · subst hC
            have hna : idC ∉ st.active := fun h ↦ by have := inv.active_lt idC h; omega
            simp [st1, nC, show idC ≠ idL by omega, show idC ≠ idR by omega, hna]
          · by_cases hu : id = uid
            · rw [hu]
              have hnot : ¬ (match st.nodes uid with
                  | some ⟨_, _, _, .tree s' _⟩ => s' = !side | _ => false) := by
                cases und with | mk i pt rd k =>
                  simp only [hnd]; simp only at hkind; subst hkind; cases side <;> simp
              have hna' : uid ∉ st1.active := by
                simp [st1, st0, show uid ≠ idL by omega, show uid ≠ idR by omega,
                  show uid ≠ idC by omega]
              simp only [hna', false_and, false_iff, not_and]
              intro _; exact hnot
            · simp [st1, st0, hL, hR, hC, hu]
    have huid_mem : uid ∈ F st side := by
      simp only [F, Finset.mem_filter]
      refine ⟨hact, ?_⟩
      cases und with | mk i pt rd k =>
        simp only [hnd]; simp only at hkind; subst hkind; rfl
    have hidL_not : idL ∉ (F st side).erase uid := fun h ↦ by
      have := inv.active_lt idL (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1; omega
    have hidR_not : idR ∉ insert idL ((F st side).erase uid) := fun h ↦ by
      rcases Finset.mem_insert.1 h with h1 | h2
      · omega
      · have := inv.active_lt idR (Finset.mem_filter.1 (Finset.mem_of_mem_erase h2)).1; omega
    constructor
    · rw [activeTreeCount_eq, activeTreeCount_eq]
      change (F st4 side).card = (F st side).card + 1
      rw [hside_eq, Finset.card_insert_of_notMem hidR_not,
        Finset.card_insert_of_notMem hidL_not, Finset.card_erase_of_mem huid_mem]
      have hpos : 1 ≤ (F st side).card := Finset.card_pos.2 ⟨uid, huid_mem⟩
      omega
    · rw [activeTreeCount_eq, activeTreeCount_eq]
      change (F st4 (!side)).card = (F st (!side)).card
      rw [hother_eq]
  -- Helper: active tree partition helper for `side` (the split side) and `!side`.
  have hpart_split : ∀ x,
      (if side then x ∈ S₁ else x ∈ S₂) →
      ∃! id, id ∈ st4.active ∧
        ∃ nd bt, st4.nodes id = some nd ∧ nd.kind = .tree side bt ∧ x ∈ bt.ptList := by
    intro x hx
    have hold : ∃! id, id ∈ st.active ∧
        ∃ nd bt, st.nodes id = some nd ∧ nd.kind = .tree side bt ∧ x ∈ bt.ptList := by
      cases side
      · exact inv.active_tree_part₂ x (by simpa using hx)
      · exact inv.active_tree_part₁ x (by simpa using hx)
    obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq0⟩ := hold
    by_cases h0u : id0 = uid
    · subst h0u
      rw [hnd] at hnd0; have := Option.some.inj hnd0; subst this
      rw [hkind] at hk0; have hbt_eq := (MergeKind.tree.inj hk0).2; subst hbt_eq
      rw [BallTree.ptList_node, List.mem_append] at hx0
      rcases hx0 with hxl | hxr
      · refine ⟨idL, ⟨by rw [hact']; simp [st1], nL, lt, by rw [hnodes]; simp [st1], rfl, hxl⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
        rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨hne_u, hid_old⟩
        · dsimp [st1] at hnd'; simp only [show idC ≠ idL by omega, show idC ≠ idR by omega,
            ↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nC] at hk'
        · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'
          have := (MergeKind.tree.inj hk').2
          exact absurd (this ▸ hx') (hdisj_lr x hxl)
        · rfl
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [hst1_n_old id hid_lt] at hnd'
          exact absurd (huniq0 id ⟨hid_old, nd, bt, hnd', hk', hx'⟩) hne_u
      · refine ⟨idR, ⟨by rw [hact']; simp [st1], nR, rt,
          by rw [hnodes]; simp [st1, show idR ≠ idL by omega], rfl, hxr⟩, ?_⟩
        rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
        rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨hne_u, hid_old⟩
        · dsimp [st1] at hnd'; simp only [show idC ≠ idL by omega, show idC ≠ idR by omega,
            ↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nC] at hk'
        · rfl
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'
          have := (MergeKind.tree.inj hk').2
          exact absurd hxr (hdisj_lr x (this ▸ hx'))
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [hst1_n_old id hid_lt] at hnd'
          exact absurd (huniq0 id ⟨hid_old, nd, bt, hnd', hk', hx'⟩) hne_u
    · have hid0_lt : id0 < st.nextId := inv.active_lt id0 hid0
      refine ⟨id0, ⟨by rw [hact']; simp [st1, st0, h0u, hid0], nd0, bt0,
        by rw [hnodes, hst1_n_old id0 hid0_lt]; exact hnd0, hk0, hx0⟩, ?_⟩
      rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
      rw [hact'] at hid; rw [hnodes] at hnd'
      simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
      rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
      · dsimp [st1] at hnd'; simp only [show idC ≠ idL by omega, show idC ≠ idR by omega,
          ↓reduceIte, Option.some.injEq] at hnd'
        rw [← hnd'] at hk'; simp [nC] at hk'
      · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
          Option.some.injEq] at hnd'
        rw [← hnd'] at hk'
        have := (MergeKind.tree.inj hk').2
        have hxu : x ∈ (BallTree.node p r sl lt rt).ptList := by
          rw [BallTree.ptList_node]; exact List.mem_append_right _ (this ▸ hx')
        exact absurd (huniq0 uid ⟨hact, und, _, hnd, hkind, hxu⟩) (Ne.symm h0u)
      · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
        rw [← hnd'] at hk'
        have := (MergeKind.tree.inj hk').2
        have hxu : x ∈ (BallTree.node p r sl lt rt).ptList := by
          rw [BallTree.ptList_node]; exact List.mem_append_left _ (this ▸ hx')
        exact absurd (huniq0 uid ⟨hact, und, _, hnd, hkind, hxu⟩) (Ne.symm h0u)
      · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
        exact huniq0 id ⟨hid_old, nd, bt, hnd', hk', hx'⟩
  have hpart_other : ∀ x,
      (if (!side) then x ∈ S₁ else x ∈ S₂) →
      ∃! id, id ∈ st4.active ∧
        ∃ nd bt, st4.nodes id = some nd ∧ nd.kind = .tree (!side) bt ∧ x ∈ bt.ptList := by
    intro x hx
    have hold : ∃! id, id ∈ st.active ∧
        ∃ nd bt, st.nodes id = some nd ∧ nd.kind = .tree (!side) bt ∧ x ∈ bt.ptList := by
      cases side
      · exact inv.active_tree_part₁ x (by simpa using hx)
      · exact inv.active_tree_part₂ x (by simpa using hx)
    obtain ⟨id0, ⟨hid0, nd0, bt0, hnd0, hk0, hx0⟩, huniq0⟩ := hold
    have h0u : id0 ≠ uid := by
      intro h; subst h; rw [hnd] at hnd0; have := Option.some.inj hnd0; subst this
      rw [hkind] at hk0; have := (MergeKind.tree.inj hk0).1; cases side <;> simp at this
    refine ⟨id0, ⟨by rw [hact']; simp [st1, st0, h0u, hid0], nd0, bt0,
      by rw [hnodes, hst1_n_old id0 (inv.active_lt id0 hid0)]; exact hnd0, hk0, hx0⟩, ?_⟩
    rintro id ⟨hid, nd, bt, hnd', hk', hx'⟩
    rw [hact'] at hid; rw [hnodes] at hnd'
    simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
    rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
    · dsimp [st1] at hnd'; simp only [show idC ≠ idL by omega, show idC ≠ idR by omega,
        ↓reduceIte, Option.some.injEq] at hnd'
      rw [← hnd'] at hk'; simp [nC] at hk'
    · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
        Option.some.injEq] at hnd'
      rw [← hnd'] at hk'; have := (MergeKind.tree.inj hk').1; cases side <;> simp at this
    · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
      rw [← hnd'] at hk'; have := (MergeKind.tree.inj hk').1; cases side <;> simp at this
    · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
      exact huniq0 id ⟨hid_old, nd, bt, hnd', hk', hx'⟩
  -- Helper: replace active tree node `uid` by `idL` when preserving active tree centers.
  have htree_center_keep : ∀ tid ∈ st.active, ∀ tnd s bt,
      st.nodes tid = some tnd → tnd.kind = .tree s bt →
      ∃ tid' ∈ st4.active, ∃ tnd' s' bt',
        st4.nodes tid' = some tnd' ∧ tnd'.kind = .tree s' bt' ∧ tnd'.pt = tnd.pt := by
    intro tid htid tnd s bt htnd htk
    by_cases htu : tid = uid
    · subst htu; rw [hnd] at htnd; have := Option.some.inj htnd; subst this
      exact ⟨idL, by rw [hact']; simp [st1], nL, side, lt, by rw [hnodes]; simp [st1], rfl,
        by simp [nL, hlt_pt, hpt_u]⟩
    · exact ⟨tid, by rw [hact']; simp [st1, st0, htu, htid], tnd, s, bt,
        by rw [hnodes, hst1_n_old tid (inv.active_lt tid htid)]; exact htnd, htk, rfl⟩
  -- Construct `MergeInv` for `st4`.
  refine
    { nodes_dom := fun id ↦ by
        rw [hnext, hnodes]; dsimp [st1]
        split_ifs with hL hR hC
        · simp [hL, idL]
        · simp [hR, idR]
        · simp [hC, idC]
        · rw [← inv.nodes_dom id]; omega
      nodes_id := fun id nd h ↦ by
        rw [hnodes] at h; dsimp [st1] at h
        split_ifs at h with hL hR hC
        · subst hL; exact (Option.some.inj h).symm ▸ rfl
        · subst hR; exact (Option.some.inj h).symm ▸ rfl
        · subst hC; exact (Option.some.inj h).symm ▸ rfl
        · exact inv.nodes_id id nd h
      active_lt := fun id hid ↦ by
        rw [hnext]; rw [hact'] at hid
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, h⟩
        · omega
        · omega
        · omega
        · have := inv.active_lt id h; omega
      tree_sub := fun id nd s bt hnd' hk' ↦ by
        rw [hnodes] at hnd'; dsimp [st1] at hnd'
        split_ifs at hnd' with hL hR hC
        · have := Option.some.inj hnd'; subst this
          simp only [nL, MergeKind.tree.injEq] at hk'
          rcases hk' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hlt_sub⟩
        · have := Option.some.inj hnd'; subst this
          simp only [nR, MergeKind.tree.injEq] at hk'
          rcases hk' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hrt_sub⟩
        · have := Option.some.inj hnd'; subst this; simp [nC] at hk'
        · exact inv.tree_sub id nd s bt hnd' hk'
      active_tree_part₁ := fun x hx ↦ by
        cases side
        · exact hpart_other x (by simpa using hx)
        · exact hpart_split x (by simpa using hx)
      active_tree_part₂ := fun x hx ↦ by
        cases side
        · exact hpart_split x (by simpa using hx)
        · exact hpart_other x (by simpa using hx)
      placed_mem := by rw [hplvl]; exact inv.placed_mem
      placed_root₁ := by rw [hplvl]; exact inv.placed_root₁
      placed_ne_top := by rw [hplvl]; exact inv.placed_ne_top
      placed_has_active_tree := fun x l hl ↦ by
        rw [hplvl] at hl
        obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ := inv.placed_has_active_tree x l hl
        obtain ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'⟩ :=
          htree_center_keep tid htid tnd s bt htnd htk
        exact ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'.trans htpt⟩
      cand_spec := fun id nd k hnd' hk' ↦ by
        rw [hnodes] at hnd'; dsimp [st1] at hnd'
        split_ifs at hnd' with hL hR hC
        · have := Option.some.inj hnd'; subst this; simp [nL] at hk'
        · have := Option.some.inj hnd'; subst this; simp [nR] at hk'
        · have := Option.some.inj hnd'; subst this
          simp only [nC, MergeKind.cand.injEq] at hk'; subst hk'
          refine ⟨rfl, ?_, hrt_ne_root₁, ?_⟩
          · cases side
            · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
              have hfl := hkFloor_lvl₂ rt.pt hns.2.2.1 hns.2.2.2.1
              have hsl : T₂.intLevel rt.pt = sl := by
                have hcoe := T₂.coe_intLevel hns.2.2.1 hns.2.2.2.1
                rw [hns.2.2.2.2.1] at hcoe; exact WithTop.coe_inj.1 hcoe
              omega
            · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
              have hfl := hkFloor_lvl₁ rt.pt hns.2.2.1 hns.2.2.2.1
              have hsl : T₁.intLevel rt.pt = sl := by
                have hcoe := T₁.coe_intLevel hns.2.2.1 hns.2.2.2.1
                rw [hns.2.2.2.2.1] at hcoe; exact WithTop.coe_inj.1 hcoe
              omega
          · cases side
            · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
              exact Or.inr ⟨hns.2.2.1, by rw [hns.2.2.2.2.1]; simp⟩
            · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
              exact Or.inl ⟨hns.2.2.1, by rw [hns.2.2.2.2.1]; simp⟩
        · exact inv.cand_spec id nd k hnd' hk'
      active_cand_unplaced := fun id hid nd k hnd' hk' ↦ by
        rw [hplvl]; rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd']; exact hrt_unseen.2.1
        · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nR] at hk'
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nL] at hk'
        · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
          exact inv.active_cand_unplaced id hid_old nd k hnd' hk'
      active_cand_inj := fun id₁ h1 id₂ h2 nd₁ nd₂ k₁ k₂ hn1 hn2 hk1 hk2 hpt ↦ by
        have hcand_case : ∀ id ∈ st4.active, ∀ nd k, st4.nodes id = some nd → nd.kind = .cand k →
            (id = idC ∧ nd = nC) ∨ (id ∈ st.active ∧ st.nodes id = some nd) := by
          intro id hid nd k hnd' hk'
          rw [hact'] at hid; rw [hnodes] at hnd'
          simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
          rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
          · dsimp [st1] at hnd'
            simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
              Option.some.injEq] at hnd'
            exact Or.inl ⟨rfl, hnd'.symm⟩
          · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
              Option.some.injEq] at hnd'
            rw [← hnd'] at hk'; simp [nR] at hk'
          · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
            rw [← hnd'] at hk'; simp [nL] at hk'
          · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
            exact Or.inr ⟨hid_old, hnd'⟩
        rcases hcand_case id₁ h1 nd₁ k₁ hn1 hk1 with ⟨rfl, rfl⟩ | ⟨h1o, hn1o⟩
        · rcases hcand_case id₂ h2 nd₂ k₂ hn2 hk2 with ⟨rfl, _⟩ | ⟨h2o, hn2o⟩
          · rfl
          · exact absurd hpt.symm (hrt_unseen.2.2.2 id₂ h2o nd₂ k₂ hn2o hk2)
        · rcases hcand_case id₂ h2 nd₂ k₂ hn2 hk2 with ⟨rfl, rfl⟩ | ⟨h2o, hn2o⟩
          · exact absurd hpt (hrt_unseen.2.2.2 id₁ h1o nd₁ k₁ hn1o hk1)
          · exact inv.active_cand_inj id₁ h1o id₂ h2o nd₁ nd₂ k₁ k₂ hn1o hn2o hk1 hk2 hpt
      active_cand_has_tree := fun id hid nd k hnd' hk' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd']
          exact ⟨idR, by rw [hact']; simp [st1], nR, side, rt,
            by rw [hnodes]; simp [st1, show idR ≠ idL by omega], rfl, rfl⟩
        · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nR] at hk'
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nL] at hk'
        · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
          obtain ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩ :=
            inv.active_cand_has_tree id hid_old nd k hnd' hk'
          obtain ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'⟩ :=
            htree_center_keep tid htid tnd s bt htnd htk
          exact ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'.trans htpt⟩
      unblocked_cand_lvl := fun id hid nd k hnd' hk' hlb' ↦ by
        rw [hlb] at hlb'; rw [hact'] at hid; rw [hnodes] at hnd'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk' ⊢; simp only [nC, MergeKind.cand.injEq] at hk'; subst hk'
          cases side
          · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
            exact Or.inr (Or.inr ⟨hns.2.2.1, by rw [hns.2.2.2.2.1]; simp⟩)
          · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
            exact Or.inr (Or.inl ⟨hns.2.2.1, by rw [hns.2.2.2.2.1]; simp⟩)
        · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nR] at hk'
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nL] at hk'
        · rw [hst1_n_old id (inv.active_lt id hid_old)] at hnd'
          exact inv.unblocked_cand_lvl id hid_old nd k hnd' hk' hlb'
      point_status := fun x hx ↦ by
        rcases inv.point_status x hx with hpl | ⟨cid, hcid, cnd, k, hcnd, hck, hpt⟩ |
          ⟨tid, htid, tnd, s, p', r', sl', lt', rt', htnd, htk, hxmem, hxne⟩
        · exact Or.inl (by rw [hplvl]; exact hpl)
        · have hcne : cid ≠ uid := by
            intro h; subst h; rw [hnd] at hcnd
            have := Option.some.inj hcnd; subst this; rw [hkind] at hck; simp at hck
          exact Or.inr (Or.inl ⟨cid, by rw [hact']; simp [st1, st0, hcne, hcid], cnd, k,
            by rw [hnodes, hst1_n_old cid (inv.active_lt cid hcid)]; exact hcnd, hck, hpt⟩)
        · by_cases htu : tid = uid
          · subst htu; rw [hnd] at htnd; have := Option.some.inj htnd; subst this
            rw [hkind] at htk
            rcases MergeKind.tree.inj htk with ⟨rfl, hbt_eq⟩
            rcases BallTree.node.inj hbt_eq with ⟨rfl, rfl, rfl, rfl, rfl⟩
            rw [BallTree.ptList_node, List.mem_append] at hxmem
            rcases hxmem with hxl | hxr
            · cases hlt_c : lt with
              | leaf q =>
                rw [hlt_c, BallTree.ptList_leaf, List.mem_singleton] at hxl
                have hqp : q = p := by rw [← hlt_pt, hlt_c, BallTree.pt_leaf]
                exact absurd (hxl.trans hqp) hxne
              | node p2 r2 sl2 lt2 rt2 =>
                have hp2 : p2 = p := by rw [← hlt_pt, hlt_c, BallTree.pt_node]
                exact Or.inr (Or.inr ⟨idL, by rw [hact']; simp [st1], nL, side, p2, r2, sl2,
                  lt2, rt2, by rw [hnodes]; simp [st1], by simp [nL, hlt_c], hlt_c ▸ hxl,
                  hp2 ▸ hxne⟩)
            · by_cases hxrt : x = rt.pt
              · exact Or.inr (Or.inl ⟨idC, by rw [hact']; simp [st1], nC, sl + 1,
                  by rw [hnodes]; simp [st1, show idC ≠ idL by omega, show idC ≠ idR by omega],
                  rfl, hxrt.symm⟩)
              · cases hrt_c : rt with
                | leaf q =>
                  rw [hrt_c, BallTree.ptList_leaf, List.mem_singleton] at hxr
                  rw [hrt_c, BallTree.pt_leaf] at hxrt
                  exact absurd hxr hxrt
                | node p2 r2 sl2 lt2 rt2 =>
                  rw [hrt_c, BallTree.pt_node] at hxrt
                  exact Or.inr (Or.inr ⟨idR, by rw [hact']; simp [st1], nR, side, p2, r2, sl2,
                    lt2, rt2, by rw [hnodes]; simp [st1, show idR ≠ idL by omega],
                    by simp [nR, hrt_c], hrt_c ▸ hxr, hxrt⟩)
          · exact Or.inr (Or.inr ⟨tid, by rw [hact']; simp [st1, st0, htu, htid], tnd, s,
              p', r', sl', lt', rt',
              by rw [hnodes, hst1_n_old tid (inv.active_lt tid htid)]; exact htnd,
              htk, hxmem, hxne⟩)
      spawn_spec := fun id nd pid hnd' hsp' ↦ by
        rw [hnodes] at hnd'; rw [hsp] at hsp'; dsimp [st1] at hnd' hsp'
        have huid_na : uid ∉ st4.active := by
          rw [hact']; simp [st1, st0, show uid ≠ idL by omega, show uid ≠ idR by omega,
            show uid ≠ idC by omega]
        have huid_nd : st4.nodes uid = some und := by
          rw [hnodes, hst1_n_old uid huid_lt]; exact hnd
        by_cases hL : id = idL
        · subst hL; simp only [↓reduceIte, Option.some.injEq, true_or] at hnd' hsp'
          subst hnd'; subst hsp'
          exact ⟨huid_lt, huid_na, und, huid_nd, hteleL, hprL⟩
        · by_cases hR : id = idR
          · subst hR
            simp only [show idR ≠ idL by omega, ↓reduceIte, Option.some.injEq,
              true_or, or_true] at hnd' hsp'
            subst hnd'; subst hsp'
            exact ⟨by omega, huid_na, und, huid_nd, hteleR, hprR⟩
          · by_cases hC : id = idC
            · subst hC
              simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
                Option.some.injEq, or_true] at hnd' hsp'
              subst hnd'; subst hsp'
              exact ⟨by omega, huid_na, und, huid_nd, hteleC, hprC⟩
            · simp only [hL, hR, hC, or_self, ↓reduceIte] at hnd' hsp'
              obtain ⟨hplt, hpna, pnd, hnp, htele, hpr⟩ := inv.spawn_spec id nd pid hnd' hsp'
              have hid_lt : id < st.nextId := (inv.nodes_dom id).2 (by simp [hnd'])
              have hpid_lt : pid < st.nextId := lt_trans hplt hid_lt
              have hpna' : pid ∉ st4.active := by
                rw [hact']; simp [st1, st0, show pid ≠ idL by omega, show pid ≠ idR by omega,
                  show pid ≠ idC by omega, hpna]
              exact ⟨hplt, hpna', pnd, by rw [hnodes, hst1_n_old pid hpid_lt]; exact hnp,
                htele, hpr⟩
      spawn_some := fun id h3 hlt ↦ by
        rw [hnext] at hlt; rw [hsp]; dsimp [st1]
        split_ifs
        · simp
        · exact inv.spawn_some id h3 (by omega)
      outEdges_iff := by rw [hact']; exact hgC.1
      inDeg_eq := by rw [hact']; exact hgC.2.1
      past_pop_prio := past_pop_prio_step inv hact hdeg hnd
        (fun id hid ↦ by rw [hnodes]; exact hst1_n_old id hid)
        (fun p hlt hna ↦ by
          rw [hnext] at hlt; rw [hact'] at hna
          simp only [st1, st0, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hna
          by_cases hpu : p = uid
          · exact Or.inl hpu
          · exact Or.inr ⟨by omega, fun h ↦ hna.2.2.2 hpu h⟩)
        (fun v hv ↦ by
          rw [hact'] at hv; simp only [st1, st0, Finset.mem_insert] at hv
          rcases hv with rfl | rfl | rfl | hv0
          · exact Or.inr ⟨nC, by rw [hnodes]; simp [st1, show idC ≠ idL by omega,
              show idC ≠ idR by omega], hteleC, hprC⟩
          · exact Or.inr ⟨nR, by rw [hnodes]; simp [st1, show idR ≠ idL by omega], hteleR, hprR⟩
          · exact Or.inr ⟨nL, by rw [hnodes]; simp [st1], hteleL, hprL⟩
          · exact Or.inl hv0)
      placed_parent_spec := by rw [hplvl, hppar]; exact inv.placed_parent_spec
      placed_packing := by rw [hplvl]; exact inv.placed_packing
      placed_ch_nodup := by rw [hpch]; exact inv.placed_ch_nodup
      placed_ch_mem := by rw [hpch, hplvl, hppar]; exact inv.placed_ch_mem
      placed_ch_sorted := by rw [hpch, hplvl]; exact inv.placed_ch_sorted
      steps_eq := by
        rw [hsteps, hplog, List.map_cons, List.sum_cons, inv.steps_eq]; omega
      lastBlocker_spec := fun y a kPrev hlb' ↦ by
        rw [hlb] at hlb'
        obtain ⟨hne, ⟨tid, htid, tnd, s, bt, htnd, htk, htpt⟩, h1, h2, h3,
          ⟨pid, hplt, hpna, pnd, hnp, hppt, hpk, hprad⟩, h4, h5⟩ :=
          inv.lastBlocker_spec y a kPrev hlb'
        obtain ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'⟩ :=
          htree_center_keep tid htid tnd s bt htnd htk
        refine ⟨hne, ⟨tid', htid', tnd', s', bt', htnd', htk', hpt'.trans htpt⟩,
          by rw [hplvl]; exact h1, h2, h3,
          ⟨pid, by rw [hnext]; omega, by
            rw [hact']; simp [st1, st0, show pid ≠ idL by omega, show pid ≠ idR by omega,
              show pid ≠ idC by omega, hpna],
            pnd, by rw [hnodes, hst1_n_old pid hplt]; exact hnp, hppt, hpk, hprad⟩, ?_,
          by rw [hplvl]; exact h5⟩
        intro cid hcid cnd k hcnd hck hpt
        rw [hact'] at hcid; rw [hnodes] at hcnd
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hcid
        rcases hcid with rfl | rfl | rfl | ⟨_, hc_old⟩
        · dsimp [st1] at hcnd
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hcnd
          rw [← hcnd] at hpt; simp only [nC] at hpt
          rw [← hpt, hrt_unseen.2.2.1] at hlb'; simp at hlb'
        · dsimp [st1] at hcnd; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hcnd
          rw [← hcnd] at hck; simp [nR] at hck
        · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
          rw [← hcnd] at hck; simp [nL] at hck
        · rw [hst1_n_old cid (inv.active_lt cid hc_old)] at hcnd
          exact h4 cid hc_old cnd k hcnd hck hpt
      firstBlockLog_nodup := by rw [hfb]; exact inv.firstBlockLog_nodup
      firstBlockLog_mem := by rw [hfb, hlb]; exact inv.firstBlockLog_mem
      firstBlockLog_sub := by rw [hfb]; exact inv.firstBlockLog_sub
      reblockLog_nodup := by rw [hrb]; exact inv.reblockLog_nodup
      reblockLog_lt_active := fun y k b hmem cid hcid cnd k' hcnd hck hpt ↦ by
        rw [hrb] at hmem; rw [hact'] at hcid; rw [hnodes] at hcnd
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hcid
        rcases hcid with rfl | rfl | rfl | ⟨_, hc_old⟩
        · dsimp [st1] at hcnd
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hcnd
          rw [← hcnd] at hpt; simp only [nC] at hpt
          have hlb_some : st.lastBlocker y ≠ none := (inv.reblockLog_spec y k b hmem).1
          rw [← hpt, hrt_unseen.2.2.1] at hlb_some; exact absurd rfl hlb_some
        · dsimp [st1] at hcnd; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hcnd
          rw [← hcnd] at hck; simp [nR] at hck
        · dsimp [st1] at hcnd; simp only [↓reduceIte, Option.some.injEq] at hcnd
          rw [← hcnd] at hck; simp [nL] at hck
        · rw [hst1_n_old cid (inv.active_lt cid hc_old)] at hcnd
          exact inv.reblockLog_lt_active y k b hmem cid hc_old cnd k' hcnd hck hpt
      reblockLog_spec := by rw [hrb, hlb, hplvl]; exact inv.reblockLog_spec
      popped_count_eq := by
        rw [hplog, List.length_cons, hfb, hrb, inv.popped_count_eq]
        have hpl_eq : placedNonRootCount S₁ S₂ T₁.root st4 =
            placedNonRootCount S₁ S₂ T₁.root st := by
          rw [placedNonRootCount_eq, placedNonRootCount_eq, hplvl]
        rw [hpl_eq]
        have hpos := inv.activeTreeCount_pos
        cases side
        · simp only [Bool.not_false] at htree_cnt
          rw [htree_cnt.1, htree_cnt.2]; omega
        · simp only [Bool.not_true] at htree_cnt
          rw [htree_cnt.1, htree_cnt.2]; omega
      level_coverage_status := fun z k hz ↦ by
        rcases inv.level_coverage_status z k hz with h1 | ⟨cid, hcid, cnd, k', hcnd, hck, hpt, hk⟩ |
          ⟨tid, htid, tnd, s, bt, htnd, htk, hzmem, hzne, hrad, hdist⟩
        · exact Or.inl (by rw [hplvl]; exact h1)
        · have hcne : cid ≠ uid := by
            intro h; subst h; rw [hnd] at hcnd
            have := Option.some.inj hcnd; subst this; rw [hkind] at hck; simp at hck
          exact Or.inr (Or.inl ⟨cid, by rw [hact']; simp [st1, st0, hcne, hcid], cnd, k',
            by rw [hnodes, hst1_n_old cid (inv.active_lt cid hcid)]; exact hcnd, hck, hpt, hk⟩)
        · by_cases htu : tid = uid
          · subst htu; rw [hnd] at htnd; have := Option.some.inj htnd; subst this
            rw [hkind] at htk; rcases MergeKind.tree.inj htk with ⟨rfl, rfl⟩
            rw [BallTree.ptList_node, List.mem_append] at hzmem
            rw [BallTree.pt_node] at hzne
            rw [BallTree.rad_node, hr_eq] at hrad
            have hk_le_sl : k ≤ sl + 1 := by
              by_contra hgt; push Not at hgt
              have hpow : (2 : ℝ) ^ (sl + 2) ≤ (2 : ℝ) ^ k :=
                zpow_le_zpow_right₀ (by norm_num) (by omega)
              rw [zpow_add₀ (by norm_num)] at hpow; norm_num at hpow
              linarith
            -- Helper: if `z ∈ bt'.ptList`, `z ≠ bt'.pt`, `bt' ∈ T_side.toBallTree.subtrees`,
            -- then `16 * 2^k ≤ bt'.rad` and `dist bt'.pt z < bt'.rad / 4`.
            have hsub_cov : ∀ (bt' : BallTree P),
                (if side then bt' ∈ T₁.toBallTree.subtrees else bt' ∈ T₂.toBallTree.subtrees) →
                z ∈ bt'.ptList → z ≠ bt'.pt →
                16 * (2 : ℝ) ^ k ≤ bt'.rad ∧ dist bt'.pt z < bt'.rad / 4 := by
              intro bt' hbt' hz' hzne'
              cases hbtc : bt' with
              | leaf q =>
                rw [hbtc, BallTree.ptList_leaf, List.mem_singleton] at hz'
                rw [hbtc, BallTree.pt_leaf] at hzne'; exact absurd hz' hzne'
              | node p2 r2 sl2 lt2 rt2 =>
                rw [hbtc] at hbt' hz' hzne'
                rw [BallTree.pt_node] at hzne'
                rw [BallTree.pt_node, BallTree.rad_node]
                cases side
                · have hns := subtree_node_spec T₂ (by simpa using hbt')
                  have hzS2 : z ∈ S₂ := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz').1
                  have hz_info := hns.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz' hzne'
                  have hk_lev : ((k - 1 : ℤ) : WithTop ℤ) ≤ T₂.level z := by
                    rcases hz with ⟨hz1, _, _⟩ | ⟨_, _, hlev⟩ | ⟨rfl, _⟩
                    · exact absurd hzS2 (Finset.disjoint_left.1 hdisj hz1)
                    · exact hlev
                    · exact absurd rfl hz_info.1
                  have hk_le2 : k - 1 ≤ sl2 := WithTop.coe_le_coe.1 (hk_lev.trans hz_info.2)
                  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (sl2 + 1) :=
                    zpow_le_zpow_right₀ (by norm_num) (by omega)
                  rw [zpow_add_one₀ (by norm_num)] at hpow
                  have hd := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz').2
                  rw [hns.1]; constructor <;> linarith
                · have hns := subtree_node_spec T₁ (by simpa using hbt')
                  have hzS1 : z ∈ S₁ := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz').1
                  have hz_info := hns.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz' hzne'
                  have hk_lev : ((k - 1 : ℤ) : WithTop ℤ) ≤ T₁.level z := by
                    rcases hz with ⟨_, _, hlev⟩ | ⟨hz2, _, _⟩ | ⟨rfl, _⟩
                    · exact hlev
                    · exact absurd hz2 (Finset.disjoint_left.1 hdisj hzS1)
                    · exact absurd T₂.root_mem (Finset.disjoint_left.1 hdisj hzS1)
                  have hk_le2 : k - 1 ≤ sl2 := WithTop.coe_le_coe.1 (hk_lev.trans hz_info.2)
                  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (sl2 + 1) :=
                    zpow_le_zpow_right₀ (by norm_num) (by omega)
                  rw [zpow_add_one₀ (by norm_num)] at hpow
                  have hd := (hns.2.2.2.2.2.2.2.2.2.2.2.2.1 z hz').2
                  rw [hns.1]; constructor <;> linarith
            rcases hzmem with hzl | hzr
            · have hcov := hsub_cov lt hlt_sub hzl (hlt_pt ▸ hzne)
              exact Or.inr (Or.inr ⟨idL, by rw [hact']; simp [st1], nL, side, lt,
                by rw [hnodes]; simp [st1], rfl, hzl, hlt_pt ▸ hzne, hcov.1, hcov.2⟩)
            · by_cases hzrt : z = rt.pt
              · exact Or.inr (Or.inl ⟨idC, by rw [hact']; simp [st1], nC, sl + 1,
                  by rw [hnodes]; simp [st1, show idC ≠ idL by omega, show idC ≠ idR by omega],
                  rfl, hzrt.symm, hk_le_sl⟩)
              · have hcov := hsub_cov rt hrt_sub hzr hzrt
                exact Or.inr (Or.inr ⟨idR, by rw [hact']; simp [st1], nR, side, rt,
                  by rw [hnodes]; simp [st1, show idR ≠ idL by omega], rfl, hzr, hzrt,
                  hcov.1, hcov.2⟩)
          · exact Or.inr (Or.inr ⟨tid, by rw [hact']; simp [st1, st0, htu, htid], tnd, s, bt,
              by rw [hnodes, hst1_n_old tid (inv.active_lt tid htid)]; exact htnd, htk,
              hzmem, hzne, hrad, hdist⟩)
      placed_from_popped_cand := fun c kc hl ↦ by
        rw [hplvl] at hl
        obtain ⟨pid, hplt, hpna, pnd, hnp, hppt, hpk, hprad⟩ :=
          inv.placed_from_popped_cand c kc hl
        exact ⟨pid, by rw [hnext]; omega, by
          rw [hact']; simp [st1, st0, show pid ≠ idL by omega, show pid ≠ idR by omega,
            show pid ≠ idC by omega, hpna],
          pnd, by rw [hnodes, hst1_n_old pid hplt]; exact hnp, hppt, hpk, hprad⟩
      spawn_tree_child := fun id hid nd s bt pid hnd' hk' hsp' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'; rw [hsp] at hsp'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd'
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nC] at hk'
        · dsimp [st1] at hnd' hsp'
          simp only [show idR ≠ idL by omega, ↓reduceIte, Option.some.injEq,
            true_or, or_true] at hnd' hsp'
          rw [← hnd'] at hk'; rcases MergeKind.tree.inj hk' with ⟨rfl, rfl⟩; subst hsp'
          exact ⟨und, .node p r sl lt rt, by rw [hnodes, hst1_n_old uid huid_lt]; exact hnd,
            hkind, sl, lt, rt, by simp [BallTree.pt_node, BallTree.rad_node], Or.inr rfl⟩
        · dsimp [st1] at hnd' hsp'
          simp only [↓reduceIte, Option.some.injEq, true_or] at hnd' hsp'
          rw [← hnd'] at hk'; rcases MergeKind.tree.inj hk' with ⟨rfl, rfl⟩; subst hsp'
          exact ⟨und, .node p r sl lt rt, by rw [hnodes, hst1_n_old uid huid_lt]; exact hnd,
            hkind, sl, lt, rt, by simp [BallTree.pt_node, BallTree.rad_node], Or.inl rfl⟩
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [hst1_n_old id hid_lt] at hnd'
          have hsp_old : st.spawnParent id = some pid := by
            simpa [st1, show id ≠ idL by omega, show id ≠ idR by omega,
              show id ≠ idC by omega] using hsp'
          obtain ⟨pnd, pbt, hnp, hpk, rest⟩ :=
            inv.spawn_tree_child id hid_old nd s bt pid hnd' hk' hsp_old
          have hplt : pid < st.nextId := (inv.nodes_dom pid).2 (by simp [hnp])
          exact ⟨pnd, pbt, by rw [hnodes, hst1_n_old pid hplt]; exact hnp, hpk, rest⟩
      spawn_cand_lvl := fun id hid nd k pid hnd' hk' hsp' ↦ by
        rw [hact'] at hid; rw [hnodes] at hnd'; rw [hsp] at hsp'
        simp only [st1, st0, Finset.mem_insert, Finset.mem_erase] at hid
        rcases hid with rfl | rfl | rfl | ⟨_, hid_old⟩
        · dsimp [st1] at hnd' hsp'
          simp only [show idC ≠ idL by omega, show idC ≠ idR by omega, ↓reduceIte,
            Option.some.injEq, or_true] at hnd' hsp'
          subst hnd'; subst hsp'
          refine ⟨und, by rw [hnodes, hst1_n_old uid huid_lt]; exact hnd, ?_⟩
          cases side
          · have hns := subtree_node_spec T₂ (by simpa using hts.2.2)
            refine Or.inr ⟨hns.2.2.1, fun l hl ↦ ?_⟩
            rw [hns.2.2.2.2.1] at hl
            have hsl : sl = l := WithTop.coe_inj.1 hl
            rw [hrad_u, hr_eq, hsl]; linarith
          · have hns := subtree_node_spec T₁ (by simpa using hts.2.2)
            refine Or.inl ⟨hns.2.2.1, fun l hl ↦ ?_⟩
            rw [hns.2.2.2.2.1] at hl
            have hsl : sl = l := WithTop.coe_inj.1 hl
            rw [hrad_u, hr_eq, hsl]; linarith
        · dsimp [st1] at hnd'; simp only [show idR ≠ idL by omega, ↓reduceIte,
            Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nR] at hk'
        · dsimp [st1] at hnd'; simp only [↓reduceIte, Option.some.injEq] at hnd'
          rw [← hnd'] at hk'; simp [nL] at hk'
        · have hid_lt : id < st.nextId := inv.active_lt id hid_old
          rw [hst1_n_old id hid_lt] at hnd'
          have hsp_old : st.spawnParent id = some pid := by
            simpa [st1, show id ≠ idL by omega, show id ≠ idR by omega,
              show id ≠ idC by omega] using hsp'
          obtain ⟨pnd, hnp, rest⟩ :=
            inv.spawn_cand_lvl id hid_old nd k pid hnd' hk' hsp_old
          have hplt : pid < st.nextId := (inv.nodes_dom pid).2 (by simp [hnp])
          exact ⟨pnd, by rw [hnodes, hst1_n_old pid hplt]; exact hnp, rest⟩ }

end Papers.arxiv_2603_22500
