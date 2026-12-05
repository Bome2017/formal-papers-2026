module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckCluster

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Promote and Split Operations on Regime 1 `ClusterForest N`

Implements and proves the exact correctness and `O(z)` step bounds of the local cluster
maintenance primitives on `ClusterForest N`:

- **`ClusterForest.promote` & `ClusterForest.promote_spec`**: promotes a dormant tiny component
  into a fresh active cluster in `≤ z` steps without changing `pairCount`.
- **`ClusterForest.splitCluster` & `ClusterForest.splitCluster_spec`**: splits an active cluster
  via local BFS on `≤ 3 * z` vertices (using `eqvGen_delete_one_edge` without acyclicity) and
  updates `pairCount` in `≤ 60 * z + 1` steps.
- **`ClusterForest.CoreInv`**: the shared structural invariant (without step/cluster-count caps
  or `comp_ok`) preserved by `promote` and `splitCluster` and consumed by
  `DynamicDyckClusterUpdate`.
-/

namespace Papers.arxiv_2602_23401

public section

/-- Promote the dormant component containing `v` into a fresh active cluster (`O(z)` steps). -/
@[expose] def ClusterForest.promote {N : ℕ} (cf : ClusterForest N) (v : Fin (N + 2 * cf.m₀)) :
    ClusterForest N × ℕ :=
  let r := cf.baseComp v
  let vs := cf.dormantVerts r
  let es := cf.dormantEdges r
  let cid := cf.numClusters
  let active := (cf.clusterOf v).isSome
  ({ cf with
      numClusters := if active then cf.numClusters else cid + 1
      clusterOf := if active then cf.clusterOf else
        vs.foldl (fun f w ↦ fun x ↦ if x = w then some cid else f x) cf.clusterOf
      clusterVerts := if active then cf.clusterVerts else
        fun c ↦ if c = cid then vs else cf.clusterVerts c
      clusterEdges := if active then cf.clusterEdges else
        fun c ↦ if c = cid then es else cf.clusterEdges c
      dormantVerts := if active then cf.dormantVerts else
        fun w ↦ if w = r then [] else cf.dormantVerts w
      dormantEdges := if active then cf.dormantEdges else
        fun w ↦ if w = r then [] else cf.dormantEdges w },
    if active then 1 else vs.length + 1)

/-- Local-BFS split of active cluster `c` after deleting an original edge `(d₁, d₂)` (`O(z)`
steps). -/
@[expose] def ClusterForest.splitCluster {N : ℕ} (cf : ClusterForest N) (c : ℕ)
    (d₁ : Fin (N + 2 * cf.m₀)) : ClusterForest N × ℕ :=
  let liveAdj := dartLiveAdj cf.chainNbrs cf.origAlive
  let treeEdges' := (cf.clusterEdges c).filter fun e ↦ decide (e.2 ∈ liveAdj e.1)
  let vs := cf.clusterVerts c
  let k := vs.length
  let enc : Fin (N + 2 * cf.m₀) → Option (Fin k) :=
    (List.finRange k).foldl (fun f i ↦ fun x ↦ if x = vs[i] then some i else f x) (fun _ ↦ none)
  let locEdges : List (Fin k × Fin k) :=
    treeEdges'.filterMap fun e ↦
      match enc e.1, enc e.2 with
      | some i, some j => some (i, j)
      | _, _ => none
  let bfsLoc := bfsSpanningForest locEdges
  let r₁? := (enc d₁).map bfsLoc.comp
  let inA : Fin (N + 2 * cf.m₀) → Bool := fun w ↦
    match enc w, r₁? with
    | some i, some r₁ => decide (bfsLoc.comp i = r₁)
    | _, _ => true
  let vertsA := vs.filter inA
  let vertsB := vs.filter fun w ↦ !inA w
  let edgesA := treeEdges'.filter fun e ↦ inA e.1
  let edgesB := treeEdges'.filter fun e ↦ !inA e.1
  let baseSteps := 3 * (cf.clusterEdges c).length + k + treeEdges'.length + bfsLoc.steps +
    2 * k + 2 * treeEdges'.length
  let cNew := cf.numClusters
  let clusterOf' := vertsB.foldl
    (fun f w ↦ fun x ↦ if x = w then some cNew else f x) cf.clusterOf
  let pc' := vertsB.foldl (fun pc a ↦
    (liveAdj a).foldl (fun pc1 b ↦
      match cf.clusterOf b with
      | some c' =>
        if c' ≠ c then
          fun x y ↦
            if (x = c ∧ y = c') ∨ (x = c' ∧ y = c) then pc1 x y - 1
            else if (x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew) then pc1 x y + 1
            else pc1 x y
        else if clusterOf' b = some c then
          fun x y ↦
            if (x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew) then pc1 x y + 1
            else pc1 x y
        else pc1
      | none => pc1) pc) cf.pairCount
  ({ cf with
      numClusters := if vertsB.isEmpty then cf.numClusters else cNew + 1
      clusterOf := if vertsB.isEmpty then cf.clusterOf else clusterOf'
      clusterVerts := if vertsB.isEmpty then cf.clusterVerts else
        fun a ↦ if a = cNew then vertsB else if a = c then vertsA else cf.clusterVerts a
      clusterEdges := if vertsB.isEmpty then
        (fun a ↦ if a = c then edgesA else cf.clusterEdges a)
        else (fun a ↦ if a = cNew then edgesB else if a = c then edgesA else cf.clusterEdges a)
      pairCount := if vertsB.isEmpty then cf.pairCount else pc' },
    if vertsB.isEmpty then baseSteps + 1 else baseSteps + vertsB.length + 3 * vertsB.length + 1)

/-! ### Core invariant and helper lemmas -/

/-- Structural invariant of `ClusterForest N` excluding step/cluster caps and `comp_ok`. -/
structure ClusterForest.CoreInv {N : ℕ} (cf : ClusterForest N) : Prop where
  z_pos : 1 ≤ cf.z
  z_le : cf.z ≤ 3 * N * (5 * Nat.inverseAckermann (6 * N) + 6)
  chain_eq : cf.chainNbrs = (buildChainNbrs cf.edgeAt).1
  edgeAt_can : ∀ i : Fin cf.m₀, (cf.edgeAt i).1.1 ≤ (cf.edgeAt i).2.1
  edgeAt_inj : Function.Injective cf.edgeAt
  origIdx_spec : ∀ x y i, cf.origIdx x y = some i ↔ cf.edgeAt i = (x, y)
  adj_iff : ∀ x y : Fin N, cf.adj x y = true ↔
    (∃ i : Fin cf.m₀, cf.origAlive i = true ∧ cf.edgeAt i = (x, y)) ∨ (x, y) ∈ cf.deltaEdges
  delta_disj : ∀ i : Fin cf.m₀, cf.origAlive i = true → cf.edgeAt i ∉ cf.deltaEdges
  delta_can : ∀ e ∈ cf.deltaEdges, e.1.1 ≤ e.2.1
  delta_active : ∀ e ∈ cf.deltaEdges,
    cf.clusterOf (origVert e.1) ≠ none ∧ cf.clusterOf (origVert e.2) ≠ none
  clusterOf_lt : ∀ v c, cf.clusterOf v = some c → c < cf.numClusters
  cv_iff : ∀ c v, v ∈ cf.clusterVerts c ↔ cf.clusterOf v = some c
  cv_nd : ∀ c, (cf.clusterVerts c).Nodup
  cv_len : ∀ c, (cf.clusterVerts c).length ≤ 3 * cf.z
  ce_valid : ∀ c e, e ∈ cf.clusterEdges c →
    e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
    cf.clusterOf e.1 = some c ∧ cf.clusterOf e.2 = some c
  ce_len : ∀ c, (cf.clusterEdges c).length ≤ 3 * cf.z
  ce_conn : ∀ c u v, u ∈ cf.clusterVerts c → v ∈ cf.clusterVerts c →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ cf.clusterEdges c) u v
  dv_iff : ∀ r v, v ∈ cf.dormantVerts r ↔ cf.clusterOf v = none ∧ cf.baseComp v = r
  dv_nd : ∀ r, (cf.dormantVerts r).Nodup
  dv_len : ∀ r, (cf.dormantVerts r).length < cf.z
  de_valid : ∀ r e, e ∈ cf.dormantEdges r →
    e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
    cf.clusterOf e.1 = none ∧ cf.baseComp e.1 = r ∧
    cf.clusterOf e.2 = none ∧ cf.baseComp e.2 = r
  de_len : ∀ r, (cf.dormantEdges r).length < cf.z
  de_conn : ∀ r u v, u ∈ cf.dormantVerts r → v ∈ cf.dormantVerts r →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ cf.dormantEdges r) u v
  dormant_iso : ∀ a b, b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a →
    (cf.clusterOf a = none ↔ cf.clusterOf b = none) ∧
    (cf.clusterOf a = none → cf.baseComp a = cf.baseComp b)
  pairCount_eq : ∀ c₁ c₂, c₁ ≠ c₂ →
    cf.pairCount c₁ c₂ = refPairCount cf.chainNbrs cf.origAlive cf.clusterOf c₁ c₂

/-- Forget step/cluster bounds and `comp_ok` from `ClusterForest.Valid`. -/
theorem ClusterForest.coreInv_of_valid {N : ℕ} {cf : ClusterForest N} (hv : cf.Valid) :
    ClusterForest.CoreInv cf :=
  ⟨hv.z_pos, hv.z_le, hv.chain_eq, hv.edgeAt_can, hv.edgeAt_inj, hv.origIdx_spec, hv.adj_iff,
   hv.delta_disj, hv.delta_can, hv.delta_active, hv.clusterOf_lt, hv.cv_iff, hv.cv_nd, hv.cv_len,
   hv.ce_valid, hv.ce_len, hv.ce_conn, hv.dv_iff, hv.dv_nd, hv.dv_len, hv.de_valid, hv.de_len,
   hv.de_conn, hv.dormant_iso, hv.pairCount_eq⟩

/-- Reassemble `ClusterForest.Valid` from `CoreInv`, step/cluster caps, and `comp_ok`. -/
theorem ClusterForest.valid_of_coreInv {N : ℕ} {cf : ClusterForest N}
    (hc : ClusterForest.CoreInv cf)
    (hdel : cf.deltaEdges.length ≤ cf.stepCount)
    (hnum : cf.numClusters < 2 * numBlocks N + 3 * cf.stepCount)
    (hcomp : ∀ x y : Fin N, cf.comp x = cf.comp y ↔ AdjConn cf.adj x y) : cf.Valid :=
  ⟨hc.z_pos, hc.z_le, hc.chain_eq, hc.edgeAt_can, hc.edgeAt_inj, hc.origIdx_spec, hc.adj_iff,
   hc.delta_disj, hc.delta_can, hdel, hc.delta_active, hnum, hc.clusterOf_lt, hc.cv_iff, hc.cv_nd,
   hc.cv_len, hc.ce_valid, hc.ce_len, hc.ce_conn, hc.dv_iff, hc.dv_nd, hc.dv_len, hc.de_valid,
   hc.de_len, hc.de_conn, hc.dormant_iso, hc.pairCount_eq, hcomp⟩

private theorem foldl_assign_spec {α β : Type*} [DecidableEq α] (val : β) :
    ∀ (l : List α) (f : α → β) (x : α),
      (l.foldl (fun g w ↦ fun y ↦ if y = w then val else g y) f) x =
        if x ∈ l then val else f x
  | [], f, x => by simp
  | a :: as, f, x => by
    rw [List.foldl_cons, foldl_assign_spec val as]
    by_cases hx : x ∈ as
    · simp [hx]
    · by_cases hxa : x = a
      · subst hxa; simp [hx]
      · simp [hx, hxa]

/-! ### 1. Specification of `ClusterForest.promote` -/

/-- Specification of `ClusterForest.promote`: preserves `CoreInv` and finishes in `≤ z` steps. -/
theorem ClusterForest.promote_spec {N : ℕ} {cf : ClusterForest N} (h : ClusterForest.CoreInv cf)
    (v : Fin (N + 2 * cf.m₀)) :
    let res := cf.promote v
    ClusterForest.CoreInv res.1 ∧
    res.1.m₀ = cf.m₀ ∧
    res.1.z = cf.z ∧
    res.1.adj = cf.adj ∧
    res.1.deltaEdges = cf.deltaEdges ∧
    res.1.stepCount = cf.stepCount ∧
    res.1.numClusters ≤ cf.numClusters + 1 ∧
    (∀ w, cf.clusterOf w ≠ none → res.1.clusterOf (by exact w) = cf.clusterOf w) ∧
    (res.1.clusterOf (by exact v) ≠ none) ∧
    res.2 ≤ cf.z := by
  unfold ClusterForest.promote
  dsimp only
  set r := cf.baseComp v
  set vs := cf.dormantVerts r
  set es := cf.dormantEdges r
  set cid := cf.numClusters
  set co' : Fin (N + 2 * cf.m₀) → Option ℕ :=
    vs.foldl (fun f w ↦ fun x ↦ if x = w then some cid else f x) cf.clusterOf
  cases hcv : cf.clusterOf v with
  | some c =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact ⟨h, trivial, trivial, trivial, trivial, trivial, Nat.le_succ _, fun _ _ ↦ trivial,
      by simp [hcv], h.z_pos⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hco'_eq : ∀ x, co' x = if cf.clusterOf x = none ∧ cf.baseComp x = r then some cid
        else cf.clusterOf x := by
      intro x
      dsimp only [co']
      rw [foldl_assign_spec]
      by_cases hx : x ∈ vs
      · simp only [hx, (h.dv_iff r x).mp hx, and_self, ↓reduceIte]
      · have hnx : ¬(cf.clusterOf x = none ∧ cf.baseComp x = r) := fun hm ↦
          hx ((h.dv_iff r x).mpr hm)
        simp only [hx, hnx, ↓reduceIte]
    have hco'_keep : ∀ w, cf.clusterOf w ≠ none → co' w = cf.clusterOf w := by
      intro w hw
      rw [hco'_eq w]
      have : ¬(cf.clusterOf w = none ∧ cf.baseComp w = r) := fun hm ↦ hw hm.1
      simp only [this, ↓reduceIte]
    have hco'_v : co' v = some cid := by
      rw [hco'_eq v]; simp [hcv, r]
    have hpc_eq : ∀ c₁ c₂, c₁ ≠ c₂ →
        cf.pairCount c₁ c₂ = refPairCount cf.chainNbrs cf.origAlive co' c₁ c₂ := by
      intro c₁ c₂ hne
      rw [h.pairCount_eq c₁ c₂ hne, refPairCount_eq_sum, refPairCount_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : cf.clusterOf a = none ∧ cf.baseComp a = r
      · have hca' : co' a = some cid := by rw [hco'_eq a]; simp [ha]
        simp only [ha.1, reduceCtorEq, ↓reduceIte, hca']
        by_cases h1 : cid = c₁
        · subst h1
          simp only [↓reduceIte]
          symm
          rw [List.countP_eq_zero]
          intro b hb
          obtain ⟨hiso_iff, hiso_comp⟩ := h.dormant_iso a b hb
          have hb_none : cf.clusterOf b = none := hiso_iff.mp ha.1
          have hb_r : cf.baseComp b = r := (hiso_comp ha.1).symm.trans ha.2
          have hcb' : co' b = some cid := by rw [hco'_eq b]; simp [hb_none, hb_r]
          simp [hcb', hne]
        · simp [h1]
      · have hca' : co' a = cf.clusterOf a := by rw [hco'_eq a]; simp [ha]
        rw [hca']
        by_cases hca : cf.clusterOf a = some c₁
        · simp only [hca, ↓reduceIte]
          refine List.countP_congr fun b hb ↦ ?_
          have hb_ne : cf.clusterOf b ≠ none := fun hbn ↦ by
            have := (h.dormant_iso a b hb).1.mpr hbn; rw [hca] at this; cases this
          rw [hco'_keep b hb_ne]
        · simp only [hca, ↓reduceIte]
    refine ⟨⟨h.z_pos, h.z_le, h.chain_eq, h.edgeAt_can, h.edgeAt_inj, h.origIdx_spec, h.adj_iff,
      h.delta_disj, h.delta_can, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hpc_eq⟩, trivial, trivial, trivial, trivial, trivial, Nat.le_refl _, hco'_keep,
      by simp [hco'_v], ?_⟩ <;> try dsimp only
    · intro e he
      obtain ⟨h1, h2⟩ := h.delta_active e he
      exact ⟨by rw [hco'_keep _ h1]; exact h1, by rw [hco'_keep _ h2]; exact h2⟩
    · intro w c hwc
      rw [hco'_eq w] at hwc
      split_ifs at hwc
      · obtain rfl := Option.some.inj hwc; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.clusterOf_lt w c hwc)
    · intro c w
      rw [hco'_eq w]
      by_cases hcc : c = cid
      · subst hcc
        simp only [↓reduceIte]
        rw [show w ∈ vs ↔ cf.clusterOf w = none ∧ cf.baseComp w = r from h.dv_iff r w]
        constructor
        · intro hw; simp [hw]
        · intro hw
          by_cases hif : cf.clusterOf w = none ∧ cf.baseComp w = r
          · exact hif
          · simp only [hif, ↓reduceIte] at hw
            exfalso; exact Nat.lt_irrefl cid (h.clusterOf_lt w cid hw)
      · simp only [hcc, ↓reduceIte, h.cv_iff]
        constructor
        · intro hw; simp [hw]
        · intro hw
          by_cases hif : cf.clusterOf w = none ∧ cf.baseComp w = r
          · simp only [hif] at hw
            exfalso; exact hcc (Option.some.inj hw).symm
          · simp only [hif, ↓reduceIte] at hw; exact hw
    · intro c; split_ifs
      · exact h.dv_nd r
      · exact h.cv_nd c
    · intro c; split_ifs
      · have : vs.length < cf.z := h.dv_len r; omega
      · exact h.cv_len c
    · intro c e he
      by_cases hcc : c = cid
      · subst hcc; simp only [↓reduceIte] at he
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.de_valid r e he
        exact ⟨h1, by rw [hco'_eq e.1]; simp [h2, h3], by rw [hco'_eq e.2]; simp [h4, h5]⟩
      · simp only [hcc, ↓reduceIte] at he
        obtain ⟨h1, h2, h3⟩ := h.ce_valid c e he
        exact ⟨h1, by rw [hco'_keep e.1 (by simp [h2]), h2],
          by rw [hco'_keep e.2 (by simp [h3]), h3]⟩
    · intro c; split_ifs
      · have : es.length < cf.z := h.de_len r; omega
      · exact h.ce_len c
    · intro c u w hu hw
      by_cases hcc : c = cid
      · subst hcc; simp only [↓reduceIte] at hu hw ⊢; exact h.de_conn r u w hu hw
      · simp only [hcc, ↓reduceIte] at hu hw ⊢; exact h.ce_conn c u w hu hw
    · intro w x
      rw [hco'_eq x]
      by_cases hwr : w = r
      · subst hwr; simp only [↓reduceIte, List.not_mem_nil, false_iff, not_and]
        intro hx hbx
        by_cases hif : cf.clusterOf x = none ∧ cf.baseComp x = r
        · simp only [hif] at hx; cases hx
        · simp only [hif, ↓reduceIte] at hx; exact hif ⟨hx, hbx⟩
      · simp only [hwr, ↓reduceIte, h.dv_iff]
        constructor
        · rintro ⟨hx, hbx⟩
          have hne : cf.baseComp x ≠ r := fun heq ↦ hwr (hbx.symm.trans heq)
          exact ⟨by simp [hne, hx], hbx⟩
        · rintro ⟨hx, hbx⟩
          by_cases hif : cf.clusterOf x = none ∧ cf.baseComp x = r
          · simp only [hif] at hx; cases hx
          · simp only [hif, ↓reduceIte] at hx; exact ⟨hx, hbx⟩
    · intro w; split_ifs; · exact List.nodup_nil
      · exact h.dv_nd w
    · intro w; split_ifs; · exact h.z_pos
      · exact h.dv_len w
    · intro w e he
      by_cases hwr : w = r
      · subst hwr; simp at he
      · simp only [hwr, ↓reduceIte] at he
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.de_valid w e he
        have hn1 : cf.baseComp e.1 ≠ r := fun heq ↦ hwr (h3.symm.trans heq)
        have hn2 : cf.baseComp e.2 ≠ r := fun heq ↦ hwr (h5.symm.trans heq)
        exact ⟨h1, by rw [hco'_eq e.1]; simp [hn1, h2], h3,
          by rw [hco'_eq e.2]; simp [hn2, h4], h5⟩
    · intro w; split_ifs; · exact h.z_pos
      · exact h.de_len w
    · intro w u x hu hx
      by_cases hwr : w = r
      · subst hwr; simp at hu
      · simp only [hwr, ↓reduceIte] at hu hx ⊢; exact h.de_conn w u x hu hx
    · intro a b hab
      obtain ⟨hiso_iff, hiso_comp⟩ := h.dormant_iso a b hab
      rw [hco'_eq a, hco'_eq b]
      by_cases ha : cf.clusterOf a = none ∧ cf.baseComp a = r
      · have hb : cf.clusterOf b = none ∧ cf.baseComp b = r :=
          ⟨hiso_iff.mp ha.1, (hiso_comp ha.1).symm.trans ha.2⟩
        simp [ha, hb]
      · have hb : ¬(cf.clusterOf b = none ∧ cf.baseComp b = r) := fun hm ↦ ha
          ⟨hiso_iff.mpr hm.1, (hiso_comp (hiso_iff.mpr hm.1)).trans hm.2⟩
        simp only [ha, hb, ↓reduceIte]
        exact ⟨hiso_iff, hiso_comp⟩
    · have : vs.length < cf.z := h.dv_len r; omega

/-! ### 2. Specification of `ClusterForest.splitCluster` -/

private theorem foldl_enc_spec {α : Type*} [DecidableEq α] (vs : List α) (hnd : vs.Nodup) :
    let k := vs.length
    let enc : α → Option (Fin k) :=
      (List.finRange k).foldl (fun f i ↦ fun x ↦ if x = vs[i] then some i else f x) (fun _ ↦ none)
    (∀ i : Fin k, enc vs[i] = some i) ∧
    (∀ x (i : Fin k), enc x = some i → x = vs[i]) ∧
    (∀ x ∈ vs, ∃ i : Fin k, enc x = some i) := by
  let k := vs.length
  suffices h : ∀ (l : List (Fin k)) (acc : α → Option (Fin k)),
      (∀ x i, acc x = some i → x = vs[i]) →
      (∀ i : Fin k, i ∉ l → acc vs[i] = some i) →
      let res := l.foldl (fun f i ↦ fun x ↦ if x = vs[i] then some i else f x) acc
      (∀ x i, res x = some i → x = vs[i]) ∧ (∀ i : Fin k, res vs[i] = some i) by
    obtain ⟨h1, h2⟩ := h (List.finRange k) (fun _ ↦ none) (fun _ _ h0 ↦ by cases h0)
      (fun i hi ↦ absurd (List.mem_finRange i) hi)
    refine ⟨h2, h1, fun x hx ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j, hj⟩, h2 ⟨j, hj⟩⟩
  intro l
  induction l with
  | nil => intro acc h1 h2; exact ⟨h1, fun i ↦ h2 i List.not_mem_nil⟩
  | cons j js ih =>
    intro acc h1 h2
    rw [List.foldl_cons]
    let acc1 : α → Option (Fin k) := fun x ↦ if x = vs[j] then some j else acc x
    refine ih acc1 (fun x i hi ↦ ?_) (fun i hin ↦ ?_)
    · dsimp only [acc1] at hi
      split_ifs at hi with hx
      · obtain rfl := Option.some.inj hi; exact hx
      · exact h1 x i hi
    · dsimp only [acc1]
      by_cases hij : vs[i] = vs[j]
      · have heq : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
        subst heq; simp
      · simp only [hij, ↓reduceIte]
        have hne : i ≠ j := fun hm ↦ hij (by rw [hm])
        exact h2 i (by simp [hne, hin])

private theorem splitPairCount_spec {N m₀ : ℕ} {edgeAt : Fin m₀ → Fin N × Fin N}
    (origAlive : Fin m₀ → Bool) (co_old : Fin (N + 2 * m₀) → Option ℕ)
    (c cNew : ℕ) (vertsA vertsB : List (Fin (N + 2 * m₀)))
    (hc_ne : cNew ≠ c) (hfresh : ∀ v, co_old v ≠ some cNew)
    (hndB : vertsB.Nodup)
    (hpart : ∀ v, co_old v = some c ↔ v ∈ vertsA ∨ v ∈ vertsB)
    (hdisj : ∀ v, v ∈ vertsA → v ∉ vertsB)
    (pc0 : ℕ → ℕ → ℕ)
    (hpc0 : ∀ x y, x ≠ y → pc0 x y = refPairCount (buildChainNbrs edgeAt).1 origAlive co_old x y) :
    let liveAdj := dartLiveAdj (buildChainNbrs edgeAt).1 origAlive
    let co_new := vertsB.foldl (fun f w ↦ fun x ↦ if x = w then some cNew else f x) co_old
    let pc' := vertsB.foldl (fun pc a ↦
      (liveAdj a).foldl (fun pc1 b ↦
        match co_old b with
        | some c' =>
          if c' ≠ c then
            fun x y ↦
              if (x = c ∧ y = c') ∨ (x = c' ∧ y = c) then pc1 x y - 1
              else if (x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew) then pc1 x y + 1
              else pc1 x y
          else if co_new b = some c then
            fun x y ↦
              if (x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew) then pc1 x y + 1
              else pc1 x y
          else pc1
        | none => pc1) pc) pc0
    ∀ x y, x ≠ y → pc' x y = refPairCount (buildChainNbrs edgeAt).1 origAlive co_new x y := by
  dsimp only
  set ch := (buildChainNbrs edgeAt).1
  set liveAdj := dartLiveAdj ch origAlive
  set co_new := vertsB.foldl (fun f w ↦ fun x ↦ if x = w then some cNew else f x) co_old
  have hco_new : ∀ w, co_new w = if w ∈ vertsB then some cNew else co_old w :=
    foldl_assign_spec (some cNew) vertsB co_old
  have hco_new_c : ∀ w, co_new w = some c ↔ w ∈ vertsA := by
    intro w; rw [hco_new w]
    by_cases hwB : w ∈ vertsB
    · simp only [hwB, ↓reduceIte, Option.some.injEq, hc_ne, false_iff]
      exact fun hwA ↦ hdisj w hwA hwB
    · simp only [hwB, ↓reduceIte, hpart w, or_false]
  have hco_new_cNew : ∀ w, co_new w = some cNew ↔ w ∈ vertsB := by
    intro w; rw [hco_new w]
    by_cases hwB : w ∈ vertsB
    · simp [hwB]
    · simp [hwB, hfresh w]
  have hco_new_other : ∀ w c', c' ≠ c → c' ≠ cNew → (co_new w = some c' ↔ co_old w = some c') := by
    intro w c' h1 h2; rw [hco_new w]
    by_cases hwB : w ∈ vertsB
    · have hw_old : co_old w = some c := (hpart w).mpr (Or.inr hwB)
      simp [hwB, hw_old, h1.symm, h2.symm]
    · simp [hwB]
  -- Evaluate the exact closed form of `pc' x y` for any `x ≠ y`!
  intro x y hxy
  have hinner_add : ∀ (bs : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ),
      ((x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew)) →
      (bs.foldl (fun pc1 b ↦
        match co_old b with
        | some c' =>
          if c' ≠ c then
            fun p q ↦
              if (p = c ∧ q = c') ∨ (p = c' ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = c') ∨ (p = c' ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) x y =
      pc x y + bs.countP fun b ↦ decide (co_new b = some c) := by
    intro bs
    induction bs with
    | nil => intro pc _; simp
    | cons b bs ih =>
      intro pc hpair
      rw [List.foldl_cons, ih _ hpair, List.countP_cons]
      cases hcb : co_old b with
      | none =>
        have hnb : co_new b ≠ some c := by
          rw [ne_eq, hco_new_c]; intro hwA
          have := (hpart b).mpr (Or.inl hwA); rw [hcb] at this; cases this
        simp [hnb]
      | some c' =>
        by_cases hcc' : c' = c
        · subst c'
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hnc : co_new b = some c
          · simp only [hnc, ↓reduceIte, hpair, decide_true]; omega
          · simp [hnc]
        · have hnb : co_new b ≠ some c := by
            rw [ne_eq, hco_new_c]; intro hwA; have := (hpart b).mpr (Or.inl hwA)
            rw [hcb] at this; exact hcc' (Option.some.inj this)
          have hc'n : c' ≠ cNew := fun heq ↦ hfresh b (heq ▸ hcb)
          have h1 : ¬((x = c ∧ y = c') ∨ (x = c' ∧ y = c)) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc_ne, hc'n.symm]
          have h2 : ¬((x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew)) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc_ne.symm, Ne.symm hcc']
          simp [hcc', h1, h2, hnb]
  have hinner_move_inc : ∀ (bs : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ) (c' : ℕ),
      c' ≠ c → c' ≠ cNew → ((x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew)) →
      (bs.foldl (fun pc1 b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) x y =
      pc x y + bs.countP fun b ↦ decide (co_old b = some c') := by
    intro bs
    induction bs with
    | nil => intro pc _ _ _ _; simp
    | cons b bs ih =>
      intro pc c' hc'c hc'n hpair
      rw [List.foldl_cons, ih _ c' hc'c hc'n hpair, List.countP_cons]
      cases hcb : co_old b with
      | none => simp
      | some d =>
        by_cases hdc : d = c
        · subst d
          have hdne : ¬(c = c') := Ne.symm hc'c
          have hnp : ¬((x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew)) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hc'c, hc_ne]
            · simp [hc'c, hc'n]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hnc : co_new b = some c
          · simp [hnc, hnp, hdne]
          · simp [hnc, hdne]
        · have h1 : ¬((x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc_ne, hc'c]
          by_cases hdd : d = c'
          · subst d
            simp only [ne_eq, hdc, not_false_eq_true, ↓reduceIte, h1, hpair, decide_true]
            omega
          · have h2 : ¬((x = cNew ∧ y = d) ∨ (x = d ∧ y = cNew)) := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Ne.symm hdd, hc'n]
            simp [hdc, h1, h2, hdd]
  have hinner_move_dec : ∀ (bs : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ) (c' : ℕ),
      c' ≠ c → c' ≠ cNew → ((x = c ∧ y = c') ∨ (x = c' ∧ y = c)) →
      (bs.foldl (fun pc1 b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) x y =
      pc x y - bs.countP fun b ↦ decide (co_old b = some c') := by
    intro bs
    induction bs with
    | nil => intro pc _ _ _ _; simp
    | cons b bs ih =>
      intro pc c' hc'c hc'n hpair
      rw [List.foldl_cons, ih _ c' hc'c hc'n hpair, List.countP_cons]
      cases hcb : co_old b with
      | none => simp
      | some d =>
        by_cases hdc : d = c
        · subst d
          have hdne : ¬(c = c') := Ne.symm hc'c
          have hnp : ¬((x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew)) := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc_ne.symm, hc'n]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hnc : co_new b = some c
          · simp [hnc, hnp, hdne]
          · simp [hnc, hdne]
        · by_cases hdd : d = c'
          · subst d
            simp only [ne_eq, hdc, not_false_eq_true, ↓reduceIte, hpair, decide_true]
            omega
          · have h1 : ¬((x = c ∧ y = d) ∨ (x = d ∧ y = c)) := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Ne.symm hdd, hc'c]
            have h2 : ¬((x = cNew ∧ y = d) ∨ (x = d ∧ y = cNew)) := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc_ne.symm, hc'n]
            simp [hdc, h1, h2, hdd]
  have hinner_unchanged : ∀ (bs : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ),
      x ≠ c → y ≠ c → x ≠ cNew → y ≠ cNew →
      (bs.foldl (fun pc1 b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) x y = pc x y := by
    intro bs
    induction bs with
    | nil => intro pc _ _ _ _; rfl
    | cons b bs ih =>
      intro pc hxc hyc hxn hyn
      rw [List.foldl_cons, ih _ hxc hyc hxn hyn]
      cases co_old b with
      | none => rfl
      | some d =>
        dsimp only
        split_ifs <;> simp [hxc, hyc, hxn, hyn]
  -- Now fold over `vertsB` in each of the 4 exhaustive cases of `(x, y)`!
  have houter_add : ∀ (us : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ)
      (f : Fin (N + 2 * m₀) → ℕ),
      (∀ u pc', ((liveAdj u).foldl (fun (pc1 : ℕ → ℕ → ℕ) b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc') x y = pc' x y + f u) →
      (us.foldl (fun pc a ↦ (liveAdj a).foldl (fun pc1 b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) pc) x y = pc x y + (us.map f).sum := by
    intro us
    induction us with
    | nil => intro pc f _; simp
    | cons a as ih =>
      intro pc f hstep
      rw [List.foldl_cons, ih _ f hstep, hstep a pc, List.map_cons, List.sum_cons]
      omega
  have houter_sub : ∀ (us : List (Fin (N + 2 * m₀))) (pc : ℕ → ℕ → ℕ)
      (f : Fin (N + 2 * m₀) → ℕ),
      (∀ u pc', ((liveAdj u).foldl (fun (pc1 : ℕ → ℕ → ℕ) b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc') x y = pc' x y - f u) →
      (us.foldl (fun pc a ↦ (liveAdj a).foldl (fun pc1 b ↦
        match co_old b with
        | some d =>
          if d ≠ c then
            fun p q ↦
              if (p = c ∧ q = d) ∨ (p = d ∧ q = c) then pc1 p q - 1
              else if (p = cNew ∧ q = d) ∨ (p = d ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else if co_new b = some c then
            fun p q ↦
              if (p = cNew ∧ q = c) ∨ (p = c ∧ q = cNew) then pc1 p q + 1
              else pc1 p q
          else pc1
        | none => pc1) pc) pc) x y = pc x y - (us.map f).sum := by
    intro us
    induction us with
    | nil => intro pc f _; simp
    | cons a as ih =>
      intro pc f hstep
      rw [List.foldl_cons, ih _ f hstep, hstep a pc, List.map_cons, List.sum_cons]
      omega
  have hpc0_fresh : ∀ z, z ≠ cNew → pc0 cNew z = 0 ∧ pc0 z cNew = 0 := by
    intro z hz
    rw [hpc0 cNew z (Ne.symm hz), hpc0 z cNew hz, refPairCount_symm origAlive co_old z cNew]
    have h0 : refPairCount ch origAlive co_old cNew z = 0 := by
      rw [refPairCount_eq_sum]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [hfresh a]
    exact ⟨h0, h0⟩
  by_cases h1 : (x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew)
  · rw [houter_add vertsB pc0 (fun a ↦ (liveAdj a).countP fun b ↦ decide (co_new b = some c))
      (fun a pc' ↦ hinner_add (liveAdj a) pc' h1)]
    have h0 : pc0 x y = 0 := by
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact (hpc0_fresh c hc_ne.symm).1
      · rw [hx, hy]; exact (hpc0_fresh c hc_ne.symm).2
    rw [h0, Nat.zero_add, sum_nodup_eq_filter_sum _ (fun a ↦ co_new a = some cNew) vertsB hndB
      (fun a ↦ (hco_new_cNew a).symm)]
    rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]; rfl
    · rw [hx, hy]; exact (refPairCount_symm origAlive co_new c cNew).symm
  · by_cases h2 : x = cNew ∨ y = cNew
    · have hpair : ∃ c', c' ≠ c ∧ c' ≠ cNew ∧ ((x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew)) := by
        rcases h2 with rfl | rfl
        · refine ⟨y, fun hy ↦ h1 (Or.inl ⟨rfl, hy⟩), Ne.symm hxy, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨x, fun hx ↦ h1 (Or.inr ⟨hx, rfl⟩), hxy, Or.inr ⟨rfl, rfl⟩⟩
      rcases hpair with ⟨c', hc'c, hc'n, hp⟩
      rw [houter_add vertsB pc0 (fun a ↦ (liveAdj a).countP fun b ↦ decide (co_old b = some c'))
        (fun a pc' ↦ hinner_move_inc (liveAdj a) pc' c' hc'c hc'n hp)]
      have h0 : pc0 x y = 0 := by
        rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact (hpc0_fresh c' hc'n).1
        · rw [hx, hy]; exact (hpc0_fresh c' hc'n).2
      rw [h0, Nat.zero_add, sum_nodup_eq_filter_sum _ (fun a ↦ co_new a = some cNew) vertsB hndB
        (fun a ↦ (hco_new_cNew a).symm)]
      have hcongr : (Finset.univ.sum fun a : Fin (N + 2 * m₀) ↦
          if co_new a = some cNew then (liveAdj a).countP fun b ↦ decide (co_old b = some c')
          else 0) = refPairCount ch origAlive co_new cNew c' := by
        rw [refPairCount_eq_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs
        · refine List.countP_congr fun b _ ↦ ?_
          simp [hco_new_other b c' hc'c hc'n]
        · rfl
      rw [hcongr]
      rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
      · rw [hx, hy]; exact (refPairCount_symm origAlive co_new c' cNew).symm
    · push Not at h2
      by_cases h3 : x = c ∨ y = c
      · have hpair : ∃ c', c' ≠ c ∧ c' ≠ cNew ∧ ((x = c ∧ y = c') ∨ (x = c' ∧ y = c)) := by
          rcases h3 with rfl | rfl
          · exact ⟨y, Ne.symm hxy, h2.2, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨x, hxy, h2.1, Or.inr ⟨rfl, rfl⟩⟩
        rcases hpair with ⟨c', hc'c, hc'n, hp⟩
        rw [houter_sub vertsB pc0 (fun a ↦ (liveAdj a).countP fun b ↦ decide (co_old b = some c'))
          (fun a pc' ↦ hinner_move_dec (liveAdj a) pc' c' hc'c hc'n hp)]
        have hpc0_eq : pc0 x y = refPairCount ch origAlive co_old c c' := by
          rw [hpc0 x y hxy]
          rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]
          · rw [hx, hy]; exact refPairCount_symm origAlive co_old c' c
        have hsplit_sum : refPairCount ch origAlive co_old c c' =
            refPairCount ch origAlive co_new c c' +
            (vertsB.map fun a ↦ (liveAdj a).countP fun b ↦ decide (co_old b = some c')).sum := by
          rw [sum_nodup_eq_filter_sum _ (fun a ↦ a ∈ vertsB) vertsB hndB (fun _ ↦ Iff.rfl),
            refPairCount_eq_sum, refPairCount_eq_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hcnt_eq : (liveAdj a).countP (fun b ↦ decide (co_new b = some c')) =
              (liveAdj a).countP (fun b ↦ decide (co_old b = some c')) :=
            List.countP_congr fun b _ ↦ by simp [hco_new_other b c' hc'c hc'n]
          change (if co_old a = some c then (liveAdj a).countP fun b ↦ decide (co_old b = some c')
            else 0) = (if co_new a = some c then
              (liveAdj a).countP fun b ↦ decide (co_new b = some c') else 0) +
            (if a ∈ vertsB then (liveAdj a).countP fun b ↦ decide (co_old b = some c') else 0)
          rw [hcnt_eq]
          by_cases haB : a ∈ vertsB
          · have ha_old : co_old a = some c := (hpart a).mpr (Or.inr haB)
            have ha_notA : co_new a ≠ some c := by
              rw [ne_eq, hco_new_c]; exact fun hA ↦ hdisj a hA haB
            simp [haB, ha_old, ha_notA]
          · by_cases haA : a ∈ vertsA
            · have ha_old : co_old a = some c := (hpart a).mpr (Or.inl haA)
              have ha_new : co_new a = some c := (hco_new_c a).mpr haA
              simp [haB, ha_old, ha_new]
            · have ha_nold : co_old a ≠ some c := fun h ↦
                ((hpart a).mp h).elim haA haB
              have ha_nnew : co_new a ≠ some c := fun h ↦ haA ((hco_new_c a).mp h)
              simp [haB, ha_nold, ha_nnew]
        rw [hpc0_eq, hsplit_sum, Nat.add_sub_cancel]
        rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
        · rw [hx, hy]; exact (refPairCount_symm origAlive co_new c' c).symm
      · push Not at h3
        rw [houter_add vertsB pc0 (fun _ ↦ 0) (fun a pc' ↦ by
          rw [Nat.add_zero]; exact hinner_unchanged (liveAdj a) pc' h3.1 h3.2 h2.1 h2.2)]
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]
        rw [hpc0 x y hxy, refPairCount_eq_sum, refPairCount_eq_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [hco_new_other a x h3.1 h2.1]
        split_ifs
        · refine List.countP_congr fun b _ ↦ ?_
          simp [hco_new_other b y h3.2 h2.2]
        · rfl

private theorem eqvGen_restrict_partition {α : Type*} {R : α → α → Prop} {P : α → Prop}
    (hclosed : ∀ a b, R a b → (P a ↔ P b)) :
    ∀ x y, Relation.EqvGen R x y →
      (P x ↔ P y) ∧ (P x → Relation.EqvGen (fun a b ↦ R a b ∧ P a) x y) := by
  intro x y h
  induction h with
  | rel a b hab =>
    exact ⟨hclosed a b hab, fun ha ↦ .rel a b ⟨hab, ha⟩⟩
  | refl a => exact ⟨Iff.rfl, fun _ ↦ .refl a⟩
  | symm a b hab ih =>
    exact ⟨ih.1.symm, fun hb ↦ .symm _ _ (ih.2 (ih.1.mpr hb))⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha ↦ .trans _ _ _ (ih1.2 ha) (ih2.2 (ih1.1.mp ha))⟩

/-- Specification of `ClusterForest.splitCluster`: preserves `CoreInv` in `≤ 60 * z + 1` steps. -/
theorem ClusterForest.splitCluster_spec {N : ℕ} {cf : ClusterForest N} {c : ℕ}
    {d₁ d₂ : Fin (N + 2 * cf.m₀)}
    (hz_pos : 1 ≤ cf.z)
    (hz_le : cf.z ≤ 3 * N * (5 * Nat.inverseAckermann (6 * N) + 6))
    (hchain : cf.chainNbrs = (buildChainNbrs cf.edgeAt).1)
    (hecan : ∀ i : Fin cf.m₀, (cf.edgeAt i).1.1 ≤ (cf.edgeAt i).2.1)
    (heinj : Function.Injective cf.edgeAt)
    (hoidx : ∀ x y i, cf.origIdx x y = some i ↔ cf.edgeAt i = (x, y))
    (hadj : ∀ x y : Fin N, cf.adj x y = true ↔
      (∃ i : Fin cf.m₀, cf.origAlive i = true ∧ cf.edgeAt i = (x, y)) ∨ (x, y) ∈ cf.deltaEdges)
    (hdisj : ∀ i : Fin cf.m₀, cf.origAlive i = true → cf.edgeAt i ∉ cf.deltaEdges)
    (hdcan : ∀ e ∈ cf.deltaEdges, e.1.1 ≤ e.2.1)
    (hdact : ∀ e ∈ cf.deltaEdges,
      cf.clusterOf (origVert e.1) ≠ none ∧ cf.clusterOf (origVert e.2) ≠ none)
    (hcolt : ∀ v a, cf.clusterOf v = some a → a < cf.numClusters)
    (hcv : ∀ a v, v ∈ cf.clusterVerts a ↔ cf.clusterOf v = some a)
    (hcv_nd : ∀ a, (cf.clusterVerts a).Nodup)
    (hcv_len : ∀ a, (cf.clusterVerts a).length ≤ 3 * cf.z)
    (hce_other : ∀ a, a ≠ c → ∀ e ∈ cf.clusterEdges a,
      e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
      cf.clusterOf e.1 = some a ∧ cf.clusterOf e.2 = some a)
    (hce_c : ∀ e ∈ cf.clusterEdges c,
      (e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∨
        (e.1 = d₁ ∧ e.2 = d₂) ∨ (e.1 = d₂ ∧ e.2 = d₁)) ∧
      cf.clusterOf e.1 = some c ∧ cf.clusterOf e.2 = some c)
    (hce_len : ∀ a, (cf.clusterEdges a).length ≤ 3 * cf.z)
    (hce_conn : ∀ a u v, u ∈ cf.clusterVerts a → v ∈ cf.clusterVerts a →
      Relation.EqvGen (fun p q ↦ (p, q) ∈ cf.clusterEdges a) u v)
    (hdv : ∀ r v, v ∈ cf.dormantVerts r ↔ cf.clusterOf v = none ∧ cf.baseComp v = r)
    (hdv_nd : ∀ r, (cf.dormantVerts r).Nodup)
    (hdv_len : ∀ r, (cf.dormantVerts r).length < cf.z)
    (hde : ∀ r e, e ∈ cf.dormantEdges r →
      e.2 ∈ dartLiveAdj cf.chainNbrs cf.origAlive e.1 ∧
      cf.clusterOf e.1 = none ∧ cf.baseComp e.1 = r ∧
      cf.clusterOf e.2 = none ∧ cf.baseComp e.2 = r)
    (hde_len : ∀ r, (cf.dormantEdges r).length < cf.z)
    (hde_conn : ∀ r u v, u ∈ cf.dormantVerts r → v ∈ cf.dormantVerts r →
      Relation.EqvGen (fun p q ↦ (p, q) ∈ cf.dormantEdges r) u v)
    (hiso : ∀ a b, b ∈ dartLiveAdj cf.chainNbrs cf.origAlive a →
      (cf.clusterOf a = none ↔ cf.clusterOf b = none) ∧
      (cf.clusterOf a = none → cf.baseComp a = cf.baseComp b))
    (hpc : ∀ c₁ c₂, c₁ ≠ c₂ →
      cf.pairCount c₁ c₂ = refPairCount cf.chainNbrs cf.origAlive cf.clusterOf c₁ c₂)
    (hd₁ : cf.clusterOf d₁ = some c) (hd₂ : cf.clusterOf d₂ = some c) :
    let res := cf.splitCluster c d₁
    ClusterForest.CoreInv res.1 ∧
    res.1.adj = cf.adj ∧
    res.1.deltaEdges = cf.deltaEdges ∧
    res.1.stepCount = cf.stepCount ∧
    res.1.numClusters ≤ cf.numClusters + 1 ∧
    res.2 ≤ 60 * cf.z + 1 := by
  let liveAdj := dartLiveAdj cf.chainNbrs cf.origAlive
  let treeEdges' := (cf.clusterEdges c).filter fun e ↦ decide (e.2 ∈ liveAdj e.1)
  let vs := cf.clusterVerts c
  let k := vs.length
  let enc : Fin (N + 2 * cf.m₀) → Option (Fin k) :=
    (List.finRange k).foldl (fun f i ↦ fun x ↦ if x = vs[i] then some i else f x) (fun _ ↦ none)
  let locEdges : List (Fin k × Fin k) :=
    treeEdges'.filterMap fun e ↦
      match enc e.1, enc e.2 with
      | some i, some j => some (i, j)
      | _, _ => none
  let bfsLoc := bfsSpanningForest locEdges
  let r₁? := (enc d₁).map bfsLoc.comp
  let inA : Fin (N + 2 * cf.m₀) → Bool := fun w ↦
    match enc w, r₁? with
    | some i, some r₁ => decide (bfsLoc.comp i = r₁)
    | _, _ => true
  let vertsA := vs.filter inA
  let vertsB := vs.filter fun w ↦ !inA w
  let edgesA := treeEdges'.filter fun e ↦ inA e.1
  let edgesB := treeEdges'.filter fun e ↦ !inA e.1
  let baseSteps := 3 * (cf.clusterEdges c).length + k + treeEdges'.length + bfsLoc.steps +
    2 * k + 2 * treeEdges'.length
  let cNew := cf.numClusters
  let co' := vertsB.foldl (fun f w ↦ fun x ↦ if x = w then some cNew else f x) cf.clusterOf
  let pc' := vertsB.foldl (fun pc a ↦
    (liveAdj a).foldl (fun pc1 b ↦
      match cf.clusterOf b with
      | some c' =>
        if c' ≠ c then
          fun x y ↦
            if (x = c ∧ y = c') ∨ (x = c' ∧ y = c) then pc1 x y - 1
            else if (x = cNew ∧ y = c') ∨ (x = c' ∧ y = cNew) then pc1 x y + 1
            else pc1 x y
        else if co' b = some c then
          fun x y ↦
            if (x = cNew ∧ y = c) ∨ (x = c ∧ y = cNew) then pc1 x y + 1
            else pc1 x y
        else pc1
      | none => pc1) pc) cf.pairCount
  change ClusterForest.CoreInv
    { cf with
        numClusters := if vertsB.isEmpty then cf.numClusters else cNew + 1
        clusterOf := if vertsB.isEmpty then cf.clusterOf else co'
        clusterVerts := if vertsB.isEmpty then cf.clusterVerts else
          fun a ↦ if a = cNew then vertsB else if a = c then vertsA else cf.clusterVerts a
        clusterEdges := if vertsB.isEmpty then
          (fun a ↦ if a = c then edgesA else cf.clusterEdges a)
          else (fun a ↦ if a = cNew then edgesB else if a = c then edgesA else cf.clusterEdges a)
        pairCount := if vertsB.isEmpty then cf.pairCount else pc' } ∧
    cf.adj = cf.adj ∧
    cf.deltaEdges = cf.deltaEdges ∧
    cf.stepCount = cf.stepCount ∧
    (if vertsB.isEmpty then cf.numClusters else cNew + 1) ≤ cf.numClusters + 1 ∧
    (if vertsB.isEmpty then baseSteps + 1 else baseSteps + vertsB.length + 3 * vertsB.length + 1) ≤
      60 * cf.z + 1
  obtain ⟨henc_get, henc_inv, henc_mem⟩ := foldl_enc_spec vs (hcv_nd c)
  change ∀ i : Fin k, enc vs[i] = some i at henc_get
  change ∀ x i, enc x = some i → x = vs[i] at henc_inv
  change ∀ x ∈ vs, ∃ i, enc x = some i at henc_mem
  obtain ⟨-, -, -, hbfs_eqv, hbfs_steps⟩ := bfsSpanningForest_spec locEdges
  have hte_mem : ∀ e, e ∈ treeEdges' ↔ e ∈ cf.clusterEdges c ∧ e.2 ∈ liveAdj e.1 := fun e ↦ by
    simp [treeEdges']
  have hte_len : treeEdges'.length ≤ (cf.clusterEdges c).length := List.length_filter_le _ _
  have hloc_len : locEdges.length ≤ treeEdges'.length := List.length_filterMap_le _ _
  have hloc_iff : ∀ i j : Fin k, (i, j) ∈ locEdges ↔ (vs[i], vs[j]) ∈ treeEdges' := by
    intro i j
    simp only [locEdges, List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hopt⟩
      cases h1 : enc e.1 with
      | none => simp [h1] at hopt
      | some i' =>
        cases h2 : enc e.2 with
        | none => simp [h1, h2] at hopt
        | some j' =>
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, rfl⟩
          have he1 := henc_inv e.1 i' h1
          have he2 := henc_inv e.2 j' h2
          rcases e with ⟨a, b⟩
          dsimp only at he1 he2; subst he1; subst he2; exact he
    · intro he
      exact ⟨(vs[i], vs[j]), he, by rw [henc_get i, henc_get j]⟩
  have hd₁_vs : d₁ ∈ vs := (hcv c d₁).mpr hd₁
  have hd₂_vs : d₂ ∈ vs := (hcv c d₂).mpr hd₂
  obtain ⟨i₁, hi₁⟩ := henc_mem d₁ hd₁_vs
  obtain ⟨i₂, hi₂⟩ := henc_mem d₂ hd₂_vs
  have hr₁_eq : r₁? = some (bfsLoc.comp i₁) := by simp [r₁?, hi₁]
  have hte_conn_iff : ∀ u v, u ∈ vs → v ∈ vs →
      (Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') u v ↔
        ∀ i j, enc u = some i → enc v = some j → bfsLoc.comp i = bfsLoc.comp j) := by
    intro u v hu hv
    obtain ⟨iu, hiu⟩ := henc_mem u hu
    obtain ⟨iv, hiv⟩ := henc_mem v hv
    have hu_eq : u = vs[iu] := henc_inv u iu hiu
    have hv_eq : v = vs[iv] := henc_inv v iv hiv
    constructor
    · intro heqv i j hi hj
      obtain rfl : i = iu := Option.some.inj (hi.symm.trans hiu)
      obtain rfl : j = iv := Option.some.inj (hj.symm.trans hiv)
      rw [hbfs_eqv]
      have hlift : ∀ p q, Relation.EqvGen (fun a b ↦ (a, b) ∈ treeEdges') p q →
          ∀ ip iq, enc p = some ip → enc q = some iq →
          Relation.EqvGen (fun a b ↦ (a, b) ∈ locEdges) ip iq := by
        intro p q hpq
        induction hpq with
        | rel a b hab =>
          intro ia ib hia hib
          exact .rel ia ib ((hloc_iff ia ib).mpr (by
            rw [← henc_inv a ia hia, ← henc_inv b ib hib]; exact hab))
        | refl a =>
          intro ia₁ ia₂ h1 h2
          obtain rfl := Option.some.inj (h1.symm.trans h2); exact .refl _
        | symm a b _ ih => intro ia ib hia hib; exact .symm _ _ (ih ib ia hib hia)
        | trans a b d hab hbd ih1 ih2 =>
          intro ia id' hia hid'
          have hb_vs : b ∈ vs := by
            have hstep_vs : ∀ r s, Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') r s →
                r ∈ vs → s ∈ vs := by
              intro r s hrs hr
              induction hrs with
              | rel p q hpq => exact (hcv c q).mpr (hce_c (p, q) ((hte_mem _).mp hpq).1).2.2
              | refl _ => exact hr
              | symm p q hpq _ =>
                have : ∀ x y, Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') x y →
                    (x ∈ vs ↔ y ∈ vs) := by
                  intro x y hxy
                  induction hxy with
                  | rel x' y' h' =>
                    have hc' := hce_c (x', y') ((hte_mem _).mp h').1
                    exact ⟨fun _ ↦ (hcv c y').mpr hc'.2.2, fun _ ↦ (hcv c x').mpr hc'.2.1⟩
                  | refl _ => exact Iff.rfl
                  | symm _ _ _ i => exact i.symm
                  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                exact (this p q hpq).mpr hr
              | trans _ _ _ _ _ i1 i2 => exact i2 (i1 hr)
            exact hstep_vs a b hab (by rw [henc_inv a ia hia]; exact List.getElem_mem ia.2)
          obtain ⟨ib, hib⟩ := henc_mem b hb_vs
          exact .trans _ _ _ (ih1 ia ib hia hib) (ih2 ib id' hib hid')
      exact hlift u v heqv i j hi hj
    · intro hcomp
      have hloc_eqv : Relation.EqvGen (fun a b ↦ (a, b) ∈ locEdges) iu iv :=
        (hbfs_eqv iu iv).mp (hcomp iu iv hiu hiv)
      have hdown : ∀ a b, Relation.EqvGen (fun p q ↦ (p, q) ∈ locEdges) a b →
          Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') vs[a] vs[b] := by
        intro a b hab
        induction hab with
        | rel p q hpq => exact .rel _ _ ((hloc_iff p q).mp hpq)
        | refl _ => exact .refl _
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      rw [hu_eq, hv_eq]; exact hdown iu iv hloc_eqv
  have hinA_iff : ∀ w ∈ vs,
      inA w = true ↔ Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') w d₁ := by
    intro w hw
    obtain ⟨iw, hiw⟩ := henc_mem w hw
    rw [hte_conn_iff w d₁ hw hd₁_vs]
    dsimp only [inA]
    rw [hiw, hr₁_eq, decide_eq_true_eq]
    exact ⟨fun h i j hi hj ↦ by
      have h1 := Option.some.inj hi
      have h2 := Option.some.inj (hi₁.symm.trans hj)
      rw [← h1, ← h2]; exact h, fun h ↦ h iw i₁ rfl hi₁⟩
  have hte_pres_inA : ∀ a b, (a, b) ∈ treeEdges' → (inA a = true ↔ inA b = true) := by
    intro a b hab
    have hc' := hce_c (a, b) ((hte_mem _).mp hab).1
    have ha : a ∈ vs := (hcv c a).mpr hc'.2.1
    have hb : b ∈ vs := (hcv c b).mpr hc'.2.2
    rw [hinA_iff a ha, hinA_iff b hb]
    exact ⟨fun h ↦ .trans _ _ _ (.symm _ _ (.rel a b hab)) h, fun h ↦ .trans _ _ _ (.rel a b hab) h⟩
  have hevery_d1_or_d2 : ∀ w ∈ vs,
      Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') w d₁ ∨
      Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') w d₂ := by
    intro w hw
    have hconn := hce_conn c w d₁ hw hd₁_vs
    have hdel := eqvGen_delete_one_edge (R := fun p q ↦ (p, q) ∈ cf.clusterEdges c)
      (R' := fun p q ↦ (p, q) ∈ treeEdges') (d₁ := d₁) (d₂ := d₂) (fun a b hab ↦ by
        rcases (hce_c (a, b) hab).1 with hl | h1 | h2
        · exact Or.inl ((hte_mem _).mpr ⟨hab, hl⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)) w d₁ hconn
    rcases hdel with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · exact h2
  have hbase_le : baseSteps ≤ 48 * cf.z := by
    have hk : k ≤ 3 * cf.z := hcv_len c
    have hce_l : (cf.clusterEdges c).length ≤ 3 * cf.z := hce_len c
    have hbfs : bfsLoc.steps ≤ 3 * k + 4 * locEdges.length := hbfs_steps
    dsimp only [baseSteps]
    omega
  have hedgesA_conn : ∀ u v, u ∈ vertsA → v ∈ vertsA →
      Relation.EqvGen (fun p q ↦ (p, q) ∈ edgesA) u v := by
    intro u v hu hv
    obtain ⟨hu_vs, huA⟩ := List.mem_filter.mp hu
    obtain ⟨hv_vs, hvA⟩ := List.mem_filter.mp hv
    have huv : Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') u v :=
      .trans _ _ _ ((hinA_iff u hu_vs).mp huA) (.symm _ _ ((hinA_iff v hv_vs).mp hvA))
    have hrest := (eqvGen_restrict_partition hte_pres_inA u v huv).2 huA
    exact hrest.mono fun a b ⟨hab, ha⟩ ↦ List.mem_filter.mpr ⟨hab, ha⟩
  have hedgesB_conn : ∀ u v, u ∈ vertsB → v ∈ vertsB →
      Relation.EqvGen (fun p q ↦ (p, q) ∈ edgesB) u v := by
    intro u v hu hv
    obtain ⟨hu_vs, huB⟩ := List.mem_filter.mp hu
    obtain ⟨hv_vs, hvB⟩ := List.mem_filter.mp hv
    have hu_nA : inA u ≠ true := by cases h : inA u <;> simp [h] at huB ⊢
    have hv_nA : inA v ≠ true := by cases h : inA v <;> simp [h] at hvB ⊢
    have hud2 : Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') u d₂ :=
      (hevery_d1_or_d2 u hu_vs).elim (fun h ↦ absurd ((hinA_iff u hu_vs).mpr h) hu_nA) id
    have hvd2 : Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') v d₂ :=
      (hevery_d1_or_d2 v hv_vs).elim (fun h ↦ absurd ((hinA_iff v hv_vs).mpr h) hv_nA) id
    have huv : Relation.EqvGen (fun p q ↦ (p, q) ∈ treeEdges') u v :=
      .trans _ _ _ hud2 (.symm _ _ hvd2)
    have hclosedB : ∀ a b, (a, b) ∈ treeEdges' → ((!inA a) = true ↔ (!inA b) = true) := by
      intro a b hab
      have hp := hte_pres_inA a b hab
      cases ha : inA a <;> cases hb : inA b <;> simp [ha, hb] at hp ⊢
    have hrest := (eqvGen_restrict_partition hclosedB u v huv).2 huB
    exact hrest.mono fun a b ⟨hab, ha⟩ ↦ List.mem_filter.mpr ⟨hab, ha⟩
  by_cases hemptyB : vertsB.isEmpty = true
  · simp only [hemptyB, ↓reduceIte]
    have hB_nil : vertsB = [] := List.isEmpty_iff.mp hemptyB
    have hallA : ∀ w ∈ vs, w ∈ vertsA := by
      intro w hw
      by_cases hA : inA w = true
      · exact List.mem_filter.mpr ⟨hw, hA⟩
      · exfalso
        have hwB : w ∈ vertsB := List.mem_filter.mpr ⟨hw, by cases h : inA w <;> simp [h] at hA ⊢⟩
        rw [hB_nil] at hwB; cases hwB
    refine ⟨⟨hz_pos, hz_le, hchain, hecan, heinj, hoidx, hadj, hdisj, hdcan, hdact, hcolt, hcv,
      hcv_nd, hcv_len, ?_, ?_, ?_, hdv, hdv_nd, hdv_len, hde, hde_len, hde_conn, hiso, hpc⟩,
      trivial, trivial, trivial, Nat.le_succ _, by omega⟩ <;> dsimp only
    · intro a e he
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte] at he
        have hte := (List.mem_filter.mp he).1
        obtain ⟨hce1, hlive⟩ := (hte_mem e).mp hte
        exact ⟨hlive, (hce_c e hce1).2⟩
      · simp only [hac, ↓reduceIte] at he; exact hce_other a hac e he
    · intro a; split_ifs
      · exact le_trans (List.length_filter_le _ _) (le_trans hte_len (hce_len c))
      · exact hce_len a
    · intro a u v hu hv
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte]
        exact hedgesA_conn u v (hallA u hu) (hallA v hv)
      · simp only [hac, ↓reduceIte]; exact hce_conn a u v hu hv
  · simp only [hemptyB, Bool.false_eq_true, ↓reduceIte]
    have hc_lt : c < cNew := hcolt d₁ c hd₁
    have hcNew_ne : cNew ≠ c := by omega
    have hfresh : ∀ v, cf.clusterOf v ≠ some cNew := fun v h ↦
      Nat.lt_irrefl cNew (hcolt v cNew h)
    have hco'_eq : ∀ w, co' w = if w ∈ vertsB then some cNew else cf.clusterOf w :=
      foldl_assign_spec (some cNew) vertsB cf.clusterOf
    have hpart : ∀ v, cf.clusterOf v = some c ↔ v ∈ vertsA ∨ v ∈ vertsB := by
      intro v; rw [← hcv c v]
      constructor
      · intro hv; cases hA : inA v
        · exact Or.inr (List.mem_filter.mpr ⟨hv, by simp [hA]⟩)
        · exact Or.inl (List.mem_filter.mpr ⟨hv, hA⟩)
      · rintro (h | h) <;> exact (List.mem_filter.mp h).1
    have hdisjAB : ∀ v, v ∈ vertsA → v ∉ vertsB := by
      intro v hA hB
      have h1 := (List.mem_filter.mp hA).2
      have h2 := (List.mem_filter.mp hB).2
      rw [h1] at h2; cases h2
    have hndA : vertsA.Nodup := (hcv_nd c).filter _
    have hndB : vertsB.Nodup := (hcv_nd c).filter _
    have hpc' := splitPairCount_spec (edgeAt := cf.edgeAt) cf.origAlive cf.clusterOf c cNew
      vertsA vertsB hcNew_ne hfresh hndB hpart hdisjAB cf.pairCount
      (fun x y hxy ↦ by rw [← hchain]; exact hpc x y hxy)
    have hco'_none : ∀ w, co' w = none ↔ cf.clusterOf w = none := by
      intro w; rw [hco'_eq w]
      by_cases hwB : w ∈ vertsB
      · have hw_c : cf.clusterOf w = some c := (hpart w).mpr (Or.inr hwB)
        simp [hwB, hw_c]
      · simp [hwB]
    have hB_len : vertsB.length ≤ 3 * cf.z := le_trans (List.length_filter_le _ _) (hcv_len c)
    refine ⟨⟨hz_pos, hz_le, hchain, hecan, heinj, hoidx, hadj, hdisj, hdcan, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, hdv_nd, hdv_len, ?_, hde_len, hde_conn, ?_, ?_⟩,
      trivial, trivial, trivial, Nat.le_refl _, by omega⟩ <;> dsimp only
    · intro e he
      obtain ⟨h1, h2⟩ := hdact e he
      exact ⟨by rwa [ne_eq, hco'_none], by rwa [ne_eq, hco'_none]⟩
    · intro v a hva
      rw [hco'_eq v] at hva
      split_ifs at hva
      · obtain rfl := Option.some.inj hva; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hcolt v a hva)
    · intro a v
      rw [hco'_eq v]
      by_cases haN : a = cNew
      · subst haN; simp only [↓reduceIte]
        by_cases hvB : v ∈ vertsB
        · simp [hvB]
        · simp [hvB, hfresh v]
      · by_cases hac : a = c
        · subst hac; simp only [haN, ↓reduceIte]
          by_cases hvB : v ∈ vertsB
          · simp only [hvB, ↓reduceIte, Option.some.injEq, hcNew_ne, iff_false]
            exact fun hvA ↦ hdisjAB v hvA hvB
          · simp only [hvB, ↓reduceIte, hpart v, or_false]
        · simp only [haN, hac, ↓reduceIte, hcv a v]
          by_cases hvB : v ∈ vertsB
          · have hvc : cf.clusterOf v = some c := (hpart v).mpr (Or.inr hvB)
            simp [hvB, hvc, Ne.symm haN, Ne.symm hac]
          · simp [hvB]
    · intro a; split_ifs
      · exact hndB
      · exact hndA
      · exact hcv_nd a
    · intro a; split_ifs
      · exact hB_len
      · exact le_trans (List.length_filter_le _ _) (hcv_len c)
      · exact hcv_len a
    · intro a e he
      by_cases haN : a = cNew
      · subst a; simp only [↓reduceIte] at he
        obtain ⟨hte, he1B⟩ := List.mem_filter.mp he
        obtain ⟨hce1, hlive⟩ := (hte_mem e).mp hte
        have he1_vs : e.1 ∈ vs := (hcv c e.1).mpr (hce_c e hce1).2.1
        have he2_vs : e.2 ∈ vs := (hcv c e.2).mpr (hce_c e hce1).2.2
        have he2B : (!inA e.2) = true := by
          have hp := hte_pres_inA e.1 e.2 hte
          cases h1 : inA e.1 <;> cases h2 : inA e.2 <;> simp [h1, h2] at he1B hp ⊢
        have h1m : e.1 ∈ vertsB := List.mem_filter.mpr ⟨he1_vs, he1B⟩
        have h2m : e.2 ∈ vertsB := List.mem_filter.mpr ⟨he2_vs, he2B⟩
        exact ⟨hlive, by rw [hco'_eq e.1]; simp [h1m], by rw [hco'_eq e.2]; simp [h2m]⟩
      · by_cases hac : a = c
        · subst a; simp only [haN, ↓reduceIte] at he
          obtain ⟨hte, he1A⟩ := List.mem_filter.mp he
          obtain ⟨hce1, hlive⟩ := (hte_mem e).mp hte
          have he1_vs : e.1 ∈ vs := (hcv c e.1).mpr (hce_c e hce1).2.1
          have he2_vs : e.2 ∈ vs := (hcv c e.2).mpr (hce_c e hce1).2.2
          have he2A : inA e.2 = true := (hte_pres_inA e.1 e.2 hte).mp he1A
          have h1nB : e.1 ∉ vertsB := hdisjAB e.1 (List.mem_filter.mpr ⟨he1_vs, he1A⟩)
          have h2nB : e.2 ∉ vertsB := hdisjAB e.2 (List.mem_filter.mpr ⟨he2_vs, he2A⟩)
          exact ⟨hlive, by rw [hco'_eq e.1]; simp [h1nB, (hce_c e hce1).2.1],
            by rw [hco'_eq e.2]; simp [h2nB, (hce_c e hce1).2.2]⟩
        · simp only [haN, hac, ↓reduceIte] at he
          obtain ⟨hlive, h1, h2⟩ := hce_other a hac e he
          have h1nB : e.1 ∉ vertsB := fun hB ↦
            hac (Option.some.inj (h1.symm.trans ((hpart e.1).mpr (Or.inr hB))))
          have h2nB : e.2 ∉ vertsB := fun hB ↦
            hac (Option.some.inj (h2.symm.trans ((hpart e.2).mpr (Or.inr hB))))
          exact ⟨hlive, by rw [hco'_eq e.1]; simp [h1nB, h1], by rw [hco'_eq e.2]; simp [h2nB, h2]⟩
    · intro a; split_ifs
      · exact le_trans (List.length_filter_le _ _) (le_trans hte_len (hce_len c))
      · exact le_trans (List.length_filter_le _ _) (le_trans hte_len (hce_len c))
      · exact hce_len a
    · intro a u v hu hv
      by_cases haN : a = cNew
      · subst a; simp only [↓reduceIte] at hu hv ⊢; exact hedgesB_conn u v hu hv
      · by_cases hac : a = c
        · subst a; simp only [haN, ↓reduceIte] at hu hv ⊢; exact hedgesA_conn u v hu hv
        · simp only [haN, hac, ↓reduceIte] at hu hv ⊢; exact hce_conn a u v hu hv
    · intro r v; rw [hco'_none v]; exact hdv r v
    · intro r e he
      obtain ⟨h1, h2, h3, h4, h5⟩ := hde r e he
      exact ⟨h1, (hco'_none e.1).mpr h2, h3, (hco'_none e.2).mpr h4, h5⟩
    · intro a b hab
      rw [hco'_none a, hco'_none b]; exact hiso a b hab
    · intro x y hxy
      dsimp only [pc', liveAdj]
      rw [hchain]
      exact hpc' x y hxy


end

end Papers.arxiv_2602_23401
