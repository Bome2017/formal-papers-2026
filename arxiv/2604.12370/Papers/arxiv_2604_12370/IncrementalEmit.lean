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

public import Papers.arxiv_2604_12370.IncrementalScan

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-!
# Vertex-Emission Preservation and Sweep Invariant for Algorithm 1

Defines the parent-sweep invariant `SweepInv` extending `IncBaseInv` between consecutive parent
iterations of Algorithm 1 (`incBFS`) and proves `incEmitVertex_preserves`: emitting a single child
vertex `q` under parent `node` preserves `IncBaseInv` and all frame properties.

## Main definitions

* `Papers.arxiv_2604_12370.SuccUntouched`: `succ` consistency for all parents not strictly
  before `curIdx`.
* `Papers.arxiv_2604_12370.SweepInv`: full invariant held between parent iterations in
  `incSweepParents`.

## Main results

* `Papers.arxiv_2604_12370.treePath_preserved`: tree reachability into the finalized prefix is
  preserved whenever `pred` is unchanged on the finalized prefix.
* `Papers.arxiv_2604_12370.incEmitVertex_preserves`: single-vertex emission preserves
  `IncBaseInv`, updates `pred`/`succ`/`level`/`bfsInt`/`bfsRevInt`, and invokes `incScanSucc`
  safely whenever `changelvl || monitor q`.
-/

public section

namespace Papers.arxiv_2604_12370

universe u

section EmitHelpers

variable {V : Type u}

/-- `succ` consistency on all vertices not finalized strictly before `curIdx` in `[0 .. end₀]`. -/
@[expose] def SuccUntouched (S₀ : BFSState V) (p curIdx end₀ : ℕ) (bfs : BFSState V) : Prop :=
  ∀ u, (¬ ∃ iu < curIdx, iu < end₀ + 1 ∧ bfs.bfsRevInt[iu]? = some u) →
    (bfs.succ u).Nodup ∧
    (∀ w, w ∈ bfs.succ u ↔ ¬ InPrefix bfs p w ∧ S₀.pred w = some u) ∧
    (bfs.succ u).IsChain
      (fun a b ↦ ∃ ia ib, S₀.bfsInt a = some ia ∧ S₀.bfsInt b = some ib ∧ ia < ib)

/-- Between-parent sweep invariant for `incSweepParents` in Algorithm 1. -/
structure SweepInv [Fintype V] (G : Digraph V) (r x y : V) (adjSucc : V → List V)
    (S₀ : BFSState V) (lx lvl start₀ end₀ curIdx : ℕ) (st : IncLoopState V) : Prop where
  /-- Core `IncBaseInv` invariant. -/
  base : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st
  /-- Untouched `succ` lists for `curIdx` and all later parents. -/
  succ_untouched : SuccUntouched S₀ st.p curIdx end₀ st.bfs
  /-- Between parents, level-`lvl` vertices in `[end₀ + 1 .. st.p - 1]` have parent `< curIdx`. -/
  prefix_cur_lt : ∀ i v, end₀ + 1 ≤ i → i < st.p → st.bfs.bfsRevInt[i]? = some v →
    ∃ u pu_idx, st.bfs.pred v = some u ∧ st.bfs.bfsInt u = some pu_idx ∧
      start₀ ≤ pu_idx ∧ pu_idx < curIdx
  /-- Every key currently stored in `nextLevel` is already in `work.scannedVertices`. -/
  nextLevel_keys_scanned : ∀ q, (st.nextLevel.lookup q).isSome → q ∈ st.work.scannedVertices
  /-- Every unscanned vertex in `[0 .. st.p - 1]` has `exclude = false`. -/
  prefix_excl_false : ∀ u iu, iu < st.p → st.bfs.bfsRevInt[iu]? = some u →
    u ∉ st.work.scannedVertices → st.exclude u = false

/-- `levelStart` depends only on `bfsLevel`. -/
theorem levelStart_congr {bfs₁ bfs₂ : BFSState V} (h : bfs₁.bfsLevel = bfs₂.bfsLevel) (l : ℕ) :
    bfs₁.levelStart l = bfs₂.levelStart l := by
  cases l with
  | zero => simp [BFSState.levelStart_zero]
  | succ m => simp [BFSState.levelStart_succ, h]

/-- If every `bfs.treeDigraph` edge entering `InPrefix bfs p` starts inside `InPrefix bfs p`,
and `bfs₂.pred` agrees with `bfs.pred` on `InPrefix bfs p`, then tree reachability to any vertex
in `InPrefix bfs p` is preserved in `bfs₂`. -/
theorem treePath_preserved {bfs bfs₂ : BFSState V} {p : ℕ} {a b : V}
    (hpred_pre : ∀ v u, InPrefix bfs p v → bfs.pred v = some u → InPrefix bfs p u)
    (hpred_eq : ∀ v, InPrefix bfs p v → bfs₂.pred v = bfs.pred v)
    (hpath : Relation.ReflTransGen bfs.treeDigraph.Adj a b)
    (hb : InPrefix bfs p b) :
    Relation.ReflTransGen bfs₂.treeDigraph.Adj a b := by
  induction hpath with
  | refl => exact .refl
  | @tail c d _ hcd ih =>
    have hcd' : bfs.pred d = some c := (BFSState.treeDigraph_adj bfs c d).mp hcd
    have hc : InPrefix bfs p c := hpred_pre d c hb hcd'
    have hcd₂ : bfs₂.treeDigraph.Adj c d :=
      (BFSState.treeDigraph_adj bfs₂ c d).mpr (by rw [hpred_eq d hb]; exact hcd')
    exact (ih hc).tail hcd₂

/-- Weakening `List.IsChain` using a membership-guarded implication. -/
private theorem isChain_imp_of_mem {α : Type u} {R S : α → α → Prop} {l : List α}
    (h : l.IsChain R) (himp : ∀ a b, a ∈ l → b ∈ l → R a b → S a b) : l.IsChain S := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .singleton x
    | cons y ys =>
      rw [List.isChain_cons_cons] at h ⊢
      exact ⟨himp x y (by simp) (by simp) h.1,
        ih h.2 fun a b ha hb hr ↦ himp a b (by simp [ha]) (by simp [hb]) hr⟩

/-- `List.IsChain` for strict `Option ℕ` ordering is preserved under sublists. -/
private theorem isChain_bfsInt_sublist {f : V → Option ℕ} {l₁ l₂ : List V}
    (hsub : List.Sublist l₁ l₂)
    (hch : l₂.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib)) :
    l₁.IsChain (fun a b ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib) := by
  have : Trans (fun a b : V ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib)
      (fun a b : V ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib)
      (fun a b : V ↦ ∃ ia ib, f a = some ia ∧ f b = some ib ∧ ia < ib) :=
    ⟨fun ⟨ia, ib, h1, h2, hlt1⟩ ⟨ib', ic, h2', h3, hlt2⟩ ↦
      ⟨ia, ic, h1, h3, by have := Option.some.inj (h2.symm.trans h2'); omega⟩⟩
  exact hch.sublist hsub

/-- Membership in `InPrefix` after `writeAt` at index `p`. -/
theorem inPrefix_writeAt_iff {bfs bfs₂ : BFSState V} {p : ℕ} {q v : V}
    (hp : p ≤ bfs.bfsRevInt.length)
    (hrev : bfs₂.bfsRevInt = writeAt bfs.bfsRevInt p q) :
    InPrefix bfs₂ (p + 1) v ↔ InPrefix bfs p v ∨ v = q := by
  constructor
  · rintro ⟨i, hi, hget⟩
    rw [hrev] at hget
    by_cases hip : i < p
    · rw [writeAt_getElem?_of_lt bfs.bfsRevInt q hp hip] at hget
      exact Or.inl ⟨i, hip, hget⟩
    · have hieq : i = p := by omega
      subst hieq
      rw [writeAt_getElem?_self bfs.bfsRevInt q hp] at hget
      exact Or.inr (Option.some.inj hget).symm
  · rintro (⟨i, hi, hget⟩ | hvq)
    · refine ⟨i, by omega, ?_⟩
      rw [hrev, writeAt_getElem?_of_lt bfs.bfsRevInt q hp hi]
      exact hget
    · subst v
      refine ⟨p, by omega, ?_⟩
      rw [hrev, writeAt_getElem?_self bfs.bfsRevInt q hp]

/-- Congruence for `IsOptParent` when two states agree on `[0 .. bound - 1]` and `bfsInt`. -/
theorem isOptParent_congr {G' : Digraph V} {bfs₁ bfs₂ : BFSState V} {bound : ℕ} {u v : V}
    (hrev : ∀ i < bound, bfs₂.bfsRevInt[i]? = bfs₁.bfsRevInt[i]?)
    (hbi : ∀ w, InPrefix bfs₁ bound w → bfs₂.bfsInt w = bfs₁.bfsInt w) :
    IsOptParent G' bfs₂ bound u v ↔ IsOptParent G' bfs₁ bound u v := by
  have hpre : ∀ w, InPrefix bfs₂ bound w ↔ InPrefix bfs₁ bound w := fun w ↦ by
    constructor <;> rintro ⟨i, hi, hget⟩
    · exact ⟨i, hi, (hrev i hi).symm.trans hget⟩
    · exact ⟨i, hi, (hrev i hi).trans hget⟩
  constructor <;> rintro ⟨hadj, hu, hmin⟩ <;> refine ⟨hadj, ?_, ?_⟩
  · exact (hpre u).mp hu
  · intro u' hu' hadj'
    rcases hmin u' ((hpre u').mpr hu') hadj' with ⟨iu, iu', h1, h2, hle⟩
    rw [hbi u ((hpre u).mp hu)] at h1
    rw [hbi u' hu'] at h2
    exact ⟨iu, iu', h1, h2, hle⟩
  · exact (hpre u).mpr hu
  · intro u' hu' hadj'
    rcases hmin u' ((hpre u').mp hu') hadj' with ⟨iu, iu', h1, h2, hle⟩
    rw [← hbi u hu] at h1
    rw [← hbi u' ((hpre u').mp hu')] at h2
    exact ⟨iu, iu', h1, h2, hle⟩

/-- Updating `bfsInt` at one vertex `q` increases the count of defined `bfsInt` entries by `1`
if `bfsInt q = none`, and leaves it unchanged otherwise. -/
theorem bfsInt_card_update [Fintype V] [DecidableEq V] (f : V → Option ℕ) (q : V) (p : ℕ) :
    (Finset.univ.filter fun v : V ↦ (if v = q then some p else f v).isSome).card =
      if (f q).isNone then (Finset.univ.filter fun v : V ↦ (f v).isSome).card + 1
      else (Finset.univ.filter fun v : V ↦ (f v).isSome).card := by
  classical
  cases hfq : f q with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    have hset : (Finset.univ.filter fun v : V ↦ (if v = q then some p else f v).isSome) =
        insert q (Finset.univ.filter fun v : V ↦ (f v).isSome) := by
      ext v
      by_cases hvq : v = q
      · subst hvq; simp
      · simp [hvq]
    have hnot : q ∉ Finset.univ.filter (fun v : V ↦ (f v).isSome) := by simp [hfq]
    rw [hset, Finset.card_insert_of_notMem hnot]
  | some k =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    congr 1
    ext v
    by_cases hvq : v = q
    · subst hvq; simp [hfq]
    · simp [hvq]

/-- In `IncBaseInv`, any vertex `node` at index `curIdx ∈ [start₀ .. end₀]` has `level = lvl - 1`
and `dist G' r node = lvl - 1`. -/
theorem IncBaseInv.node_level_prev [Fintype V] {G : Digraph V} {r x y : V} {adjSucc : V → List V}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {st : IncLoopState V} {node : V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node) :
    st.bfs.level node = some (lvl - 1) ∧ dist (addEdge G x y) r node = ((lvl - 1 : ℕ) : ℕ∞) := by
  have hcur_len : curIdx < st.bfs.bfsRevInt.length := by
    have := hI.p_ge; have := hI.p_le_revLen; omega
  have hget_elem : st.bfs.bfsRevInt[curIdx] = node := by
    rw [List.getElem?_eq_getElem hcur_len] at hnode
    exact Option.some.inj hnode
  have hlm1 : lvl - 1 < st.bfs.bfsLevel.length := by
    have := hI.lvl_ge; have := hI.bfsLevel_len_ge; omega
  have hbl_eq : st.bfs.bfsLevel[lvl - 1] = end₀ := by
    have h := hI.bfsLevel_prev
    rw [List.getElem?_eq_getElem hlm1] at h
    exact Option.some.inj h
  have hlvl : st.bfs.level node = some (lvl - 1) := by
    have hblk := (hI.level_block_prev (lvl - 1) hlm1 (by have := hI.lvl_ge; omega)
      curIdx hcur_len (by omega)).mpr ⟨by rw [← hI.start₀_eq]; exact hcur_ge, by omega⟩
    rwa [hget_elem] at hblk
  have hdist : dist (addEdge G x y) r node = ((lvl - 1 : ℕ) : ℕ∞) :=
    (hI.level_prefix node (lvl - 1) ⟨curIdx, by have := hI.p_ge; omega, hnode⟩).mp hlvl
  exact ⟨hlvl, hdist⟩

/-- In `IncBaseInv`, an optimal parent in `[0 .. end₀]` is unique. -/
theorem IncBaseInv.isOptParent_unique [Fintype V] {G : Digraph V} {r x y : V}
    {adjSucc : V → List V} {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ}
    {st : IncLoopState V} {u₁ u₂ v : V}
    (hI : IncBaseInv G r x y adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (h1 : IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u₁ v)
    (h2 : IsOptParent (addEdge G x y) st.bfs (end₀ + 1) u₂ v) : u₁ = u₂ := by
  rcases h1.2.2 u₂ h2.2.1 h2.1 with ⟨i1, i2, hbi1, hbi2, hle12⟩
  rcases h2.2.2 u₁ h1.2.1 h1.1 with ⟨i2', i1', hbi2', hbi1', hle21⟩
  have heq1 : i1 = i1' := Option.some.inj (hbi1.symm.trans hbi1')
  have heq2 : i2 = i2' := Option.some.inj (hbi2.symm.trans hbi2')
  have hi_eq : i1 = i2 := by omega
  rcases h1.2.1 with ⟨j1, hj1, hget1⟩
  rcases h2.2.1 with ⟨j2, hj2, hget2⟩
  have hji1 : j1 = i1 := Option.some.inj
    ((hI.bfsInt_prefix j1 u₁ (by have := hI.p_ge; omega) hget1).symm.trans hbi1)
  have hji2 : j2 = i2 := Option.some.inj
    ((hI.bfsInt_prefix j2 u₂ (by have := hI.p_ge; omega) hget2).symm.trans hbi2)
  subst hji1; subst hji2; subst hi_eq
  exact Option.some.inj (hget1.symm.trans hget2)

end EmitHelpers

section EmitPreservation

variable {V : Type u} [Fintype V]

/-- Single-vertex emission (`incEmitVertex`) preserves `IncBaseInv` and advances the finalized
prefix from `st.p` to `st.p + 1`, updating `pred`, `succ`, `level`, `bfsInt`, `bfsRevInt`, and
running `incScanSucc` whenever `changelvl || st.monitor q`. -/
theorem incEmitVertex_preserves [DecidableEq V] {G : Digraph V} {r x y : V}
    {A : AdjLists (addEdge G x y)}
    {S₀ : BFSState V} {lx lvl start₀ end₀ curIdx : ℕ} {node q : V} {changelvl : Bool}
    {st : IncLoopState V}
    (hS₀ : ValidBFSState G r S₀) (hlx : S₀.level x = some lx)
    (hI : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st)
    (hcur_ge : start₀ ≤ curIdx) (hcur_le : curIdx ≤ end₀)
    (hnode : st.bfs.bfsRevInt[curIdx]? = some node)
    (hq_not_pre : ¬ InPrefix st.bfs st.p q)
    (hq_dist : dist (addEdge G x y) r q = lvl)
    (hq_opt : IsOptParent (addEdge G x y) st.bfs (end₀ + 1) node q)
    (hcase :
      (changelvl = false ∧ S₀.pred q = some node ∧
        (st.monitor q = false →
          ∀ w iw₀ iq₀, S₀.bfsInt w = some iw₀ → S₀.bfsInt q = some iq₀ → iw₀ < iq₀ →
            InPrefix st.bfs st.p w)) ∨
      (changelvl = true ∧ S₀.pred q ≠ some node ∧ st.monitor q = false ∧ st.exclude q = true ∧
        (q = y ∨ node ∈ st.work.scannedVertices)))
    (hnode_prev_scanned : ∀ pz, InMapBucket st.thisLevel node pz →
      InPrefix st.bfs st.p pz → pz ∈ st.work.scannedVertices)
    (hnl_scanned : ∀ q', (st.nextLevel.lookup q').isSome → q' ∈ st.work.scannedVertices)
    (hprev_excl : ∀ u iu, iu < st.p → st.bfs.bfsRevInt[iu]? = some u →
      u ∉ st.work.scannedVertices → st.exclude u = false) :
    let st' := incEmitVertex A.adjSucc lvl node changelvl q st
    IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st' ∧
    st'.p = st.p + 1 ∧
    st'.thisLevel = st.thisLevel ∧
    st'.bfs.bfsLevel = st.bfs.bfsLevel ∧
    st'.bfs.bfsRevInt[st.p]? = some q ∧
    (∀ i < st.p, st'.bfs.bfsRevInt[i]? = st.bfs.bfsRevInt[i]?) ∧
    (∀ v, InPrefix st.bfs st.p v →
      st'.bfs.pred v = st.bfs.pred v ∧ st'.bfs.level v = st.bfs.level v ∧
      st'.bfs.bfsInt v = st.bfs.bfsInt v) ∧
    st'.bfs.pred q = some node ∧
    st'.bfs.level q = some lvl ∧
    st'.bfs.bfsInt q = some st.p ∧
    st'.bfs.succ node = (if changelvl then st.bfs.succ node ++ [q] else st.bfs.succ node) ∧
    st'.work.parentsVisited = st.work.parentsVisited ∧
    st'.work.fastPathSkips = st.work.fastPathSkips ∧
    st'.work.scannedVertices =
      (if changelvl || st.monitor q then st.work.scannedVertices ++ [q]
       else st.work.scannedVertices) ∧
    (∀ q', (st'.nextLevel.lookup q').isSome → q' ∈ st'.work.scannedVertices) ∧
    (∀ w, dist (addEdge G x y) r w ≠ ((lvl + 1 : ℕ) : ℕ∞) → st'.monitor w = st.monitor w) ∧
    (∀ u iu, iu < st'.p → st'.bfs.bfsRevInt[iu]? = some u →
      u ∉ st'.work.scannedVertices → st'.exclude u = false) := by
  let G' := addEdge G x y
  have hnode_info := hI.node_level_prev hcur_ge hcur_le hnode
  have hnode_lvl : st.bfs.level node = some (lvl - 1) := hnode_info.1
  have hnode_bi : st.bfs.bfsInt node = some curIdx :=
    hI.bfsInt_prefix curIdx node (by have := hI.p_ge; omega) hnode
  have hq_ne_r : q ≠ r := by
    intro heq; subst heq
    have : (0 : ℕ∞) = (lvl : ℕ∞) := by simpa [dist_self] using hq_dist
    have : 0 = lvl := Nat.cast_injective this
    have := hI.lvl_ge; omega
  have hq_ne_pre : ∀ v, InPrefix st.bfs st.p v → v ≠ q := fun v hv heq ↦ hq_not_pre (heq ▸ hv)
  have hq_pred_old : st.bfs.pred q = S₀.pred q := hI.unfin_pred q hq_not_pre
  have hq_lvl_old : st.bfs.level q = S₀.level q := hI.unfin_level q hq_not_pre
  have hq_bi_old : st.bfs.bfsInt q = S₀.bfsInt q := hI.unfin_bfsInt q hq_not_pre
  have hq_not_scan : q ∉ st.work.scannedVertices := fun hs ↦
    hq_not_pre (hI.scanned_in_prefix q hs)
  -- Determine exact shape of `bfs1`, `bfs2`, `st2` inside `incEmitVertex`.
  let isNew := (st.bfs.level q).isNone
  let bfs1 : BFSState V :=
    if !st.monitor q && changelvl && (st.bfs.pred q != some node) then
      let succRemoved : V → List V :=
        match st.bfs.pred q with
        | none => st.bfs.succ
        | some oldP => fun u ↦ if u = oldP then (st.bfs.succ oldP).erase q else st.bfs.succ u
      { st.bfs with
        pred := fun v ↦ if v = q then some node else st.bfs.pred v
        succ := fun u ↦ if u = node then succRemoved node ++ [q] else succRemoved u
        level := fun v ↦ if v = q then some lvl else st.bfs.level v }
    else if st.monitor q then
      { st.bfs with level := fun v ↦ if v = q then some lvl else st.bfs.level v }
    else st.bfs
  let bfs2 : BFSState V :=
    { bfs1 with
      bfsInt := fun v ↦ if v = q then some st.p else bfs1.bfsInt v
      bfsRevInt := writeAt bfs1.bfsRevInt st.p q }
  let st2 : IncLoopState V :=
    { st with
      bfs := bfs2
      p := st.p + 1
      numDiscovered := if isNew then st.numDiscovered + 1 else st.numDiscovered
      work := { st.work with verticesEmitted := st.work.verticesEmitted + 1 } }
  -- Key field identities for `bfs1` and `bfs2`.
  have hcond_eq : (!st.monitor q && changelvl && (st.bfs.pred q != some node)) = changelvl := by
    rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, hne, hmon, _, _⟩
    · simp
    · have hbne : (st.bfs.pred q != some node) = true := by
        rw [hq_pred_old, bne_iff_ne]; exact hne
      simp [hmon, hbne]
  have hbfs2_revInt : bfs2.bfsRevInt = writeAt st.bfs.bfsRevInt st.p q := by
    change writeAt bfs1.bfsRevInt st.p q = writeAt st.bfs.bfsRevInt st.p q
    have h1 : bfs1.bfsRevInt = st.bfs.bfsRevInt := by
      dsimp only [bfs1]; split_ifs <;> rfl
    rw [h1]
  have hbfs2_bfsLevel : bfs2.bfsLevel = st.bfs.bfsLevel := by
    change bfs1.bfsLevel = st.bfs.bfsLevel
    dsimp only [bfs1]; split_ifs <;> rfl
  have hbfs2_bfsInt : ∀ v, bfs2.bfsInt v = if v = q then some st.p else st.bfs.bfsInt v := by
    intro v
    change (if v = q then some st.p else bfs1.bfsInt v) = _
    have h1 : bfs1.bfsInt v = st.bfs.bfsInt v := by
      dsimp only [bfs1]; split_ifs <;> rfl
    rw [h1]
  have hbfs2_pred : ∀ v, bfs2.pred v = if v = q then some node else st.bfs.pred v := by
    intro v
    change bfs1.pred v = _
    dsimp only [bfs1]
    rw [hcond_eq]
    rcases hcase with ⟨rfl, hp0, _⟩ | ⟨rfl, _, _, _, _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmon : st.monitor q = true <;> by_cases hvq : v = q
      · subst v; simp [hmon, hq_pred_old, hp0]
      · simp [hmon, hvq]
      · subst v; simp [hmon, hq_pred_old, hp0]
      · simp [hmon, hvq]
    · simp
  have hq_lvl0_of_unmon : changelvl = false → st.monitor q = false → S₀.level q = some lvl := by
    intro hcf hmon
    rcases hcase with ⟨_, hp0, _⟩ | ⟨hct, _, _, _, _⟩
    · have hnode_not_scan : node ∉ st.work.scannedVertices := by
        intro hns
        have := (hI.monitor_rem_complete node curIdx q le_rfl hcur_le hnode hns hp0
          hq_not_pre hq_dist hq_opt).1
        rw [hmon] at this; cases this
      have hnode_ex : st.exclude node = false :=
        hprev_excl node curIdx (by have := hI.p_ge; omega) hnode hnode_not_scan
      have hnode_lvl0 : S₀.level node = some (lvl - 1) :=
        (hI.unscanned_order node curIdx (by have := hI.p_ge; omega) hnode
          hnode_not_scan hnode_ex).1.trans hnode_lvl
      rcases (hS₀.invI1.pred_spec hp0).2 with ⟨d, hd, hdl⟩
      rw [hnode_lvl0] at hd
      have hdeq : lvl - 1 = d := Option.some.inj hd
      have := hI.lvl_ge
      simpa [← hdeq, show lvl - 1 + 1 = lvl by omega] using hdl
    · rw [hcf] at hct; cases hct
  have hbfs2_level : ∀ v, bfs2.level v = if v = q then some lvl else st.bfs.level v := by
    intro v
    change bfs1.level v = _
    dsimp only [bfs1]
    rw [hcond_eq]
    rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩
    · by_cases hmon : st.monitor q = true
      · simp [hmon]
      · have hmon_f : st.monitor q = false := Bool.eq_false_iff.mpr hmon
        simp only [Bool.false_eq_true, ↓reduceIte, hmon_f]
        by_cases hvq : v = q
        · subst v; simp [hq_lvl_old, hq_lvl0_of_unmon rfl hmon_f]
        · simp [hvq]
    · simp
  have hbfs2_succ_node : bfs2.succ node =
      if changelvl then st.bfs.succ node ++ [q] else st.bfs.succ node := by
    change bfs1.succ node = _
    dsimp only [bfs1]
    rw [hcond_eq]
    rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, hne, _, _, _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [↓reduceIte]
      cases hpm : st.bfs.pred q with
      | none => rfl
      | some oldP =>
        have hne' : node ≠ oldP := fun h ↦ hne (hq_pred_old.symm.trans (h ▸ hpm))
        simp [hne']
  have hbfs2_succ_ne_node : ∀ u, u ≠ node → bfs2.succ u =
      if changelvl && (S₀.pred q == some u) then (st.bfs.succ u).erase q else st.bfs.succ u := by
    intro u hun
    change bfs1.succ u = _
    dsimp only [bfs1]
    rw [hcond_eq]
    rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _⟩
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [Bool.true_and, ↓reduceIte, hun]
      rw [hq_pred_old]
      cases hp0 : S₀.pred q with
      | none => simp
      | some oldP =>
        by_cases huo : u = oldP
        · subst huo; simp
        · have hb : (some oldP == some u) = false :=
            beq_false_of_ne (fun h ↦ huo (Option.some.inj h).symm)
          simp [huo, hb]
  -- Useful prefix/length lemmas on `bfs2`.
  have hp_le : st.p ≤ st.bfs.bfsRevInt.length := hI.p_le_revLen
  have hbfs2_len : bfs2.bfsRevInt.length = max st.bfs.bfsRevInt.length (st.p + 1) := by
    rw [hbfs2_revInt, writeAt_length st.bfs.bfsRevInt q hp_le]
  have hbfs2_inPre : ∀ v, InPrefix bfs2 (st.p + 1) v ↔ InPrefix st.bfs st.p v ∨ v = q := fun v ↦
    inPrefix_writeAt_iff hp_le hbfs2_revInt
  have hbfs2_rev_lt : ∀ i < st.p, bfs2.bfsRevInt[i]? = st.bfs.bfsRevInt[i]? := fun i hi ↦ by
    rw [hbfs2_revInt, writeAt_getElem?_of_lt st.bfs.bfsRevInt q hp_le hi]
  have hbfs2_rev_self : bfs2.bfsRevInt[st.p]? = some q := by
    rw [hbfs2_revInt, writeAt_getElem?_self st.bfs.bfsRevInt q hp_le]
  have hbfs2_opt_iff : ∀ u v,
      IsOptParent G' bfs2 (end₀ + 1) u v ↔ IsOptParent G' st.bfs (end₀ + 1) u v := fun u v ↦
    isOptParent_congr
      (fun i hi ↦ hbfs2_rev_lt i (by have := hI.p_ge; omega))
      (fun w hw ↦ by
        have hne : w ≠ q := hq_ne_pre w (hw.mono hI.p_ge)
        simp [hbfs2_bfsInt, hne])
  have hbfs2_treePath : ∀ w, InPrefix st.bfs st.p w →
      Relation.ReflTransGen st.bfs.treeDigraph.Adj y w →
      Relation.ReflTransGen bfs2.treeDigraph.Adj y w := fun w hw hp ↦
    treePath_preserved
      (fun v u hv hpu ↦ (hI.pred_prefix_spec v u hv hpu).2.1.mono hI.p_ge)
      (fun v hv ↦ by simp [hbfs2_pred, hq_ne_pre v hv])
      hp hw
  -- `isNew` matches `(st.bfs.bfsInt q).isNone`.
  have hisNew_eq : isNew = (st.bfs.bfsInt q).isNone := by
    change (st.bfs.level q).isNone = (st.bfs.bfsInt q).isNone
    rw [hq_lvl_old, hq_bi_old]
    have hiff := hS₀.bfsInt_isSome_iff q
    cases hl : S₀.level q <;> cases hb : S₀.bfsInt q <;> simp_all
  -- Prove `IncBaseInv` for `st2` (before optional `incScanSucc`).
  have hI2 : IncBaseInv G r x y A.adjSucc S₀ lx lvl start₀ end₀ curIdx st2 := by
    refine
      { lvl_ge := hI.lvl_ge
        range_valid := hI.range_valid
        p_ge := by change end₀ + 1 ≤ st.p + 1; have := hI.p_ge; omega
        p_le_revLen := by change st.p + 1 ≤ bfs2.bfsRevInt.length; rw [hbfs2_len]; omega
        revLen_eq := by
          change bfs2.bfsRevInt.length = max S₀.bfsRevInt.length (st.p + 1)
          rw [hbfs2_len, hI.revLen_eq]; omega
        numDisc_eq := by
          change (if isNew then st.numDiscovered + 1 else st.numDiscovered) =
            (Finset.univ.filter fun v : V ↦ (bfs2.bfsInt v).isSome).card
          have hcard := bfsInt_card_update st.bfs.bfsInt q st.p
          have heqf : (Finset.univ.filter fun v : V ↦ (bfs2.bfsInt v).isSome) =
              (Finset.univ.filter fun v : V ↦
                (if v = q then some st.p else st.bfs.bfsInt v).isSome) := by
            ext v; simp [hbfs2_bfsInt]
          rw [heqf, hcard, ← hisNew_eq, hI.numDisc_eq]
        prefix_nodup := fun i j hi hj heq ↦ by
          change i < st.p + 1 at hi; change j < st.p + 1 at hj
          change bfs2.bfsRevInt[i]? = bfs2.bfsRevInt[j]? at heq
          by_cases hip : i < st.p <;> by_cases hjp : j < st.p
          · rw [hbfs2_rev_lt i hip, hbfs2_rev_lt j hjp] at heq
            exact hI.prefix_nodup i j hip hjp heq
          · have hje : j = st.p := by omega
            subst hje
            rw [hbfs2_rev_lt i hip, hbfs2_rev_self] at heq
            exact (hq_not_pre ⟨i, hip, heq⟩).elim
          · have hie : i = st.p := by omega
            subst hie
            rw [hbfs2_rev_self, hbfs2_rev_lt j hjp] at heq
            exact (hq_not_pre ⟨j, hjp, heq.symm⟩).elim
          · omega
        revInt_zero := by
          change bfs2.bfsRevInt[0]? = some r
          rw [hbfs2_rev_lt 0 (by have := hI.p_ge; omega)]
          exact hI.revInt_zero
        bfsInt_prefix := fun i v hi hget ↦ by
          change i < st.p + 1 at hi; change bfs2.bfsRevInt[i]? = some v at hget
          change bfs2.bfsInt v = some i
          rw [hbfs2_bfsInt]
          by_cases hip : i < st.p
          · rw [hbfs2_rev_lt i hip] at hget
            have hvne : v ≠ q := hq_ne_pre v ⟨i, hip, hget⟩
            simp [hvne, hI.bfsInt_prefix i v hip hget]
          · have hie : i = st.p := by omega
            subst hie
            rw [hbfs2_rev_self] at hget
            have hvq : v = q := (Option.some.inj hget).symm
            subst v; simp
        prefix_dist_lt := fun v ↦ by
          have hpre_eq : InPrefix bfs2 (end₀ + 1) v ↔ InPrefix st.bfs (end₀ + 1) v := by
            constructor <;> rintro ⟨i, hi, hget⟩
            · exact ⟨i, hi, (hbfs2_rev_lt i (by have := hI.p_ge; omega)).symm.trans hget⟩
            · exact ⟨i, hi, (hbfs2_rev_lt i (by have := hI.p_ge; omega)).trans hget⟩
          exact hpre_eq.trans (hI.prefix_dist_lt v)
        prefix_cur_lvl := fun i v hi_lo hi_hi hget ↦ by
          change i < st.p + 1 at hi_hi; change bfs2.bfsRevInt[i]? = some v at hget
          by_cases hip : i < st.p
          · rw [hbfs2_rev_lt i hip] at hget
            have hpre : InPrefix st.bfs st.p v := ⟨i, hip, hget⟩
            have hvne : v ≠ q := hq_ne_pre v hpre
            rcases hI.prefix_cur_lvl i v hi_lo hip hget with
              ⟨hd, hl, u, pu_idx, hpu, hbiu, hlo, hhi⟩
            have hu_pre : InPrefix st.bfs st.p u :=
              (hI.pred_prefix_spec v u hpre hpu).2.1.mono hI.p_ge
            refine ⟨hd, by change bfs2.level v = some lvl; simp [hbfs2_level, hvne, hl],
              u, pu_idx, by change bfs2.pred v = some u; simp [hbfs2_pred, hvne, hpu],
              by change bfs2.bfsInt u = some pu_idx; simp [hbfs2_bfsInt, hq_ne_pre u hu_pre, hbiu],
              hlo, hhi⟩
          · have hie : i = st.p := by omega
            subst hie
            rw [hbfs2_rev_self] at hget
            have hvq : v = q := (Option.some.inj hget).symm
            subst v
            have hnode_ne : node ≠ q := hq_ne_pre node ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
            exact ⟨hq_dist, by change bfs2.level q = some lvl; simp [hbfs2_level],
              node, curIdx, by change bfs2.pred q = some node; simp [hbfs2_pred],
              by change bfs2.bfsInt node = some curIdx; simp [hbfs2_bfsInt, hnode_ne, hnode_bi],
              hcur_ge, le_rfl⟩
        level_prefix := fun v d hv ↦ by
          change InPrefix bfs2 (st.p + 1) v at hv
          change bfs2.level v = some d ↔ dist G' r v = d
          rw [hbfs2_inPre] at hv
          rcases hv with hvpre | hvq
          · have hvne : v ≠ q := hq_ne_pre v hvpre
            simp only [hbfs2_level v, hvne, ↓reduceIte]
            exact hI.level_prefix v d hvpre
          · subst v
            simp only [G', hbfs2_level q, ↓reduceIte, hq_dist]
            constructor
            · intro h; exact congrArg Nat.cast (Option.some.inj h)
            · intro h; exact congrArg some (Nat.cast_injective h)
        level_root := by
          change bfs2.level r = some 0
          simp only [hbfs2_level r, hq_ne_r.symm, ↓reduceIte]
          exact hI.level_root
        pred_root := by
          change bfs2.pred r = none
          simp only [hbfs2_pred r, hq_ne_r.symm, ↓reduceIte]
          exact hI.pred_root
        pred_prefix_spec := fun v u hv hpu ↦ by
          change InPrefix bfs2 (st.p + 1) v at hv
          change bfs2.pred v = some u at hpu
          rw [hbfs2_inPre] at hv
          rw [hbfs2_pred v] at hpu
          rcases hv with hvpre | hvq
          · have hvne : v ≠ q := hq_ne_pre v hvpre
            simp only [hvne, ↓reduceIte] at hpu
            rcases hI.pred_prefix_spec v u hvpre hpu with ⟨hadj, hupre, d, hlu, hlv⟩
            have hune : u ≠ q := hq_ne_pre u (hupre.mono hI.p_ge)
            refine ⟨hadj, ?_, d, ?_, ?_⟩
            · rcases hupre with ⟨j, hj, hget⟩
              exact ⟨j, hj, (hbfs2_rev_lt j (by have := hI.p_ge; omega)).trans hget⟩
            · change bfs2.level u = some d; simp only [hbfs2_level u, hune, ↓reduceIte]; exact hlu
            · change bfs2.level v = some (d + 1)
              simp only [hbfs2_level v, hvne, ↓reduceIte]; exact hlv
          · subst v
            simp only [↓reduceIte] at hpu
            have hu_eq : node = u := Option.some.inj hpu
            subst u
            have hnode_ne : node ≠ q :=
              hq_ne_pre node ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
            refine ⟨hq_opt.1, ⟨curIdx, by omega,
              (hbfs2_rev_lt curIdx (by have := hI.p_ge; omega)).trans hnode⟩,
              lvl - 1, ?_, ?_⟩
            · change bfs2.level node = some (lvl - 1)
              simp only [hbfs2_level node, hnode_ne, ↓reduceIte]; exact hnode_lvl
            · change bfs2.level q = some (lvl - 1 + 1)
              have := hI.lvl_ge
              simp only [hbfs2_level q, ↓reduceIte, show lvl - 1 + 1 = lvl by omega]
        pred_prefix_isSome := fun v hv hvne_r ↦ by
          change InPrefix bfs2 (st.p + 1) v at hv
          change (bfs2.pred v).isSome = true
          rw [hbfs2_inPre] at hv
          rw [hbfs2_pred v]
          rcases hv with hvpre | hvq
          · simp only [hq_ne_pre v hvpre, ↓reduceIte]
            exact hI.pred_prefix_isSome v hvpre hvne_r
          · subst v; simp
        bfsLevel_len_ge := by
          change lvl ≤ bfs2.bfsLevel.length; rw [hbfs2_bfsLevel]; exact hI.bfsLevel_len_ge
        bfsLevel_zero := by
          change bfs2.bfsLevel[0]? = some 0; rw [hbfs2_bfsLevel]; exact hI.bfsLevel_zero
        bfsLevel_strictMono := fun l₁ l₂ h₁ h₂ hlt hlt₂ ↦ by
          simp only [st2, hbfs2_bfsLevel] at h₁ h₂ ⊢
          exact hI.bfsLevel_strictMono l₁ l₂ h₁ h₂ hlt hlt₂
        bfsLevel_prev := by
          change bfs2.bfsLevel[lvl - 1]? = some end₀
          rw [hbfs2_bfsLevel]; exact hI.bfsLevel_prev
        start₀_eq := by
          change start₀ = bfs2.levelStart (lvl - 1)
          rw [levelStart_congr hbfs2_bfsLevel]; exact hI.start₀_eq
        level_block_prev := fun l hl hlt i hi hi_end ↦ by
          change l < bfs2.bfsLevel.length at hl
          change bfs2.level bfs2.bfsRevInt[i] = some l ↔
            bfs2.levelStart l ≤ i ∧ i ≤ bfs2.bfsLevel[l]
          have hl_st : l < st.bfs.bfsLevel.length := by rwa [← hbfs2_bfsLevel]
          have hi_st : i < st.bfs.bfsRevInt.length := by
            have := hI.p_ge; have := hI.p_le_revLen; omega
          have hget_eq : bfs2.bfsRevInt[i] = st.bfs.bfsRevInt[i] := by
            have h1 := hbfs2_rev_lt i (by have := hI.p_ge; omega)
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi_st] at h1
            exact Option.some.inj h1
          have hne_q : st.bfs.bfsRevInt[i] ≠ q :=
            hq_ne_pre _ ⟨i, by have := hI.p_ge; omega, List.getElem?_eq_getElem hi_st⟩
          have hbl_el : bfs2.bfsLevel[l] = st.bfs.bfsLevel[l] := by simp [hbfs2_bfsLevel]
          simp only [hget_eq, hbfs2_level, hne_q, ↓reduceIte,
            levelStart_congr hbfs2_bfsLevel, hbl_el]
          exact hI.level_block_prev l hl_st hlt i hi_st hi_end
        opt_parent_prefix := fun v u hv hpu ↦ by
          change InPrefix bfs2 (st.p + 1) v at hv
          change bfs2.pred v = some u at hpu
          rw [hbfs2_opt_iff]
          rw [hbfs2_inPre] at hv
          rw [hbfs2_pred v] at hpu
          rcases hv with hvpre | rfl
          · simp only [hq_ne_pre v hvpre, ↓reduceIte] at hpu
            exact hI.opt_parent_prefix v u hvpre hpu
          · simp only [↓reduceIte] at hpu
            exact (Option.some.inj hpu) ▸ hq_opt
        parent_mono_prefix := fun i j u v pu pv iu iv hij hj hu hv hpu hpv hiu hiv ↦ by
          change j < st.p + 1 at hj
          change bfs2.bfsRevInt[i]? = some u at hu
          change bfs2.bfsRevInt[j]? = some v at hv
          change bfs2.pred u = some pu at hpu
          change bfs2.pred v = some pv at hpv
          change bfs2.bfsInt pu = some iu at hiu
          change bfs2.bfsInt pv = some iv at hiv
          have hip : i < st.p := by omega
          rw [hbfs2_rev_lt i hip] at hu
          have hu_pre : InPrefix st.bfs st.p u := ⟨i, hip, hu⟩
          have hu_ne : u ≠ q := hq_ne_pre u hu_pre
          simp only [hbfs2_pred u, hu_ne, ↓reduceIte] at hpu
          have hpu_pre : InPrefix st.bfs (end₀ + 1) pu := (hI.pred_prefix_spec u pu hu_pre hpu).2.1
          have hpu_ne : pu ≠ q := hq_ne_pre pu (hpu_pre.mono hI.p_ge)
          simp only [hbfs2_bfsInt pu, hpu_ne, ↓reduceIte] at hiu
          by_cases hjp : j < st.p
          · rw [hbfs2_rev_lt j hjp] at hv
            have hv_pre : InPrefix st.bfs st.p v := ⟨j, hjp, hv⟩
            have hv_ne : v ≠ q := hq_ne_pre v hv_pre
            simp only [hbfs2_pred v, hv_ne, ↓reduceIte] at hpv
            have hpv_pre : InPrefix st.bfs (end₀ + 1) pv :=
              (hI.pred_prefix_spec v pv hv_pre hpv).2.1
            have hpv_ne : pv ≠ q := hq_ne_pre pv (hpv_pre.mono hI.p_ge)
            simp only [hbfs2_bfsInt pv, hpv_ne, ↓reduceIte] at hiv
            exact hI.parent_mono_prefix i j u v pu pv iu iv hij hjp hu hv hpu hpv hiu hiv
          · have hje : j = st.p := by omega
            subst hje
            rw [hbfs2_rev_self] at hv
            have hvq : v = q := (Option.some.inj hv).symm
            subst v
            simp only [hbfs2_pred q, ↓reduceIte] at hpv
            have hpveq : pv = node := (Option.some.inj hpv).symm
            subst pv
            have hnode_ne : node ≠ q :=
              hq_ne_pre node ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
            simp only [hbfs2_bfsInt node, hnode_ne, ↓reduceIte, hnode_bi] at hiv
            have hiveq : iv = curIdx := (Option.some.inj hiv).symm
            subst iv
            by_cases hi_end : i < end₀ + 1
            · -- `u` is at level `< lvl`, so `pu` is at level `< lvl - 1`, giving `iu < start₀`.
              rcases hI.pred_prefix_spec u pu hu_pre hpu with ⟨_, _, du, hlu, hlv⟩
              rcases (hI.prefix_dist_lt u).mp ⟨i, hi_end, hu⟩ with ⟨d_u, hd_u_lt, hd_u_eq⟩
              have hlvu : st.bfs.level u = some d_u := (hI.level_prefix u d_u hu_pre).mpr hd_u_eq
              rw [hlv] at hlvu
              have hdu_lt : du < lvl - 1 := by
                have := Option.some.inj hlvu; omega
              rcases hpu_pre with ⟨jpu, hjpu_lt, hjpu_get⟩
              have hjpu_eq : jpu = iu := Option.some.inj
                ((hI.bfsInt_prefix jpu pu (by have := hI.p_ge; omega) hjpu_get).symm.trans hiu)
              subst hjpu_eq
              have hdu_len : du < st.bfs.bfsLevel.length := by
                have := hI.bfsLevel_len_ge; omega
              have hjpu_len : jpu < st.bfs.bfsRevInt.length := by
                have := hI.p_ge; have := hI.p_le_revLen; omega
              have hblk := (hI.level_block_prev du hdu_len (by omega) jpu hjpu_len hjpu_lt).mp (by
                rw [List.getElem?_eq_getElem hjpu_len] at hjpu_get
                rwa [Option.some.inj hjpu_get])
              have hlm1 : lvl - 1 < st.bfs.bfsLevel.length := by
                have := hI.lvl_ge; have := hI.bfsLevel_len_ge; omega
              have hsm_lt : jpu < start₀ := by
                rw [hI.start₀_eq]
                cases hlm : lvl - 1 with
                | zero => omega
                | succ m =>
                  rw [BFSState.levelStart_succ, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by omega)]
                  simp only [Option.getD_some]
                  by_cases hdm : du = m
                  · subst hdm; omega
                  · have hst := hI.bfsLevel_strictMono du m hdu_len (by omega) (by omega) (by omega)
                    omega
              omega
            · rcases hI.prefix_cur_lvl i u (by omega) hip hu with
                ⟨_, _, pu', ipu', hpu', hipu', _, hipu'_le⟩
              have hpueq : pu = pu' := Option.some.inj (hpu.symm.trans hpu')
              subst hpueq
              have hiueq : iu = ipu' := Option.some.inj (hiu.symm.trans hipu')
              omega
        done_parents_complete := fun u iu v hiu hu hd hopt ↦ by
          change bfs2.bfsRevInt[iu]? = some u at hu
          rw [hbfs2_rev_lt iu (by have := hI.range_valid.2; have := hI.p_ge; omega)] at hu
          rw [hbfs2_opt_iff] at hopt
          exact (hbfs2_inPre v).mpr (Or.inl (hI.done_parents_complete u iu v hiu hu hd hopt))
        succ_done := fun u iu hiu hu ↦ by
          change bfs2.bfsRevInt[iu]? = some u at hu
          have hiu_end : iu < end₀ + 1 := by have := hI.range_valid.2; omega
          rw [hbfs2_rev_lt iu (by have := hI.p_ge; omega)] at hu
          have hun : u ≠ node := by
            intro heq; subst heq
            have := hI.prefix_nodup iu curIdx (by have := hI.p_ge; omega)
              (by have := hI.p_ge; omega) (hu.trans hnode.symm)
            omega
          have hu_not_oldP : S₀.pred q ≠ some u := by
            intro hp0
            have hadj : G'.Adj u q := addEdge_adj.mpr (Or.inl (hS₀.invI1.pred_spec hp0).1)
            rcases hq_opt.2.2 u ⟨iu, hiu_end, hu⟩ hadj with ⟨in_, iu', hin, hiu', hle⟩
            rw [hnode_bi] at hin
            rw [hI.bfsInt_prefix iu u (by have := hI.p_ge; omega) hu] at hiu'
            have := Option.some.inj hin; have := Option.some.inj hiu'
            omega
          have hsucc_eq : bfs2.succ u = st.bfs.succ u := by
            rw [hbfs2_succ_ne_node u hun]
            have hb : (S₀.pred q == some u) = false := beq_false_of_ne hu_not_oldP
            simp [hb]
          rcases hI.succ_done u iu hiu hu with ⟨hnd, hmem, hch⟩
          refine ⟨hsucc_eq ▸ hnd, fun w ↦ ?_, ?_⟩
          · rw [hsucc_eq, hmem, hbfs2_inPre, hbfs2_pred]
            constructor
            · rintro ⟨hwpre, hpw⟩
              exact ⟨Or.inl hwpre, by simp only [hq_ne_pre w hwpre, ↓reduceIte]; exact hpw⟩
            · rintro ⟨hwpre | rfl, hpw⟩
              · simp only [hq_ne_pre w hwpre, ↓reduceIte] at hpw
                exact ⟨hwpre, hpw⟩
              · simp only [↓reduceIte] at hpw
                exact (hun (Option.some.inj hpw).symm).elim
          · rw [hsucc_eq]
            refine isChain_imp_of_mem hch fun a b ha hb ⟨ia, ib, hia, hib, hlt⟩ ↦ ?_
            have ha_pre : InPrefix st.bfs st.p a := (hmem a).mp ha |>.1
            have hb_pre : InPrefix st.bfs st.p b := (hmem b).mp hb |>.1
            exact ⟨ia, ib,
              by change bfs2.bfsInt a = _
                 simp only [hbfs2_bfsInt, hq_ne_pre a ha_pre, ↓reduceIte]; exact hia,
              by change bfs2.bfsInt b = _
                 simp only [hbfs2_bfsInt, hq_ne_pre b hb_pre, ↓reduceIte]; exact hib,
              hlt⟩
        succ_after := fun u hnot ↦ by
          have hnot' : ¬ ∃ iu ≤ curIdx, iu < end₀ + 1 ∧ st.bfs.bfsRevInt[iu]? = some u := by
            rintro ⟨iu, h1, h2, h3⟩
            exact hnot ⟨iu, h1, h2, (hbfs2_rev_lt iu (by have := hI.p_ge; omega)).trans h3⟩
          have hun : u ≠ node := fun h ↦
            hnot' ⟨curIdx, le_rfl, by omega, h ▸ hnode⟩
          rcases hI.succ_after u hnot' with ⟨hnd, hmem, hch⟩
          rw [hbfs2_succ_ne_node u hun]
          by_cases hchq : changelvl = true ∧ S₀.pred q = some u
          · rcases hchq with ⟨hct, hp0⟩
            simp only [hct, hp0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            refine ⟨hnd.erase q, fun w ↦ ?_, isChain_bfsInt_sublist List.erase_sublist hch⟩
            rw [hnd.mem_erase_iff, hmem, hbfs2_inPre]
            tauto
          · have hbf : (changelvl && (S₀.pred q == some u)) = false := by
              cases changelvl with
              | false => rfl
              | true => simp only [Bool.true_and]; exact beq_false_of_ne (fun h ↦ hchq ⟨rfl, h⟩)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hnd, fun w ↦ ?_, hch⟩
            rw [hmem, hbfs2_inPre]
            have hne_pred : S₀.pred q ≠ some u := by
              rcases hcase with ⟨_, hp0, _⟩ | ⟨hct, _, _, _, _⟩
              · rw [hp0]; intro h; exact hun (Option.some.inj h).symm
              · exact fun h ↦ hchq ⟨hct, h⟩
            constructor
            · rintro ⟨hnpre, hpw⟩
              refine ⟨?_, hpw⟩
              rintro (hpre | rfl)
              · exact hnpre hpre
              · exact hne_pred hpw
            · rintro ⟨hn, hpw⟩
              exact ⟨fun h ↦ hn (Or.inl h), hpw⟩
        unfin_level := fun v hv ↦ by
          change ¬ InPrefix bfs2 (st.p + 1) v at hv
          rw [hbfs2_inPre] at hv
          have hvne : v ≠ q := fun h ↦ hv (Or.inr h)
          change bfs2.level v = S₀.level v
          simp only [hbfs2_level v, hvne, ↓reduceIte]
          exact hI.unfin_level v (fun h ↦ hv (Or.inl h))
        unfin_pred := fun v hv ↦ by
          change ¬ InPrefix bfs2 (st.p + 1) v at hv
          rw [hbfs2_inPre] at hv
          have hvne : v ≠ q := fun h ↦ hv (Or.inr h)
          change bfs2.pred v = S₀.pred v
          simp only [hbfs2_pred v, hvne, ↓reduceIte]
          exact hI.unfin_pred v (fun h ↦ hv (Or.inl h))
        unfin_bfsInt := fun v hv ↦ by
          change ¬ InPrefix bfs2 (st.p + 1) v at hv
          rw [hbfs2_inPre] at hv
          have hvne : v ≠ q := fun h ↦ hv (Or.inr h)
          change bfs2.bfsInt v = S₀.bfsInt v
          simp only [hbfs2_bfsInt v, hvne, ↓reduceIte]
          exact hI.unfin_bfsInt v (fun h ↦ hv (Or.inl h))
        revInt_suffix := fun i hi ↦ by
          change st.p + 1 ≤ i at hi
          change bfs2.bfsRevInt[i]? = S₀.bfsRevInt[i]?
          rw [hbfs2_revInt, writeAt_getElem?_of_gt st.bfs.bfsRevInt q hp_le (by omega)]
          exact hI.revInt_suffix i (by omega)
        thisLevel_dom_lvl := fun u hu ↦ by
          rcases hI.thisLevel_dom_lvl u hu with ⟨iu, h1, h2, h3⟩
          exact ⟨iu, h1, h2, (hbfs2_rev_lt iu (by have := hI.p_ge; omega)).trans h3⟩
        thisLevel_bucket_spec := fun u qs hqs ↦ by
          rcases hI.thisLevel_bucket_spec u qs hqs with ⟨hnd, hmem⟩
          refine ⟨hnd, fun a ha ↦ ?_⟩
          rcases hmem a ha with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, (hbfs2_opt_iff u a).mpr h2, h3, h4, h5, h6⟩
        thisLevel_complete := fun u iu v h1 h2 h3 h4 h5 h6 ↦ by
          change bfs2.bfsRevInt[iu]? = some u at h3
          rw [hbfs2_rev_lt iu (by have := hI.p_ge; omega)] at h3
          rw [hbfs2_opt_iff] at h5
          exact hI.thisLevel_complete u iu v h1 h2 h3 h4 h5 h6
        nextLevel_nonempty_iff := hI.nextLevel_nonempty_iff
        nextLevel_has_dist_succ := hI.nextLevel_has_dist_succ
        nextLevel_dom_cur := fun q' hq' ↦ by
          rcases hI.nextLevel_dom_cur q' hq' with ⟨iq', h1, h2, h3, h4⟩
          exact ⟨iq', h1, show iq' < st.p + 1 by omega, (hbfs2_rev_lt iq' h2).trans h3,
            hbfs2_treePath q' ⟨iq', h2, h3⟩ h4⟩
        nextLevel_bucket_spec := fun q' zs hzs ↦ by
          rcases hI.nextLevel_bucket_spec q' zs hzs with ⟨hnd, hmem⟩
          rcases hI.nextLevel_dom_cur q' (by rw [hzs]; rfl) with ⟨iq'0, _, hiq'0_lt, hq'0_get, _⟩
          have hq'_ne : q' ≠ q := hq_ne_pre q' ⟨iq'0, hiq'0_lt, hq'0_get⟩
          refine ⟨hnd, fun z hz ↦ ?_⟩
          rcases hmem z hz with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hz_ne_q : z ≠ q := by
            intro heq; subst heq; rw [hq_dist] at h1
            have : lvl = lvl + 1 := Nat.cast_injective h1; omega
          refine ⟨h1, h2, fun hpre ↦ ((hbfs2_inPre z).mp hpre).elim h3 hz_ne_q, h4, h5, h6, ?_⟩
          intro q'' iq'' iq' hiq''_lo hiq''_lt hq''_get hiq' hq''_adj
          change iq'' < st.p + 1 at hiq''_lt
          change bfs2.bfsRevInt[iq'']? = some q'' at hq''_get
          change bfs2.bfsInt q' = some iq' at hiq'
          simp only [hbfs2_bfsInt q', hq'_ne, ↓reduceIte] at hiq'
          by_cases hiq''_p : iq'' < st.p
          · rw [hbfs2_rev_lt iq'' hiq''_p] at hq''_get
            exact h7 q'' iq'' iq' hiq''_lo hiq''_p hq''_get hiq' hq''_adj
          · have hiq'_eq : iq' = iq'0 := Option.some.inj
              (hiq'.symm.trans (hI.bfsInt_prefix iq'0 q' hiq'0_lt hq'0_get))
            omega
        nextLevel_covered := fun q' iq' z hiq'_lo hiq'_lt hq'_get hq'_scan hq'_adj hzd hno ↦ by
          change iq' < st.p + 1 at hiq'_lt
          change bfs2.bfsRevInt[iq']? = some q' at hq'_get
          have hq'_ne : q' ≠ q := fun h ↦ hq_not_scan (h ▸ hq'_scan)
          have hiq'_lt_p : iq' < st.p := by
            by_contra hge
            have hie : iq' = st.p := by omega
            subst hie
            rw [hbfs2_rev_self] at hq'_get
            exact hq'_ne (Option.some.inj hq'_get).symm
          rw [hbfs2_rev_lt iq' hiq'_lt_p] at hq'_get
          exact hI.nextLevel_covered q' iq' z hiq'_lo hiq'_lt_p hq'_get hq'_scan hq'_adj hzd
            (fun q'' iq'' h1 h2 h3 ↦ hno q'' iq'' h1 h2
              ((hbfs2_rev_lt iq'' (by omega)).trans h3))
        monitor_unfin_spec := fun z hz hmon ↦ by
          change ¬ InPrefix bfs2 (st.p + 1) z at hz
          rw [hbfs2_inPre] at hz
          rcases hI.monitor_unfin_spec z (fun h ↦ hz (Or.inl h)) hmon with ⟨hex, hdisj⟩
          refine ⟨hex, ?_⟩
          rcases hdisj with ⟨hd, u, iu, h1, h2, h3, h4, h5, h6⟩ |
              ⟨hd, q', iq', h1, h2, h3, h4, h5, h6⟩
          · exact Or.inl ⟨hd, u, iu, h1, h2,
              (hbfs2_rev_lt iu (by have := hI.p_ge; omega)).trans h3, h4, h5, h6⟩
          · exact Or.inr ⟨hd, q', iq', h1, show iq' < st.p + 1 by omega,
              (hbfs2_rev_lt iq' h2).trans h3, h4, h5,
              hbfs2_treePath q' ⟨iq', h2, h3⟩ h6⟩
        monitor_rem_complete := fun u iu v h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
          change bfs2.bfsRevInt[iu]? = some u at h3
          rw [hbfs2_rev_lt iu (by have := hI.p_ge; omega)] at h3
          rw [hbfs2_inPre] at h6
          rw [hbfs2_opt_iff] at h8
          exact hI.monitor_rem_complete u iu v h1 h2 h3 h4 h5 (fun h ↦ h6 (Or.inl h)) h7 h8
        exclude_sound := fun z hex hnot ↦ by
          change ¬ InPrefix bfs2 (st.p + 1) z at hnot
          rw [hbfs2_inPre] at hnot
          exact hI.exclude_sound z hex (fun h ↦ hnot (Or.inl h))
        unscanned_order := fun u iu hiu hget hnot hex ↦ by
          change iu < st.p + 1 at hiu
          change bfs2.bfsRevInt[iu]? = some u at hget
          by_cases hip : iu < st.p
          · rw [hbfs2_rev_lt iu hip] at hget
            have hune : u ≠ q := hq_ne_pre u ⟨iu, hip, hget⟩
            rcases hI.unscanned_order u iu hip hget hnot hex with ⟨hl, hord⟩
            refine ⟨by change S₀.level u = bfs2.level u
                       simp only [hbfs2_level, hune, ↓reduceIte]; exact hl,
              fun w iw₀ iu₀ h1 h2 h3 ↦ ?_⟩
            rcases hord w iw₀ iu₀ h1 h2 h3 with ⟨iw, hiw, hwget⟩
            exact ⟨iw, hiw, (hbfs2_rev_lt iw (by omega)).trans hwget⟩
          · have hie : iu = st.p := by omega
            subst hie
            rw [hbfs2_rev_self] at hget
            have huq : u = q := (Option.some.inj hget).symm
            subst u
            rcases hcase with ⟨hcf, _, hord_q⟩ | ⟨_, _, _, hex_t, _⟩
            · have hmon_f : st.monitor q = false := by
                cases hm : st.monitor q with
                | false => rfl
                | true =>
                  have := (hI.monitor_unfin_spec q hq_not_pre hm).1
                  rw [hex] at this; cases this
              refine ⟨by change S₀.level q = bfs2.level q
                         simp only [hbfs2_level q, ↓reduceIte]; exact hq_lvl0_of_unmon hcf hmon_f,
                fun w iw₀ iq₀ h1 h2 h3 ↦ ?_⟩
              rcases hord_q hmon_f w iw₀ iq₀ h1 h2 h3 with ⟨iw, hiw, hwget⟩
              exact ⟨iw, hiw, (hbfs2_rev_lt iw hiw).trans hwget⟩
            · rw [hex_t] at hex; cases hex
        scanned_nodup := hI.scanned_nodup
        scanned_in_prefix := fun w hw ↦
          (hbfs2_inPre w).mpr (Or.inl (hI.scanned_in_prefix w hw))
        scanned_in_subtree := fun w hw ↦
          hbfs2_treePath w (hI.scanned_in_prefix w hw) (hI.scanned_in_subtree w hw)
        edgesScanned_eq := hI.edgesScanned_eq
        fastPathSkips_le := hI.fastPathSkips_le
        verticesEmitted_le := by
          change st.work.verticesEmitted + 1 ≤ st.p + 1
          have := hI.verticesEmitted_le; omega }
  -- Now split on `changelvl || st.monitor q` (lines 315–317 of `Incremental.lean`).
  have hemit_eq : incEmitVertex A.adjSucc lvl node changelvl q st =
      if changelvl || st.monitor q then incScanSucc A.adjSucc lvl node q st2 else st2 := rfl
  rw [hemit_eq]
  by_cases hscan : (changelvl || st.monitor q) = true
  · simp only [hscan, ↓reduceIte]
    have hq_sub : Relation.ReflTransGen bfs2.treeDigraph.Adj y q := by
      rcases hcase with ⟨rfl, hp0, _⟩ | ⟨rfl, _, _, _, hq_or⟩
      · have hmon : st.monitor q = true := by simpa using hscan
        rcases (hI.monitor_unfin_spec q hq_not_pre hmon).2 with
          ⟨_, u, iu, _, hiu_end, hu_get, hp0', _, hu_scan⟩ | ⟨hd', _⟩
        · have hun : u = node := Option.some.inj (hp0'.symm.trans hp0)
          subst u
          have hnode_sub := hbfs2_treePath node ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
            (hI.scanned_in_subtree node hu_scan)
          exact hnode_sub.tail ((BFSState.treeDigraph_adj bfs2 node q).mpr (by simp [hbfs2_pred]))
        · rw [hq_dist] at hd'
          have : lvl = lvl + 1 := Nat.cast_injective hd'; omega
      · rcases hq_or with rfl | hnode_scan
        · exact .refl
        · have hnode_sub := hbfs2_treePath node ⟨curIdx, by have := hI.p_ge; omega, hnode⟩
            (hI.scanned_in_subtree node hnode_scan)
          exact hnode_sub.tail ((BFSState.treeDigraph_adj bfs2 node q).mpr (by simp [hbfs2_pred]))
    have hprev_scan' : ∀ pz, InMapBucket st2.thisLevel node pz →
        InPrefix st2.bfs (st2.p - 1) pz → pz ∈ st2.work.scannedVertices := by
      intro pz hbuck hpre
      apply hnode_prev_scanned pz hbuck
      rcases hpre with ⟨i, hi, hget⟩
      have hip : i < st.p := by change i < st.p + 1 - 1 at hi; omega
      exact ⟨i, hip, (hbfs2_rev_lt i hip).symm.trans hget⟩
    have hprev_excl' : ∀ u iu, iu < st2.p - 1 → st2.bfs.bfsRevInt[iu]? = some u →
        u ∉ st2.work.scannedVertices → st2.exclude u = false := by
      intro u iu hiu hget hnot
      have hip : iu < st.p := by change iu < st.p + 1 - 1 at hiu; omega
      exact hprev_excl u iu hip ((hbfs2_rev_lt iu hip).symm.trans hget) hnot
    have hres := incScanSucc_preserves hS₀ hlx hI2 hcur_le
      (show end₀ + 1 < st2.p by change end₀ + 1 < st.p + 1; have := hI.p_ge; omega)
      (by change bfs2.bfsRevInt[st.p + 1 - 1]? = some q; simpa using hbfs2_rev_self)
      hq_sub hq_not_scan hprev_scan' hprev_excl'
    rcases hres with ⟨hbfs_eq, hp_eq, _, htl_eq, hsc_eq, hpv_eq, hfps_eq, _, hnl_sub, hmon_eq,
      hex_pre, hI_fin⟩
    refine ⟨hI_fin, hp_eq, htl_eq, by rw [hbfs_eq]; exact hbfs2_bfsLevel,
      by rw [hbfs_eq]; exact hbfs2_rev_self,
      fun i hi ↦ by rw [hbfs_eq]; exact hbfs2_rev_lt i hi,
      fun v hv ↦ by
        rw [hbfs_eq]
        have hne := hq_ne_pre v hv
        exact ⟨by change bfs2.pred v = _; simp [hbfs2_pred, hne],
          by change bfs2.level v = _; simp [hbfs2_level, hne],
          by change bfs2.bfsInt v = _; simp [hbfs2_bfsInt, hne]⟩,
      by rw [hbfs_eq]; change bfs2.pred q = _; simp [hbfs2_pred],
      by rw [hbfs_eq]; change bfs2.level q = _; simp [hbfs2_level],
      by rw [hbfs_eq]; change bfs2.bfsInt q = _; simp [hbfs2_bfsInt],
      by rw [hbfs_eq]; exact hbfs2_succ_node,
      hpv_eq, hfps_eq, hsc_eq,
      fun q' hq' ↦ by
        rw [hsc_eq]
        rcases hnl_sub q' hq' with rfl | hprev
        · simp
        · exact List.mem_append_left _ (hnl_scanned q' hprev),
      hmon_eq,
      fun u iu hiu hget hnot ↦ by
        rw [hp_eq] at hiu; rw [hbfs_eq] at hget; rw [hsc_eq] at hnot
        change iu < st.p + 1 at hiu
        have hune : u ≠ q := fun h ↦ hnot (by simp [h])
        have hiu_lt : iu < st.p := by
          by_contra hge
          have hie : iu = st.p := by omega
          subst hie; rw [hbfs2_rev_self] at hget
          exact hune (Option.some.inj hget).symm
        rw [hbfs2_rev_lt iu hiu_lt] at hget
        rw [hex_pre u ((hbfs2_inPre u).mpr (Or.inl ⟨iu, hiu_lt, hget⟩))]
        exact hprev_excl u iu hiu_lt hget (fun h ↦ hnot (List.mem_append_left _ h))⟩
  · have hscan_f : (changelvl || st.monitor q) = false := Bool.eq_false_iff.mpr hscan
    simp only [hscan_f, Bool.false_eq_true, ↓reduceIte]
    have hcf : changelvl = false := by cases changelvl <;> simp_all
    have hmon_f : st.monitor q = false := by cases h : st.monitor q <;> simp_all
    have hq_pred0 : S₀.pred q = some node := by
      rcases hcase with ⟨_, hp0, _⟩ | ⟨hct, _, _, _, _⟩
      · exact hp0
      · rw [hcf] at hct; cases hct
    have hq_excl_f : st.exclude q = false := by
      cases hex : st.exclude q with
      | false => rfl
      | true =>
        exfalso
        rcases hI.exclude_sound q hex hq_not_pre with htl | hnl | hm
        · rcases htl with ⟨u, qs, hqs, hqmem⟩
          rcases (hI.thisLevel_bucket_spec u qs hqs).2 q hqmem with ⟨_, hopt_u, hp_ne, _, _, _⟩
          have hu_eq : u = node := hI.isOptParent_unique hopt_u hq_opt
          exact hp_ne (hu_eq ▸ hq_pred0)
        · rcases hnl with ⟨q', zs, hzs, hqmem⟩
          have hd' := ((hI.nextLevel_bucket_spec q' zs hzs).2 q hqmem).1
          rw [hq_dist] at hd'
          have : lvl = lvl + 1 := Nat.cast_injective hd'; omega
        · rw [hmon_f] at hm; cases hm
    refine ⟨hI2, rfl, rfl, hbfs2_bfsLevel, hbfs2_rev_self, hbfs2_rev_lt,
      fun v hv ↦ by
        have hne := hq_ne_pre v hv
        exact ⟨by change bfs2.pred v = _; simp [hbfs2_pred, hne],
          by change bfs2.level v = _; simp [hbfs2_level, hne],
          by change bfs2.bfsInt v = _; simp [hbfs2_bfsInt, hne]⟩,
      by change bfs2.pred q = _; simp [hbfs2_pred],
      by change bfs2.level q = _; simp [hbfs2_level],
      by change bfs2.bfsInt q = _; simp [hbfs2_bfsInt],
      hbfs2_succ_node, rfl, rfl, rfl, hnl_scanned, fun _ _ ↦ rfl,
      fun u iu hiu hget hnot ↦ by
        change iu < st.p + 1 at hiu; change bfs2.bfsRevInt[iu]? = some u at hget
        by_cases hip : iu < st.p
        · rw [hbfs2_rev_lt iu hip] at hget
          exact hprev_excl u iu hip hget hnot
        · have hie : iu = st.p := by omega
          subst hie; rw [hbfs2_rev_self] at hget
          have huq : u = q := (Option.some.inj hget).symm
          subst u; exact hq_excl_f⟩

end EmitPreservation

end Papers.arxiv_2604_12370
