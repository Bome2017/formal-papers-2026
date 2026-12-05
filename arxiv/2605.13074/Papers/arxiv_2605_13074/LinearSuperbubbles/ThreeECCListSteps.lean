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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.UndirDFSProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinStep
public import Papers.arxiv_2605_13074.LinearSuperbubbles.TsinCorrectness
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Tsin 3-ECC List Construction, Amortized Accounting, and Component Labeling

Provides the pure structural lemmas and linear-time Word-RAM helper passes surrounding Tsin's
reverse-preorder absorb-eject loop (`ThreeECCSteps.lean` / `ThreeECCProg.lean`):

1. **Concrete `TsinLists` from a DFS tree** (`tsinListsOfTree`): constructs children, upward
   back-edge (`(loEp e, hiEp e)`), and incoming back-edge (`(hiEp e, loEp e)`) lists directly from
   `adjFromPairs`, enabling reuse of `buildCSRFromPairs`.
2. **Linked-list representation & amortized accounting**: `ListAt` encodes active chains via a
   single `nextB` array without inner-loop mutation, and `UnabsorbedActive` / `absorbedCard`
   certify that every absorption step strictly increments the number of absorbed vertices (`≤ n`).
3. **Word-RAM helper passes**: `initIdProg` (`O(n)`), `emitChildPairsProg` (`O(n)`),
   `emitBackPairsProg` (`O(m)`), and `labelThreeECCProg` (`O(n)`).

## Main definitions

* `Papers.«arxiv-2605.13074».tsinListsOfTree`: `TsinLists` backed by `adjFromPairs`.
* `Papers.«arxiv-2605.13074».ListAt`: linked-list chain representation in `nextB`.
* `Papers.«arxiv-2605.13074».UnabsorbedActive`, `Papers.«arxiv-2605.13074».absorbedCard`:
  amortized absorption accounting for `tsinRun`.
* `Papers.«arxiv-2605.13074».initIdProg`, `Papers.«arxiv-2605.13074».emitChildPairsProg`,
  `Papers.«arxiv-2605.13074».emitBackPairsProg`, `Papers.«arxiv-2605.13074».labelThreeECCProg`:
  linear-time Word-RAM helper programs.

## Main results

* `Papers.«arxiv-2605.13074».initId_spec`, `Papers.«arxiv-2605.13074».emitChildPairs_spec`,
  `Papers.«arxiv-2605.13074».emitBackPairs_spec`, `Papers.«arxiv-2605.13074».labelThreeECC_spec`:
  functional, framing, `ValidHistory`, and `O(n + m)` cost certificates.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Concrete `TsinLists` backed by `adjFromPairs` -/

/-- `(parent v, v)` pairs for all `v ∈ {1, ..., U.n - 1}`. -/
@[expose] def childPairsOf {U : MultiGraph} (T : DFSTree U) : List (Fin U.n × Fin U.n) :=
  (List.finRange (U.n - 1)).map fun i =>
    let v : Fin U.n := ⟨i.val + 1, by have := i.isLt; omega⟩
    (T.parent v, v)

theorem length_childPairsOf {U : MultiGraph} (T : DFSTree U) :
    (childPairsOf T).length = U.n - 1 := by
  simp [childPairsOf]

theorem adjFromPairs_childPairsOf_nodup {U : MultiGraph} (T : DFSTree U) (u : Fin U.n) :
    (adjFromPairs U.n (childPairsOf T) u).Nodup := by
  have hnd_snd : ((childPairsOf T).map Prod.snd).Nodup := by
    unfold childPairsOf
    rw [List.map_map]
    refine (List.nodup_finRange (U.n - 1)).map ?_
    intro a b hab
    have hval := congrArg Fin.val hab; dsimp only [Function.comp] at hval
    exact Fin.ext (by omega)
  exact hnd_snd.sublist (List.Sublist.map Prod.snd List.filter_sublist)

theorem mem_adjFromPairs_childPairsOf_iff {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (u c : Fin U.n) :
    c ∈ adjFromPairs U.n (childPairsOf T) u ↔ c ∈ T.childrenSet u := by
  rw [T.mem_childrenSet, adjFromPairs_eq, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    have hp1 : p.1 = u := by simpa using hp.2
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp.1
    dsimp only at hp1 ⊢
    exact ⟨fun h => by rw [hroot] at h; have := congrArg Fin.val h; dsimp at this; omega, hp1⟩
  · rintro ⟨hcr, hpar⟩
    have hc_pos : 0 < c.val := by
      by_contra h0; apply hcr; rw [hroot]; exact Fin.ext (by dsimp only; omega)
    let i : Fin (U.n - 1) := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hc_eq : (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin U.n) = c :=
      Fin.ext (by dsimp only [i]; omega)
    refine ⟨(T.parent c, c), List.mem_filter.mpr ⟨?_, by simp [hpar]⟩, rfl⟩
    refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
    simp only [hc_eq]

/-- Non-tree edges of `T` in edge-index order. -/
@[expose] noncomputable def backEdgesOf {U : MultiGraph} (T : DFSTree U) : List (Fin U.m) := by
  classical
  exact (List.finRange U.m).filter fun e => decide (¬T.IsTreeEdge e)

theorem length_backEdgesOf_le {U : MultiGraph} (T : DFSTree U) :
    (backEdgesOf T).length ≤ U.m := by
  classical
  unfold backEdgesOf
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem nodup_backEdgesOf {U : MultiGraph} (T : DFSTree U) : (backEdgesOf T).Nodup := by
  classical
  exact (List.nodup_finRange U.m).filter _

theorem mem_backEdgesOf_iff {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) :
    e ∈ backEdgesOf T ↔ ¬T.IsTreeEdge e := by
  classical
  simp [backEdgesOf]

/-- Upward back-edge endpoint pairs `(loEp e, hiEp e)` for all non-tree edges `e`. -/
@[expose] noncomputable def upBackPairsOf {U : MultiGraph} (T : DFSTree U) :
    List (Fin U.n × Fin U.n) :=
  (backEdgesOf T).map fun e => (T.loEp e, T.hiEp e)

/-- Incoming back-edge endpoint pairs `(hiEp e, loEp e)` for all non-tree edges `e`. -/
@[expose] noncomputable def inBackPairsOf {U : MultiGraph} (T : DFSTree U) :
    List (Fin U.n × Fin U.n) :=
  (backEdgesOf T).map fun e => (T.hiEp e, T.loEp e)

/-- Concrete `TsinLists U T` constructed from a DFS tree `T` rooted at `0` and its preorder list. -/
@[expose] noncomputable def tsinListsOfTree {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (order : List (Fin U.n)) (hlen : order.length = U.n)
    (htin : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t) : TsinLists U T where
  order := order
  children := adjFromPairs U.n (childPairsOf T)
  upBack u := (backEdgesOf T).filter fun e => T.loEp e == u
  inBack u := (backEdgesOf T).filter fun e => T.hiEp e == u
  order_length := hlen
  tin_order := htin
  children_nodup := adjFromPairs_childPairsOf_nodup T
  mem_children_iff := mem_adjFromPairs_childPairsOf_iff T hroot
  upBack_nodup u := (nodup_backEdgesOf T).filter _
  mem_upBack_iff u e := by
    rw [List.mem_filter, mem_backEdgesOf_iff, T.mem_upBackSet]; simp
  inBack_nodup u := (nodup_backEdgesOf T).filter _
  mem_inBack_iff u e := by
    rw [List.mem_filter, mem_backEdgesOf_iff, T.mem_inBackSet]; simp

theorem upBackPairsOf_length {U : MultiGraph} (T : DFSTree U) :
    (upBackPairsOf T).length = (backEdgesOf T).length := List.length_map _

theorem inBackPairsOf_length {U : MultiGraph} (T : DFSTree U) :
    (inBackPairsOf T).length = (backEdgesOf T).length := List.length_map _

theorem tsinListsOfTree_order {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (order : List (Fin U.n)) (hlen : order.length = U.n)
    (htin : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t) :
    (tsinListsOfTree T hroot order hlen htin).order = order := rfl

theorem tsinListsOfTree_children {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (order : List (Fin U.n)) (hlen : order.length = U.n)
    (htin : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t) :
    (tsinListsOfTree T hroot order hlen htin).children = adjFromPairs U.n (childPairsOf T) := rfl

theorem map_hiEp_upBack_eq {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (order : List (Fin U.n)) (hlen : order.length = U.n)
    (htin : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t) (u : Fin U.n) :
    ((tsinListsOfTree T hroot order hlen htin).upBack u).map T.hiEp =
      adjFromPairs U.n (upBackPairsOf T) u := by
  simp only [tsinListsOfTree, adjFromPairs_eq, upBackPairsOf]
  rw [List.filter_map, List.map_map]; rfl

theorem map_loEp_inBack_eq {U : MultiGraph} {hn : 0 < U.n} (T : DFSTree U)
    (hroot : T.root = ⟨0, hn⟩) (order : List (Fin U.n)) (hlen : order.length = U.n)
    (htin : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t) (u : Fin U.n) :
    ((tsinListsOfTree T hroot order hlen htin).inBack u).map T.loEp =
      adjFromPairs U.n (inBackPairsOf T) u := by
  simp only [tsinListsOfTree, adjFromPairs_eq, inBackPairsOf]
  rw [List.filter_map, List.map_map]; rfl

/-! ### Linked-list chain representation (`ListAt`) and amortized absorption accounting -/

/-- Singly-linked list in `nextB` with sentinel `n` representing `P : List (Fin n)`. -/
@[expose] def ListAt (mem : ℕ → ℕ) (nextB n : ℕ) : ℕ → List (Fin n) → Prop
  | head, [] => head = n
  | head, v :: rest => head = v.val ∧ ListAt mem nextB n (mem (nextB + v.val)) rest

theorem listAt_congr {mem₁ mem₂ : ℕ → ℕ} {nextB n head : ℕ} {P : List (Fin n)}
    (h : ∀ v ∈ P, mem₁ (nextB + v.val) = mem₂ (nextB + v.val)) :
    ListAt mem₁ nextB n head P ↔ ListAt mem₂ nextB n head P := by
  induction P generalizing head with
  | nil => rfl
  | cons v rest ih =>
    dsimp only [ListAt]
    rw [h v List.mem_cons_self]
    exact and_congr_right fun _ => ih fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem listAt_of_chainOK {U : MultiGraph} {T : DFSTree U} {st : TsinState U} {k : ℕ}
    {mem : ℕ → ℕ} {nextB : ℕ}
    (hnext : ∀ u : Fin U.n, k ≤ T.tin u →
      mem (nextB + u.val) = match st.tail u with | [] => U.n | v :: _ => v.val)
    {top : Fin U.n} (htop : k ≤ T.tin top) {P : List (Fin U.n)}
    (htail : st.tail top = P) (hch : ChainOK T st top P) :
    ListAt mem nextB U.n (mem (nextB + top.val)) P := by
  induction P generalizing top with
  | nil =>
    dsimp only [ListAt]; rw [hnext top htop, htail]
  | cons v rest ih =>
    obtain ⟨hv_sub, _, _, _, hv_tail, hch_v⟩ := hch
    have hv_tin : k ≤ T.tin v := le_trans htop ((T.mem_subtree_iff top v).mp hv_sub).1
    exact ⟨by rw [hnext top htop, htail], ih hv_tin hv_tail hch_v⟩

theorem listAt_of_active {U : MultiGraph} {T : DFSTree U} {st : TsinState U} {k : ℕ}
    {mem : ℕ → ℕ} {nextB : ℕ}
    (hnext : ∀ u : Fin U.n, k ≤ T.tin u →
      mem (nextB + u.val) = match st.tail u with | [] => U.n | v :: _ => v.val)
    {c : Fin U.n} (hc : k ≤ T.tin c) (hch : ChainOK T st c (st.tail c)) :
    ListAt mem nextB U.n (if st.curDeg c = 2 then mem (nextB + c.val) else c.val)
      (tsinActive st c) := by
  rw [tsinActive_eq]
  by_cases h2 : st.curDeg c = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    exact listAt_of_chainOK hnext hc rfl hch
  · rw [ite_eq_right h2, ite_eq_right h2]
    exact ⟨rfl, listAt_of_chainOK hnext hc rfl hch⟩

/-- Number of absorbed vertices (`par v ≠ v`). -/
@[expose] def absorbedCard {n : ℕ} (par : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun v : Fin n => par v ≠ v).card

theorem absorbedCard_le {n : ℕ} (par : Fin n → Fin n) : absorbedCard par ≤ n := by
  calc absorbedCard par ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

theorem absorbedCard_id (n : ℕ) : absorbedCard (id : Fin n → Fin n) = 0 := by
  simp [absorbedCard]

theorem absorbedCard_update {n : ℕ} {par : Fin n → Fin n} {v w : Fin n}
    (hpv : par v = v) (hne : w ≠ v) :
    absorbedCard (Function.update par v w) = absorbedCard par + 1 := by
  unfold absorbedCard
  have hset : (Finset.univ.filter fun x : Fin n => Function.update par v w x ≠ x) =
      insert v (Finset.univ.filter fun x : Fin n => par x ≠ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hxv : x = v
    · subst hxv; simp [Function.update_self, hne]
    · simp [hxv]
  rw [hset, Finset.card_insert_of_notMem (by simp [hpv])]

theorem absorbedCard_tsinAbsorbList {U : MultiGraph} {w : Fin U.n} {curDeg : Fin U.n → ℕ}
    {deg : ℕ} {par : Fin U.n → Fin U.n} {Q : List (Fin U.n)}
    (hnd : Q.Nodup) (hself : ∀ v ∈ Q, par v = v) (hne : ∀ v ∈ Q, v ≠ w) :
    absorbedCard (tsinAbsorbList w curDeg (deg, par) Q).2 = absorbedCard par + Q.length := by
  induction Q generalizing deg par with
  | nil => simp [tsinAbsorbList_eq]
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    have hv_self : par v = v := hself v List.mem_cons_self
    have hv_ne : w ≠ v := (hne v List.mem_cons_self).symm
    have hrest_self : ∀ u ∈ rest, Function.update par v w u = u := fun u hu => by
      have huv : u ≠ v := fun h => hnd.1 (h ▸ hu)
      rw [Function.update_of_ne huv]; exact hself u (List.mem_cons_of_mem _ hu)
    simp only [tsinAbsorbList_eq, List.foldl_cons]
    have h1 := ih hnd.2 hrest_self (fun u hu => hne u (List.mem_cons_of_mem _ hu))
      (deg := deg + curDeg v - 2)
    change absorbedCard (tsinAbsorbList w curDeg (deg + curDeg v - 2, Function.update par v w)
      rest).2 = absorbedCard par + (v :: rest).length
    rw [h1, absorbedCard_update hv_self hv_ne, List.length_cons]; omega

theorem chainOK_nodup {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {top : Fin U.n} {P : List (Fin U.n)} (h : ChainOK T st top P) : P.Nodup := by
  induction P generalizing top with
  | nil => exact List.nodup_nil
  | cons v rest ih =>
    obtain ⟨_, _, _, _, _, hch⟩ := h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih hch⟩
    obtain ⟨hv_sub, hv_ne, _, _⟩ := chainOK_mem_props hch v hm
    exact hv_ne rfl

theorem subChainOK_nodup {U : MultiGraph} {T : DFSTree U} {st : TsinState U}
    {c : Fin U.n} {P : List (Fin U.n)} (h : SubChainOK T st c P) : P.Nodup := by
  cases P with
  | nil => exact List.nodup_nil
  | cons v rest =>
    obtain ⟨_, _, _, _, hch⟩ := h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, chainOK_nodup hch⟩
    exact (chainOK_mem_props hch v hm).2.1 rfl

/-- Every vertex in the active chain of a top processed root remains self-parented. -/
@[expose] def UnabsorbedActive {U : MultiGraph} (T : DFSTree U) (st : TsinState U)
    (k : ℕ) : Prop :=
  ∀ u : Fin U.n, k ≤ T.tin u → (u = T.root ∨ T.tin (T.parent u) < k) →
    ∀ v ∈ tsinActive st u, st.dsuParent v = v

theorem unabsorbedActive_init {U : MultiGraph} (T : DFSTree U) :
    UnabsorbedActive T (tsinInit U) U.n :=
  fun u hu => absurd (T.tin_lt u) (Nat.not_lt.mpr hu)

theorem step3_unabsorbed_and_card {U : MultiGraph} {T : DFSTree U} {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) (hua : UnabsorbedActive T st (k + 1))
    {w : Fin U.n} (hw : T.tin w = k)
    {cs : List (Fin U.n)} (hcs_sub : ∀ c ∈ cs, c ∈ T.childrenSet w) (hcs_nd : cs.Nodup)
    (low0 deg0 : ℕ) :
    let res := cs.foldl (tsinChildStep st w) (deg0, low0, [], st.dsuParent)
    (∀ v ∈ res.2.2.1, res.2.2.2 v = v) ∧
    (∀ c ∈ T.childrenSet w, c ∉ cs → ∀ v ∈ tsinActive st c, res.2.2.2 v = v) ∧
    (res.2.2.1 = [] ∨ ∃ c ∈ cs, SubChainOK T st c res.2.2.1 ∧
      ∀ v ∈ res.2.2.1, v ∈ tsinActive st c) := by
  have hchild_ua : ∀ c ∈ T.childrenSet w, ∀ v ∈ tsinActive st c, st.dsuParent v = v := by
    intro c hc v hv
    have hcp := (T.mem_childrenSet w c).mp hc
    have htc : k + 1 ≤ T.tin c := by
      have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
    exact hua c htc (Or.inr (by rw [hcp.2, hw]; omega)) v hv
  have hdisj_act : ∀ c₁ ∈ T.childrenSet w, ∀ c₂ ∈ T.childrenSet w, c₁ ≠ c₂ →
      ∀ v ∈ tsinActive st c₁, v ∉ tsinActive st c₂ := by
    intro c₁ hc₁ c₂ hc₂ hne v hv₁ hv₂
    have hc1p := (T.mem_childrenSet w c₁).mp hc₁
    have hc2p := (T.mem_childrenSet w c₂).mp hc₂
    have ht1 : k + 1 ≤ T.tin c₁ := by
      have := (T.parent_props c₁ hc1p.1).1; rw [hc1p.2] at this; omega
    have ht2 : k + 1 ≤ T.tin c₂ := by
      have := (T.parent_props c₂ hc2p.1).1; rw [hc2p.2] at this; omega
    have hsub1 := subChainOK_of_active (hinv.curDeg_ge_two c₁ ht1 hc1p.1) (hinv.tail_ok c₁ ht1)
    have hsub2 := subChainOK_of_active (hinv.curDeg_ge_two c₂ ht2 hc2p.1) (hinv.tail_ok c₂ ht2)
    exact Finset.disjoint_left.mp (T.disjoint_subtree_children hc₁ hc₂ hne)
      (subChainOK_mem hsub1 v hv₁).1 (subChainOK_mem hsub2 v hv₂).1
  induction cs using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ h => by simp at h, fun c hc _ v hv => hchild_ua c hc v hv, Or.inl rfl⟩
  | append_singleton cs c ih =>
    rw [List.nodup_append] at hcs_nd
    have hcs_sub' : ∀ c' ∈ cs, c' ∈ T.childrenSet w := fun c' hc' =>
      hcs_sub c' (List.mem_append_left _ hc')
    have hc_mem : c ∈ T.childrenSet w := hcs_sub c (by simp)
    have hc_not_cs : c ∉ cs := fun hm => hcs_nd.2.2 c hm c (by simp) rfl
    obtain ⟨hP_ua, hrem_ua, hP_sub⟩ := ih hcs_sub' hcs_nd.1
    rcases hacc : cs.foldl (tsinChildStep st w) (deg0, low0, [], st.dsuParent) with
      ⟨deg, low, P, par⟩
    rw [hacc] at hP_ua hrem_ua hP_sub
    dsimp only at hP_ua hrem_ua hP_sub
    have hcp := (T.mem_childrenSet w c).mp hc_mem
    have htc : k + 1 ≤ T.tin c := by
      have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
    have hsub_c := subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
    have hPc_ge : ∀ v ∈ tsinActive st c, 2 ≤ st.curDeg v := fun v hv => by
      have := (subChainOK_mem hsub_c v hv).2.1; omega
    have hP_ge : ∀ v ∈ P, 2 ≤ st.curDeg v := fun v hv => by
      rcases hP_sub with hnil | ⟨c', _, hsub', _⟩
      · rw [hnil] at hv; simp at hv
      · have := (subChainOK_mem hsub' v hv).2.1; omega
    have hP_not_c : ∀ v ∈ tsinActive st c, v ∉ P := fun v hv hvP => by
      rcases hP_sub with hnil | ⟨c', hc', _, hmem'⟩
      · rw [hnil] at hvP; simp at hvP
      · exact hdisj_act c' (hcs_sub' c' hc') c hc_mem (fun h => hc_not_cs (h ▸ hc')) v
          (hmem' v hvP) hv
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hacc]
    simp only [tsinChildStep_eq]
    by_cases hlt : st.lowpt c < low
    · rw [ite_eq_left hlt]
      have habs := tsinAbsorbList_props w st.curDeg deg par P hP_ge
      refine ⟨fun v hv => by rw [habs.2.2 v (hP_not_c v hv)]; exact hrem_ua c hc_mem hc_not_cs v hv,
        fun c' hc' hnc' v hv => ?_, Or.inr ⟨c, by simp, hsub_c, fun _ hv => hv⟩⟩
      have hnc'_cs : c' ∉ cs := fun hm => hnc' (List.mem_append_left _ hm)
      have hv_not_P : v ∉ P := fun hvP => by
        rcases hP_sub with hnil | ⟨c0, hc0, _, hmem0⟩
        · rw [hnil] at hvP; simp at hvP
        · exact hdisj_act c0 (hcs_sub' c0 hc0) c' hc' (fun h => hnc'_cs (h ▸ hc0)) v
            (hmem0 v hvP) hv
      rw [habs.2.2 v hv_not_P]; exact hrem_ua c' hc' hnc'_cs v hv
    · rw [ite_eq_right hlt]
      have habs := tsinAbsorbList_props w st.curDeg deg par (tsinActive st c) hPc_ge
      refine ⟨fun v hv => by
        rw [habs.2.2 v (fun hvc => hP_not_c v hvc hv)]; exact hP_ua v hv,
        fun c' hc' hnc' v hv => ?_, ?_⟩
      · have hne' : c' ≠ c := fun h => hnc' (by simp [h])
        have hnc'_cs : c' ∉ cs := fun hm => hnc' (List.mem_append_left _ hm)
        rw [habs.2.2 v (hdisj_act c' hc' c hc_mem hne' v hv)]
        exact hrem_ua c' hc' hnc'_cs v hv
      · rcases hP_sub with hnil | ⟨c0, hc0, hsub0, hmem0⟩
        · exact Or.inl hnil
        · exact Or.inr ⟨c0, List.mem_append_left _ hc0, hsub0, hmem0⟩

theorem step4_unabsorbed {U : MultiGraph} {T : DFSTree U} {st : TsinState U} {w : Fin U.n}
    {ins : List (Fin U.m)} {deg : ℕ} {P : List (Fin U.n)} {par : Fin U.n → Fin U.n}
    (hP_nd : P.Nodup) (hP_ge : ∀ v ∈ P, 2 ≤ st.curDeg v) (hP_ua : ∀ v ∈ P, par v = v) :
    let res := ins.foldl (tsinInBackStep T st w) (deg, P, par)
    (∀ v ∈ res.2.1, v ∈ P) ∧ (∀ v ∈ res.2.1, res.2.2 v = v) := by
  induction ins generalizing deg P par with
  | nil => exact ⟨fun _ hv => hv, hP_ua⟩
  | cons e rest ih =>
    simp only [List.foldl_cons, tsinInBackStep_eq]
    obtain ⟨pref, rem, heq, _, _, hres⟩ :=
      tsinAbsorbPrefix_props T w (T.loEp e) st.curDeg deg P par hP_ge
    rw [hres]
    have hnd_app := List.nodup_append.mp (heq ▸ hP_nd)
    have hrem_sub : ∀ v ∈ rem, v ∈ P := fun v hv => heq ▸ List.mem_append_right _ hv
    have hpref_ge : ∀ v ∈ pref, 2 ≤ st.curDeg v := fun v hv =>
      hP_ge v (heq ▸ List.mem_append_left _ hv)
    have hrem_ge : ∀ v ∈ rem, 2 ≤ st.curDeg v := fun v hv => hP_ge v (hrem_sub v hv)
    have habs := tsinAbsorbList_props w st.curDeg deg par pref hpref_ge
    have hrem_ua : ∀ v ∈ rem, (tsinAbsorbList w st.curDeg (deg, par) pref).2 v = v := by
      intro v hv
      have hnp : v ∉ pref := fun hp => hnd_app.2.2 v hp v hv rfl
      rw [habs.2.2 v hnp]; exact hP_ua v (hrem_sub v hv)
    have hih := ih hnd_app.2.1 hrem_ge hrem_ua
      (deg := (tsinAbsorbList w st.curDeg (deg, par) pref).1 - 2)
    exact ⟨fun v hv => hrem_sub v (hih.1 v hv), hih.2⟩

theorem unabsorbedActive_step {U : MultiGraph} {T : DFSTree U} (L : TsinLists U T)
    {st : TsinState U} {k : ℕ}
    (hinv : TsinInv T st (k + 1)) (hua : UnabsorbedActive T st (k + 1))
    {w : Fin U.n} (hw : T.tin w = k) :
    UnabsorbedActive T (tsinProcessVertex L st w) k := by
  have hcs_sub : ∀ c ∈ L.children w, c ∈ T.childrenSet w := fun c hc =>
    (L.mem_children_iff w c).mp hc
  set low1 := (L.upBack w).foldl (tsinUpBackStep T) (T.tin w)
  set res3 := (L.children w).foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)
  obtain ⟨hP2_ua, _, hP2_sub⟩ :=
    step3_unabsorbed_and_card hinv hua hw hcs_sub (L.children_nodup w) low1 (U.cutDeg {w})
  have hP2_nd : res3.2.2.1.Nodup := by
    rcases hP2_sub with hnil | ⟨_, _, hsub, _⟩
    · rw [hnil]; exact List.nodup_nil
    · exact subChainOK_nodup hsub
  have hP2_ge : ∀ v ∈ res3.2.2.1, 2 ≤ st.curDeg v := fun v hv => by
    rcases hP2_sub with hnil | ⟨_, _, hsub, _⟩
    · rw [hnil] at hv; simp at hv
    · have := (subChainOK_mem hsub v hv).2.1; omega
  set res4 := (L.inBack w).foldl (tsinInBackStep T st w) (res3.1, res3.2.2.1, res3.2.2.2)
  have h4 := step4_unabsorbed (T := T) (st := st) (w := w) (ins := L.inBack w) (deg := res3.1)
    hP2_nd hP2_ge hP2_ua
  have hpar_outside : ∀ x, (∀ c ∈ T.childrenSet w, x ∉ tsinActive st c) →
      res4.2.2 x = st.dsuParent x := by
    intro x hx
    have hstep3_out : res3.2.2.2 x = st.dsuParent x := by
      have hgo : ∀ (cs : List (Fin U.n)), (∀ c ∈ cs, c ∈ T.childrenSet w) → cs.Nodup →
          (cs.foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)).2.2.2 x =
            st.dsuParent x := by
        intro cs; induction cs using List.reverseRecOn with
        | nil => intro _ _; rfl
        | append_singleton cs c ih =>
          intro hsub hnd
          rw [List.nodup_append] at hnd
          have hsub' : ∀ c' ∈ cs, c' ∈ T.childrenSet w := fun c' hc' =>
            hsub c' (List.mem_append_left _ hc')
          have hc_mem := hsub c (by simp)
          have hcp := (T.mem_childrenSet w c).mp hc_mem
          have htc : k + 1 ≤ T.tin c := by
            have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
          have hsub_c := subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
          have hPc_ge : ∀ v ∈ tsinActive st c, 2 ≤ st.curDeg v := fun v hv => by
            have := (subChainOK_mem hsub_c v hv).2.1; omega
          obtain ⟨_, _, hP_sub⟩ :=
            step3_unabsorbed_and_card hinv hua hw hsub' hnd.1 low1 (U.cutDeg {w})
          set acc := cs.foldl (tsinChildStep st w) (U.cutDeg {w}, low1, [], st.dsuParent)
          have hP_ge : ∀ v ∈ acc.2.2.1, 2 ≤ st.curDeg v := fun v hv => by
            rcases hP_sub with hnil | ⟨_, _, hs, _⟩
            · rw [hnil] at hv; simp at hv
            · have := (subChainOK_mem hs v hv).2.1; omega
          have hx_not_P : x ∉ acc.2.2.1 := fun hxm => by
            rcases hP_sub with hnil | ⟨c', hc', _, hm'⟩
            · rw [hnil] at hxm; simp at hxm
            · exact hx c' (hsub' c' hc') (hm' x hxm)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [tsinChildStep_eq]
          split_ifs
          · rw [(tsinAbsorbList_props w st.curDeg _ _ _ hP_ge).2.2 x hx_not_P]
            exact ih hsub' hnd.1
          · rw [(tsinAbsorbList_props w st.curDeg _ _ _ hPc_ge).2.2 x (hx c hc_mem)]
            exact ih hsub' hnd.1
      exact hgo (L.children w) hcs_sub (L.children_nodup w)
    have hstep4_out : ∀ (ins : List (Fin U.m)) (deg : ℕ) (P : List (Fin U.n))
        (par : Fin U.n → Fin U.n), (∀ v ∈ P, 2 ≤ st.curDeg v) → x ∉ P →
        (ins.foldl (tsinInBackStep T st w) (deg, P, par)).2.2 x = par x := by
      intro ins; induction ins with
      | nil => intro _ _ _ _ _; rfl
      | cons e rest ih =>
        intro deg P par hge hnx
        simp only [List.foldl_cons, tsinInBackStep_eq]
        obtain ⟨pref, rem, heq, _, _, hres⟩ :=
          tsinAbsorbPrefix_props T w (T.loEp e) st.curDeg deg P par hge
        rw [hres]
        have hx_np : x ∉ pref := fun h => hnx (heq ▸ List.mem_append_left _ h)
        have hx_nr : x ∉ rem := fun h => hnx (heq ▸ List.mem_append_right _ h)
        have hpref_ge : ∀ v ∈ pref, 2 ≤ st.curDeg v := fun v hv =>
          hge v (heq ▸ List.mem_append_left _ hv)
        have hrem_ge : ∀ v ∈ rem, 2 ≤ st.curDeg v := fun v hv =>
          hge v (heq ▸ List.mem_append_right _ hv)
        rw [ih _ _ _ hrem_ge hx_nr,
          (tsinAbsorbList_props w st.curDeg deg par pref hpref_ge).2.2 x hx_np]
    have hx_not_P2 : x ∉ res3.2.2.1 := fun hxm => by
      rcases hP2_sub with hnil | ⟨c', hc', _, hm'⟩
      · rw [hnil] at hxm; simp at hxm
      · exact hx c' (hcs_sub c' hc') (hm' x hxm)
    exact (hstep4_out (L.inBack w) res3.1 res3.2.2.1 res3.2.2.2 hP2_ge hx_not_P2).trans hstep3_out
  intro u hu htop v hv
  simp only [tsinProcessVertex_eq, tsinActive_eq] at hv ⊢
  by_cases huw : u = w
  · subst huw
    simp only [Function.update_self] at hv
    split_ifs at hv
    · exact h4.2 v hv
    · rcases List.mem_cons.mp hv with rfl | hvr
      · have hw_out : ∀ c ∈ T.childrenSet v, v ∉ tsinActive st c := fun c hc hm => by
          have hcp := (T.mem_childrenSet v c).mp hc
          have htc : k + 1 ≤ T.tin c := by
            have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
          have hsub_c := subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
          have hvc := (T.mem_subtree_iff c v).mp (subChainOK_mem hsub_c v hm).1
          rw [DFSTree.inSubtree_iff] at hvc; omega
        exact (hpar_outside v hw_out).trans (hinv.dsuParent_unprocessed v (by omega))
      · exact h4.2 v hvr
  · simp only [Function.update_of_ne huw] at hv
    have hu_ge : k + 1 ≤ T.tin u := by
      have : T.tin u ≠ k := fun h => huw (T.tin_inj (h.trans hw.symm)); omega
    have hu_top' : u = T.root ∨ T.tin (T.parent u) < k + 1 := by
      rcases htop with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hv_out : ∀ c ∈ T.childrenSet w, v ∉ tsinActive st c := fun c hc hvc => by
      have hcp := (T.mem_childrenSet w c).mp hc
      have htc : k + 1 ≤ T.tin c := by
        have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
      have hsub_c := subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
      have hv_c := (subChainOK_mem hsub_c v hvc).1
      have hur : u ≠ T.root := fun hr => by rw [hr, T.tin_root] at hu_ge; omega
      have hsub_u := subChainOK_of_active (hinv.curDeg_ge_two u hu_ge hur) (hinv.tail_ok u hu_ge)
      have hv_u := (subChainOK_mem hsub_u v hv).1
      rcases T.subtree_disjoint_or_nested u c with hd | hsub | hsub
      · exact Finset.disjoint_left.mp hd hv_u hv_c
      · have hu_in_c := (T.mem_subtree_iff c u).mp (hsub (T.self_mem_subtree u))
        have hcw := (T.mem_subtree_iff w c).mp (T.subtree_subset_of_mem
          ((T.mem_subtree_iff w c).mpr (by
            have hpp := T.parent_props c hcp.1; rw [hcp.2] at hpp
            exact ⟨Nat.le_of_lt hpp.1, lt_of_lt_of_le (T.tin_lt_tout c).1 hpp.2.1⟩))
          (T.self_mem_subtree c))
        have hne_uw : u ≠ w := huw
        have hpar_u := T.parent_step_in w u hur
          (le_trans hcw.1 hu_in_c.1) (lt_of_lt_of_le hu_in_c.2 (T.laminar w c hcw)) hne_uw.symm
        rcases htop with hr | hlt_p
        · exact hur hr
        · omega
      · have hc_in_u := (T.mem_subtree_iff u c).mp (hsub (T.self_mem_subtree c))
        have hne_cu : c ≠ u := fun hcu => by
          subst hcu; rcases htop with hr | hlt_p
          · exact hcp.1 hr
          · rw [hcp.2] at hlt_p; omega
        have hpar_c := T.parent_step_in u c hcp.1 hc_in_u.1 hc_in_u.2 hne_cu.symm
        rw [hcp.2] at hpar_c; omega
    exact (hpar_outside v hv_out).trans (hua u hu_ge hu_top' v hv)

/-! ### Helper pass 1: `initIdProg` (`arrB[v] := v`) -/

/-- Single step initializing an array with the identity map `a[i] = i`. -/
def initIdStep : ℕ × ℕ → Memory.Prog ℕ
  | (arrB, i) => do
    Memory.write (arrB + i) i
    pure (i + 1)

/-- Realization precondition for `initIdStep`. -/
@[expose] def initIdSafe (w : ℕ) (d : ℕ × ℕ) (_s : Memory.State) : Prop :=
  let (arrB, i) := d
  Fits w (arrB + i) ∧ Fits w (i + 1)

theorem initIdStep_realizes :
    Realizes .exact initIdStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) initIdSafe (fun _ _ => 0) := by
  unfold initIdStep
  realize
  all_goals (
    rcases d with ⟨arrB, i⟩
    dsimp only [initIdSafe] at h ⊢
    first | exact h.1 | exact h.2)

/-- Iterated Word-RAM pass initializing an identity array `0 .. n - 1`. -/
@[expose] def initIdProg : ℕ × ℕ → Memory.Prog ℕ
  | (arrB, n) => iterate initIdStep arrB n 0

theorem initIdProg_realizes :
    Realizes .exact initIdProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe initIdStep initIdSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold initIdProg
  realize [initIdStep_realizes]
  rcases d with ⟨arrB, n⟩
  refine iterationSafe_map (step := initIdStep) (safe := initIdSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem initId_spec {n w arrB : ℕ} (hfit : Fits w (arrB + n + 1))
    {s : Memory.State} (hfr : arrB + n ≤ s.frontier) :
    let prog := initIdProg (arrB, n)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe initIdStep initIdSafe w arrB n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ n ∧
    t.frontier = s.frontier ∧
    (∀ v < n, t.mem (arrB + v) = v) ∧
    (∀ a, a < arrB ∨ arrB + n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem i : ℕ) (t : Memory.State),
      i + rem = n → t.frontier = s.frontier →
      (∀ v < i, t.mem (arrB + v) = v) →
      (∀ a, a < arrB ∨ arrB + n ≤ a → t.mem a = s.mem a) →
      let prog := iterate initIdStep arrB rem i
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe initIdStep initIdSafe w arrB rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ v < n, tEnd.mem (arrB + v) = v) ∧
      (∀ a, a < arrB ∨ arrB + n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hsum hfr_t hpre hout
      have hi : i = n := by omega
      subst hi
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        fun v hv => by unfold iterate; rw [clientState_pure]; exact hpre v hv,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro i t hsum hfr_t hpre hout
      set t1 : Memory.State := ⟨Function.update t.mem (arrB + i) i, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (initIdStep (arrB, i)) = i + 1 := by
        unfold initIdStep; rw [clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (initIdStep (arrB, i)) = t1 := by
        unfold initIdStep; rw [clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (initIdStep (arrB, i))) := by
        unfold initIdStep
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega)) (validHistory_pure _ _ _)
      have hmc1 : memoryCost (initIdStep (arrB, i)) t ≤ 1 := by
        unfold initIdStep; rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : initIdSafe w (arrB, i) t := ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hpre1 : ∀ v < i + 1, t1.mem (arrB + v) = v := fun v hv => by
        dsimp only [t1]
        by_cases hvi : v = i
        · subst hvi; exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by omega)]; exact hpre v (by omega)
      have hout1 : ∀ a, a < arrB ∨ arrB + n ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1]
        rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]; exact hout a ha
      have hih := ih (i + 1) t1 (by omega) hfr_t hpre1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  exact hgo n 0 s (Nat.zero_add _) rfl (fun _ h => by omega) (fun _ _ => rfl)

/-! ### Helper pass 2: `emitChildPairsProg` (`O(n)`) -/

/-- Single vertex step emitting `(parent[v], v)` DFS tree-child pairs. -/
def emitChildPairsStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((parB, chPairB), i) => do
    let v := i + 1
    let p ← Memory.read (parB + v)
    Memory.write (chPairB + i + i) p
    Memory.write (chPairB + i + i + 1) v
    pure v

/-- Realization precondition for `emitChildPairsStep`. -/
@[expose] def emitChildPairsSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  let ((parB, chPairB), i) := d
  Fits w (parB + i + 1) ∧ Fits w (chPairB + i + i + 1)

theorem emitChildPairsStep_realizes :
    Realizes .exact emitChildPairsStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) emitChildPairsSafe (fun _ _ => 0) := by
  unfold emitChildPairsStep
  realize
  all_goals (
    rcases d with ⟨⟨parB, chPairB⟩, i⟩
    dsimp only [emitChildPairsSafe] at h ⊢
    first | exact h.1.of_le (by omega) | exact h.2.of_le (by omega))

/-- Iterated pass emitting all DFS tree-child pairs for CSR bucketing. -/
@[expose] def emitChildPairsProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | (env, n) => iterate emitChildPairsStep env (n - 1) 0

theorem emitChildPairsProg_realizes :
    Realizes .exact emitChildPairsProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => 1 ≤ d.2 ∧
        iterationSafe emitChildPairsStep emitChildPairsSafe w d.1 (d.2 - 1) 0 s)
      (fun _ _ => 0) := by
  unfold emitChildPairsProg
  realize [emitChildPairsStep_realizes]
  all_goals (
    rcases d with ⟨env, n⟩
    dsimp only at h ⊢
    first
    | exact h.1
    | ( refine iterationSafe_map (step := emitChildPairsStep) (safe := emitChildPairsSafe)
          ?_ ?_ _ _ _ h.2
        · intro _; rfl
        · intro _ _ hx; exact hx ))

theorem emitChildPairs_spec {U : MultiGraph} (hn : 0 < U.n) (T : DFSTree U)
    {w parB chPairB : ℕ} (hdp : parB + U.n ≤ chPairB)
    (hfit : Fits w (chPairB + 2 * U.n + 1))
    {s : Memory.State} (hfr : chPairB + 2 * U.n ≤ s.frontier)
    (hpar : ∀ v : Fin U.n, s.mem (parB + v.val) = (T.parent v).val) :
    let prog := emitChildPairsProg ((parB, chPairB), U.n)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitChildPairsStep emitChildPairsSafe w (parB, chPairB) (U.n - 1) 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * U.n ∧
    t.frontier = s.frontier ∧
    PairsAt (childPairsOf T) chPairB t.mem ∧
    (∀ a, a < chPairB ∨ chPairB + 2 * (U.n - 1) ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem i : ℕ) (t : Memory.State),
      i + rem = U.n - 1 → t.frontier = s.frontier →
      PairsAt ((childPairsOf T).take i) chPairB t.mem →
      (∀ a, a < chPairB ∨ chPairB + 2 * (U.n - 1) ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitChildPairsStep (parB, chPairB) rem i
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitChildPairsStep emitChildPairsSafe w (parB, chPairB) rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (childPairsOf T) chPairB tEnd.mem ∧
      (∀ a, a < chPairB ∨ chPairB + 2 * (U.n - 1) ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hsum hfr_t hp hout
      have hi : i = U.n - 1 := by omega
      subst hi
      have htk : (childPairsOf T).take (U.n - 1) = childPairsOf T :=
        List.take_of_length_le (by rw [length_childPairsOf])
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        by unfold iterate; rw [clientState_pure]; rwa [htk] at hp,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro i t hsum hfr_t hp hout
      have hi_lt : i < U.n - 1 := by omega
      let vF : Fin U.n := ⟨i + 1, by omega⟩
      have hp_mem : t.mem (parB + (i + 1)) = (T.parent vF).val :=
        (hout _ (Or.inl (by omega))).trans (hpar vF)
      set m1 := Function.update t.mem (chPairB + i + i) (T.parent vF).val
      set t1 : Memory.State := ⟨Function.update m1 (chPairB + i + i + 1) (i + 1), t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (emitChildPairsStep ((parB, chPairB), i)) =
          i + 1 := by
        unfold emitChildPairsStep
        rw [clientResult_bind_read, hp_mem, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (emitChildPairsStep ((parB, chPairB), i)) = t1 := by
        unfold emitChildPairsStep
        rw [clientState_bind_read, hp_mem, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitChildPairsStep ((parB, chPairB), i))) := by
        unfold emitChildPairsStep
        refine validHistory_read_bind (by omega) ?_
        rw [hp_mem]
        exact validHistory_write_bind (by omega)
          (hfit.of_le (by have := (T.parent vF).isLt; omega))
          (validHistory_write_bind (by dsimp only; omega)
            (hfit.of_le (by omega)) (validHistory_pure _ _ _))
      have hmc1 : memoryCost (emitChildPairsStep ((parB, chPairB), i)) t ≤ 3 := by
        unfold emitChildPairsStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp_mem,
          memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : emitChildPairsSafe w ((parB, chPairB), i) t :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hcp_i : (childPairsOf T)[i]'(by rw [length_childPairsOf]; exact hi_lt) =
          (T.parent vF, vF) := by
        simp [childPairsOf, vF]
      have hp1 : PairsAt ((childPairsOf T).take (i + 1)) chPairB t1.mem := by
        intro q hq
        rw [List.length_take, length_childPairsOf] at hq
        by_cases hqi : q < i
        · have hq1 : q < ((childPairsOf T).take i).length := by
            rw [List.length_take, length_childPairsOf]; omega
          have h1 := hp q hq1
          simp only [List.getElem_take] at h1 ⊢
          dsimp only [t1, m1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h1
        · have hqe : q = i := by omega
          subst hqe
          simp only [List.getElem_take, hcp_i]
          dsimp only [t1, m1, vF]
          rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
      have hout1 : ∀ a, a < chPairB ∨ chPairB + 2 * (U.n - 1) ≤ a → t1.mem a = s.mem a :=
        fun a ha => by
          dsimp only [t1, m1]
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
            Function.update_of_ne (by rcases ha with h | h <;> omega)]
          exact hout a ha
      have hih := ih (i + 1) t1 (by omega) hfr_t hp1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  have h0 := hgo (U.n - 1) 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h) (fun _ _ => rfl)
  refine ⟨h0.1, h0.2.1, le_trans h0.2.2.1 (by omega), h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2⟩

/-! ### Helper pass 3: `emitBackPairsProg` (`O(m)`) -/

/-- Single edge step emitting outgoing and incoming DFS back-edge pairs. -/
def emitBackPairsStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((pairB, tinB), (isTreeB, upPairB)), inPairB), (e, bCnt)) => do
    let isT ← Memory.read (isTreeB + e)
    if isT = 0 then
      let u ← Memory.read (pairB + e + e)
      let v ← Memory.read (pairB + e + e + 1)
      let tu ← Memory.read (tinB + u)
      let tv ← Memory.read (tinB + v)
      let hi := if tu < tv then u else v
      let lo := if tu < tv then v else u
      Memory.write (upPairB + bCnt + bCnt) lo
      Memory.write (upPairB + bCnt + bCnt + 1) hi
      Memory.write (inPairB + bCnt + bCnt) hi
      Memory.write (inPairB + bCnt + bCnt + 1) lo
      pure (e + 1, bCnt + 1)
    else
      pure (e + 1, bCnt)

/-- Realization precondition for `emitBackPairsStep`. -/
@[expose] def emitBackPairsSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((pairB, tinB), (isTreeB, upPairB)), inPairB), (e, bCnt)) := d
  let u := s.mem (pairB + e + e)
  let v := s.mem (pairB + e + e + 1)
  Fits w (isTreeB + e) ∧ Fits w (pairB + e + e + 1) ∧ Fits w (tinB + u) ∧ Fits w (tinB + v) ∧
  Fits w (upPairB + bCnt + bCnt + 1) ∧ Fits w (inPairB + bCnt + bCnt + 1) ∧
  Fits w (e + 1) ∧ Fits w (bCnt + 1)

theorem emitBackPairsStep_realizes :
    Realizes .exact emitBackPairsStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitBackPairsSafe (fun _ _ => 0) := by
  unfold emitBackPairsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨pairB, tinB⟩, ⟨isTreeB, upPairB⟩⟩, inPairB⟩, ⟨e, bCnt⟩⟩
    dsimp only [emitBackPairsSafe] at h ⊢
    first
    | exact h.1 | exact h.2.1.of_le (by omega) | exact h.2.2.1 | exact h.2.2.2.1
    | exact h.2.2.2.2.1.of_le (by omega) | exact h.2.2.2.2.2.1.of_le (by omega))

/-- Iterated pass emitting all DFS back-edge pairs for CSR bucketing. -/
@[expose] def emitBackPairsProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (env, m) => iterate emitBackPairsStep env m (0, 0)

theorem emitBackPairsProg_realizes :
    Realizes .exact emitBackPairsProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitBackPairsStep emitBackPairsSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitBackPairsProg
  realize [emitBackPairsStep_realizes]
  rcases d with ⟨env, m⟩
  refine iterationSafe_map (step := emitBackPairsStep) (safe := emitBackPairsSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem emitBackPairs_spec {U : MultiGraph} (T : DFSTree U)
    {w pairB tinB isTreeB upPairB inPairB : ℕ}
    (hdp : pairB + 2 * U.m ≤ upPairB) (hdt : tinB + U.n ≤ upPairB)
    (hdi : isTreeB + U.m ≤ upPairB) (hdu : upPairB + 2 * U.m ≤ inPairB)
    (hfit : Fits w (inPairB + 2 * U.m + 1))
    {s : Memory.State} (hfr : inPairB + 2 * U.m ≤ s.frontier)
    (hpairs : UndirPairsAt U pairB s.mem)
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (hist : ∀ e : Fin U.m,
      s.mem (isTreeB + e.val) = ((by classical exact decide (T.IsTreeEdge e) : Bool)).toNat) :
    let env := (((pairB, tinB), (isTreeB, upPairB)), inPairB)
    let prog := emitBackPairsProg (env, U.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitBackPairsStep emitBackPairsSafe w env U.m (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 9 * U.m ∧
    (Memory.spec 0).clientResult s prog = (U.m, (backEdgesOf T).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (upBackPairsOf T) upPairB t.mem ∧
    PairsAt (inBackPairsOf T) inPairB t.mem ∧
    (∀ a, a < upPairB ∨ inPairB + 2 * U.m ≤ a → t.mem a = s.mem a) := by
  classical
  let env := (((pairB, tinB), (isTreeB, upPairB)), inPairB)
  have hgo : ∀ (rem e : ℕ) (t : Memory.State),
      e + rem = U.m → t.frontier = s.frontier →
      let pref := ((List.finRange U.m).take e).filter fun x => decide (¬T.IsTreeEdge x)
      PairsAt (pref.map fun x => (T.loEp x, T.hiEp x)) upPairB t.mem →
      PairsAt (pref.map fun x => (T.hiEp x, T.loEp x)) inPairB t.mem →
      (∀ a, a < upPairB ∨ inPairB + 2 * U.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitBackPairsStep env rem (e, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitBackPairsStep emitBackPairsSafe w env rem (e, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 9 * rem ∧
      (Memory.spec 0).clientResult t prog = (U.m, (backEdgesOf T).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (upBackPairsOf T) upPairB tEnd.mem ∧
      PairsAt (inBackPairsOf T) inPairB tEnd.mem ∧
      (∀ a, a < upPairB ∨ inPairB + 2 * U.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t hsum hfr_t pref hup hin hout
      have he : e = U.m := by omega
      subst he
      have hpeq : pref = backEdgesOf T := by
        dsimp only [pref, backEdgesOf]; rw [List.take_of_length_le (by simp)]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, hpeq],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        by unfold iterate; rw [clientState_pure]; simpa only [upBackPairsOf, ← hpeq] using hup,
        by unfold iterate; rw [clientState_pure]; simpa only [inBackPairsOf, ← hpeq] using hin,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t hsum hfr_t pref hup hin hout
      have he_lt : e < U.m := by omega
      let eF : Fin U.m := ⟨e, he_lt⟩
      have hlen_le : pref.length ≤ e :=
        le_trans (List.length_filter_le _ _) (by simp)
      have hlt_fr : e < (List.finRange U.m).length := by simp [he_lt]
      have hist_e : t.mem (isTreeB + e) = (decide (T.IsTreeEdge eF)).toNat :=
        (hout _ (Or.inl (by omega))).trans (hist eF)
      have hp1_e : t.mem (pairB + e + e) = (U.ep1 eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      have hp2_e : t.mem (pairB + e + e + 1) = (U.ep2 eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).2
      have htu : t.mem (tinB + (U.ep1 eF).val) = T.tin (U.ep1 eF) :=
        (hout _ (Or.inl (by have := (U.ep1 eF).isLt; omega))).trans (htin (U.ep1 eF))
      have htv : t.mem (tinB + (U.ep2 eF).val) = T.tin (U.ep2 eF) :=
        (hout _ (Or.inl (by have := (U.ep2 eF).isLt; omega))).trans (htin (U.ep2 eF))
      have hsafe1 : emitBackPairsSafe w (env, (e, pref.length)) t := by
        dsimp only [emitBackPairsSafe, env]; rw [hp1_e, hp2_e]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by have := (U.ep1 eF).isLt; omega),
          hfit.of_le (by have := (U.ep2 eF).isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set pref' := ((List.finRange U.m).take (e + 1)).filter fun x => decide (¬T.IsTreeEdge x)
      by_cases htr : T.IsTreeEdge eF
      · have hne0 : (decide (T.IsTreeEdge eF)).toNat ≠ 0 := by simp [htr]
        have hpref' : pref' = pref := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filter_append, List.getElem_finRange]
          simp [eF, htr]
        have hres1 : (Memory.spec 0).clientResult t (emitBackPairsStep (env, (e, pref.length))) =
            (e + 1, pref'.length) := by
          unfold emitBackPairsStep
          rw [clientResult_bind_read, hist_e, ite_eq_right hne0, clientResult_pure, hpref']
        have hst1 : (Memory.spec 0).clientState t (emitBackPairsStep (env, (e, pref.length))) =
            t := by
          unfold emitBackPairsStep
          rw [clientState_bind_read, hist_e, ite_eq_right hne0, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitBackPairsStep (env, (e, pref.length)))) := by
          unfold emitBackPairsStep
          refine validHistory_read_bind (by omega) ?_
          rw [hist_e, ite_eq_right hne0]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (emitBackPairsStep (env, (e, pref.length))) t ≤ 9 := by
          unfold emitBackPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hist_e, ite_eq_right hne0, memoryCost_pure]; omega
        have hih := ih (e + 1) t (by omega) hfr_t
          (by change PairsAt (pref'.map _) _ _; rw [hpref']; exact hup)
          (by change PairsAt (pref'.map _) _ _; rw [hpref']; exact hin) hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2⟩
      · have heq0 : (decide (T.IsTreeEdge eF)).toNat = 0 := by simp [htr]
        have hpref' : pref' = pref ++ [eF] := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filter_append, List.getElem_finRange]
          simp [eF, htr]
        have hhi_val : (if T.tin (U.ep1 eF) < T.tin (U.ep2 eF) then (U.ep1 eF).val
            else (U.ep2 eF).val) = (T.hiEp eF).val := by
          rw [DFSTree.hiEp_eq]; split_ifs <;> rfl
        have hlo_val : (if T.tin (U.ep1 eF) < T.tin (U.ep2 eF) then (U.ep2 eF).val
            else (U.ep1 eF).val) = (T.loEp eF).val := by
          rw [DFSTree.loEp_eq]; split_ifs <;> rfl
        set m1 := Function.update t.mem (upPairB + pref.length + pref.length) (T.loEp eF).val
        set m2 := Function.update m1 (upPairB + pref.length + pref.length + 1) (T.hiEp eF).val
        set m3 := Function.update m2 (inPairB + pref.length + pref.length) (T.hiEp eF).val
        set t1 : Memory.State :=
          ⟨Function.update m3 (inPairB + pref.length + pref.length + 1) (T.loEp eF).val, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t (emitBackPairsStep (env, (e, pref.length))) =
            (e + 1, pref'.length) := by
          unfold emitBackPairsStep
          rw [clientResult_bind_read, hist_e, ite_eq_left heq0, clientResult_bind_read, hp1_e,
            clientResult_bind_read, hp2_e, clientResult_bind_read, htu,
            clientResult_bind_read, htv, clientResult_bind_write, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, clientResult_pure,
            hpref', List.length_append, List.length_singleton]
        have hst1 : (Memory.spec 0).clientState t (emitBackPairsStep (env, (e, pref.length))) =
            t1 := by
          unfold emitBackPairsStep
          rw [clientState_bind_read, hist_e, ite_eq_left heq0, clientState_bind_read, hp1_e,
            clientState_bind_read, hp2_e, clientState_bind_read, htu,
            clientState_bind_read, htv, clientState_bind_write, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, clientState_pure]
          dsimp only [t1, m3, m2, m1]; rw [hhi_val, hlo_val]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitBackPairsStep (env, (e, pref.length)))) := by
          unfold emitBackPairsStep
          refine validHistory_read_bind (by omega) ?_
          rw [hist_e, ite_eq_left heq0]
          refine validHistory_read_bind (by omega) ?_
          rw [hp1_e]
          refine validHistory_read_bind (by omega) ?_
          rw [hp2_e]
          refine validHistory_read_bind (by have := (U.ep1 eF).isLt; omega) ?_
          rw [htu]
          refine validHistory_read_bind (by have := (U.ep2 eF).isLt; omega) ?_
          rw [htv]
          have hhi_fit : Fits w (if T.tin (U.ep1 eF) < T.tin (U.ep2 eF) then (U.ep1 eF).val
              else (U.ep2 eF).val) := by
            rw [hhi_val]; exact hfit.of_le (by have := (T.hiEp eF).isLt; omega)
          have hlo_fit : Fits w (if T.tin (U.ep1 eF) < T.tin (U.ep2 eF) then (U.ep2 eF).val
              else (U.ep1 eF).val) := by
            rw [hlo_val]; exact hfit.of_le (by have := (T.loEp eF).isLt; omega)
          exact validHistory_write_bind (by omega) hlo_fit
            (validHistory_write_bind (by dsimp only; omega) hhi_fit
              (validHistory_write_bind (by dsimp only; omega) hhi_fit
                (validHistory_write_bind (by dsimp only; omega) hlo_fit
                  (validHistory_pure _ _ _))))
        have hmc1 : memoryCost (emitBackPairsStep (env, (e, pref.length))) t ≤ 9 := by
          unfold emitBackPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hist_e, ite_eq_left heq0,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp1_e,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp2_e,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htu,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htv,
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hup1 : PairsAt (pref'.map fun x => (T.loEp x, T.hiEp x)) upPairB t1.mem := by
          intro q hq
          have hq' : q < (pref.map (fun x => (T.loEp x, T.hiEp x)) ++
              [(T.loEp eF, T.hiEp eF)]).length := by
            simpa [hpref'] using hq
          have hget : (pref'.map fun x => (T.loEp x, T.hiEp x))[q]'hq =
              (pref.map (fun x => (T.loEp x, T.hiEp x)) ++ [(T.loEp eF, T.hiEp eF)])[q]'hq' := by
            simp [hpref']
          rw [hget]
          by_cases hql : q < pref.length
          · rw [List.getElem_append_left (by simpa using hql)]
            dsimp only [t1, m3, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hup q (by simpa using hql)
          · have hqe : q = pref.length := by simp at hq'; omega
            have hget' : (pref.map (fun x => (T.loEp x, T.hiEp x)) ++
                [(T.loEp eF, T.hiEp eF)])[q]'hq' = (T.loEp eF, T.hiEp eF) := by
              subst hqe; simp
            rw [hget']; subst hqe; dsimp only [t1, m3, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
            exact ⟨rfl, rfl⟩
        have hin1 : PairsAt (pref'.map fun x => (T.hiEp x, T.loEp x)) inPairB t1.mem := by
          intro q hq
          have hq' : q < (pref.map (fun x => (T.hiEp x, T.loEp x)) ++
              [(T.hiEp eF, T.loEp eF)]).length := by
            simpa [hpref'] using hq
          have hget : (pref'.map fun x => (T.hiEp x, T.loEp x))[q]'hq =
              (pref.map (fun x => (T.hiEp x, T.loEp x)) ++ [(T.hiEp eF, T.loEp eF)])[q]'hq' := by
            simp [hpref']
          rw [hget]
          by_cases hql : q < pref.length
          · rw [List.getElem_append_left (by simpa using hql)]
            dsimp only [t1, m3, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hin q (by simpa using hql)
          · have hqe : q = pref.length := by simp at hq'; omega
            have hget' : (pref.map (fun x => (T.hiEp x, T.loEp x)) ++
                [(T.hiEp eF, T.loEp eF)])[q]'hq' = (T.hiEp eF, T.loEp eF) := by
              subst hqe; simp
            rw [hget']; subst hqe; dsimp only [t1, m3, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
            exact ⟨rfl, rfl⟩
        have hout1 : ∀ a, a < upPairB ∨ inPairB + 2 * U.m ≤ a → t1.mem a = s.mem a :=
          fun a ha => by
            dsimp only [t1, m3, m2, m1]
            rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by rcases ha with h | h <;> omega)]
            exact hout a ha
        have hih := ih (e + 1) t1 (by omega) hfr_t hup1 hin1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2⟩
  exact hgo U.m 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ _ => rfl)

/-! ### Helper pass 4: `labelThreeECCProg` (`O(n)`) -/

/-- Single linked-list step assigning a 3-ECC root label across component members. -/
def labelThreeECCStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((preB, dsuParB), compOfB), (t, numC)) => do
    let v ← Memory.read (preB + t)
    let p ← Memory.read (dsuParB + v)
    if p = v then
      Memory.write (compOfB + v) numC
      pure (t + 1, numC + 1)
    else
      let c ← Memory.read (compOfB + p)
      Memory.write (compOfB + v) c
      pure (t + 1, numC)

/-- Realization precondition for `labelThreeECCStep`. -/
@[expose] def labelThreeECCSafe (w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((preB, dsuParB), compOfB), (t, numC)) := d
  let v := s.mem (preB + t)
  let p := s.mem (dsuParB + v)
  Fits w (preB + t) ∧ Fits w (dsuParB + v) ∧ Fits w (compOfB + v) ∧ Fits w (compOfB + p) ∧
  Fits w (t + 1) ∧ Fits w (numC + 1)

theorem labelThreeECCStep_realizes :
    Realizes .exact labelThreeECCStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) labelThreeECCSafe (fun _ _ => 0) := by
  unfold labelThreeECCStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨preB, dsuParB⟩, compOfB⟩, ⟨t, numC⟩⟩
    dsimp only [labelThreeECCSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1
          | exact h.2.2.2.2.1 | exact h.2.2.2.2.2)

/-- Iterated pass labeling all vertices of Tsin's ejected 3-ECC lists. -/
@[expose] def labelThreeECCProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (env, n) => iterate labelThreeECCStep env n (0, 0)

theorem labelThreeECCProg_realizes :
    Realizes .exact labelThreeECCProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe labelThreeECCStep labelThreeECCSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold labelThreeECCProg
  realize [labelThreeECCStep_realizes]
  rcases d with ⟨env, n⟩
  refine iterationSafe_map (step := labelThreeECCStep) (safe := labelThreeECCSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

private theorem tsinRoot_step_eq {n : ℕ} {par : Fin n → Fin n} {tin : Fin n → ℕ}
    (hlt : ∀ x, par x = x ∨ tin (par x) < tin x) (htin_lt : ∀ x, tin x < n)
    (v : Fin n) :
    tsinRoot par n v = tsinRoot par n (par v) := by
  have hfix : ∀ s (y : Fin n), tin y ≤ s → par (par^[s] y) = par^[s] y := by
    intro s; induction s with
    | zero =>
      intro y hy
      rcases hlt y with h | hlt'
      · simpa using h
      · omega
    | succ s ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      rcases hlt y with h | hlt'
      · rw [h]
        have hst : ∀ t, par^[t] y = y := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply, h, iht]
        rw [hst s, h]
      · exact ih (par y) (by omega)
  simp only [tsinRoot_eq]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
    hfix n v (Nat.le_of_lt (htin_lt v))]

private theorem tsinRoot_fixed {n : ℕ} {par : Fin n → Fin n} {v : Fin n} (h : par v = v) :
    tsinRoot par n v = v := by
  rw [tsinRoot_eq]
  have hgo : ∀ k, par^[k] v = v := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, h, ih]
  exact hgo n

theorem labelThreeECC_spec {U : MultiGraph} (hn : 0 < U.n) (T : DFSTree U)
    {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {par : Fin U.n → Fin U.n} (hpar_mono : ∀ x, par x = x ∨ T.tin (par x) < T.tin x)
    {w preB dsuParB compOfB : ℕ}
    (_hdp : preB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ preB)
    (hdpc : preB + U.n ≤ compOfB ∨ compOfB + U.n ≤ preB)
    (hddc : dsuParB + U.n ≤ compOfB ∨ compOfB + U.n ≤ dsuParB)
    (hfit : Fits w (max (max (preB + U.n) (dsuParB + U.n)) (compOfB + U.n) + 1))
    {s : Memory.State}
    (hfr_p : preB + U.n ≤ s.frontier) (hfr_d : dsuParB + U.n ≤ s.frontier)
    (hfr_c : compOfB + U.n ≤ s.frontier)
    (hpre : FinAt order preB s.mem)
    (hdsu : ∀ v : Fin U.n, s.mem (dsuParB + v.val) = (par v).val) :
    let env := ((preB, dsuParB), compOfB)
    let prog := labelThreeECCProg (env, U.n)
    let res := (Memory.spec 0).clientResult s prog
    let tEnd := (Memory.spec 0).clientState s prog
    iterationSafe labelThreeECCStep labelThreeECCSafe w env U.n (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * U.n ∧
    tEnd.frontier = s.frontier ∧
    0 < res.2 ∧ res.2 ≤ U.n ∧
    (∀ v : Fin U.n, tEnd.mem (compOfB + v.val) < res.2) ∧
    (∀ c < res.2, ∃ v : Fin U.n, tEnd.mem (compOfB + v.val) = c) ∧
    (∀ x y : Fin U.n, tEnd.mem (compOfB + x.val) = tEnd.mem (compOfB + y.val) ↔
      tsinRoot par U.n x = tsinRoot par U.n y) ∧
    (∀ a, a < compOfB ∨ compOfB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let env := ((preB, dsuParB), compOfB)
  have hgo : ∀ (rem step numC : ℕ) (t : Memory.State),
      step + rem = U.n → numC ≤ step → (0 < step → 0 < numC) → t.frontier = s.frontier →
      (∀ v : Fin U.n, T.tin v < step → t.mem (compOfB + v.val) < numC) →
      (∀ c < numC, ∃ v : Fin U.n, T.tin v < step ∧ t.mem (compOfB + v.val) = c) →
      (∀ x y : Fin U.n, T.tin x < step → T.tin y < step →
        (t.mem (compOfB + x.val) = t.mem (compOfB + y.val) ↔
          tsinRoot par U.n x = tsinRoot par U.n y)) →
      (∀ a, a < compOfB ∨ compOfB + U.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate labelThreeECCStep env rem (step, numC)
      let res := (Memory.spec 0).clientResult t prog
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe labelThreeECCStep labelThreeECCSafe w env rem (step, numC) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      tEnd.frontier = s.frontier ∧
      0 < res.2 ∧ res.2 ≤ U.n ∧
      (∀ v : Fin U.n, tEnd.mem (compOfB + v.val) < res.2) ∧
      (∀ c < res.2, ∃ v : Fin U.n, tEnd.mem (compOfB + v.val) = c) ∧
      (∀ x y : Fin U.n, tEnd.mem (compOfB + x.val) = tEnd.mem (compOfB + y.val) ↔
        tsinRoot par U.n x = tsinRoot par U.n y) ∧
      (∀ a, a < compOfB ∨ compOfB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro step numC t hsum hnc_le hnc_pos hfr_t hlt_c hsurj hbij hout
      have hst : step = U.n := by omega
      subst hst
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_t,
        by unfold iterate; rw [clientResult_pure]; exact hnc_pos hn,
        by unfold iterate; rw [clientResult_pure]; omega,
        fun v => by unfold iterate; rw [clientResult_pure, clientState_pure]
                    exact hlt_c v (T.tin_lt v),
        fun c hc => by
          unfold iterate at hc ⊢; rw [clientResult_pure] at hc; rw [clientState_pure]
          obtain ⟨v, _, hv⟩ := hsurj c hc; exact ⟨v, hv⟩,
        fun x y => by
          unfold iterate; rw [clientState_pure]; exact hbij x y (T.tin_lt x) (T.tin_lt y),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro step numC t hsum hnc_le hnc_pos hfr_t hlt_c hsurj hbij hout
      have hst_lt : step < order.length := by omega
      let vF : Fin U.n := order[step]'hst_lt
      have htin_v : T.tin vF = step := htin_ord step hst_lt
      have hv_mem : t.mem (preB + step) = vF.val :=
        (hout _ (by rcases hdpc with h | h <;> omega)).trans (hpre step hst_lt)
      have hp_mem : t.mem (dsuParB + vF.val) = (par vF).val :=
        (hout _ (by have := vF.isLt; rcases hddc with h | h <;> omega)).trans (hdsu vF)
      have hsafe1 : labelThreeECCSafe w (env, (step, numC)) t := by
        dsimp only [labelThreeECCSafe, env]; rw [hv_mem, hp_mem]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by have := vF.isLt; omega), hfit.of_le (by have := (par vF).isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      by_cases hfp : par vF = vF
      · have hval_eq : (par vF).val = vF.val := congrArg Fin.val hfp
        set t1 : Memory.State := ⟨Function.update t.mem (compOfB + vF.val) numC, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t (labelThreeECCStep (env, (step, numC))) =
            (step + 1, numC + 1) := by
          unfold labelThreeECCStep
          rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hp_mem,
            ite_eq_left hval_eq, clientResult_bind_write, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (labelThreeECCStep (env, (step, numC))) = t1 := by
          unfold labelThreeECCStep
          rw [clientState_bind_read, hv_mem, clientState_bind_read, hp_mem,
            ite_eq_left hval_eq, clientState_bind_write, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (labelThreeECCStep (env, (step, numC)))) := by
          unfold labelThreeECCStep
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          refine validHistory_read_bind (by have := vF.isLt; omega) ?_
          rw [hp_mem, ite_eq_left hval_eq]
          exact validHistory_write_bind (by have := vF.isLt; omega)
            (hfit.of_le (by omega)) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (labelThreeECCStep (env, (step, numC))) t ≤ 4 := by
          unfold labelThreeECCStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp_mem,
            ite_eq_left hval_eq, memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
        have hroot_v : tsinRoot par U.n vF = vF := tsinRoot_fixed hfp
        have hroot_ne_old : ∀ x : Fin U.n, T.tin x < step → tsinRoot par U.n x ≠ vF := by
          intro x hx hrx
          have hle_root : ∀ k (y : Fin U.n), T.tin (par^[k] y) ≤ T.tin y := by
            intro k; induction k with
            | zero => intro y; exact le_rfl
            | succ k ihk =>
              intro y; rw [Function.iterate_succ_apply']
              rcases hpar_mono (par^[k] y) with h1 | h1
              · rw [h1]; exact ihk y
              · exact le_trans (Nat.le_of_lt h1) (ihk y)
          have := hle_root U.n x; change T.tin (tsinRoot par U.n x) ≤ T.tin x at this
          rw [hrx, htin_v] at this; omega
        have hlt1 : ∀ v : Fin U.n, T.tin v < step + 1 → t1.mem (compOfB + v.val) < numC + 1 := by
          intro v hv; dsimp only [t1]
          by_cases hvv : v = vF
          · subst hvv; rw [Function.update_self]; omega
          · rw [Function.update_of_ne (fun h => hvv (Fin.ext (by omega)))]
            have hne_t : T.tin v ≠ step := fun h => hvv (T.tin_inj (h.trans htin_v.symm))
            have := hlt_c v (by omega); omega
        have hsurj1 : ∀ c < numC + 1, ∃ v : Fin U.n, T.tin v < step + 1 ∧
            t1.mem (compOfB + v.val) = c := by
          intro c hc
          by_cases hcn : c = numC
          · subst hcn; exact ⟨vF, by omega, Function.update_self _ _ _⟩
          · obtain ⟨v, hv_t, hv_c⟩ := hsurj c (by omega)
            have hvv : v ≠ vF := fun h => by rw [h, htin_v] at hv_t; omega
            refine ⟨v, by omega, ?_⟩
            dsimp only [t1]; rw [Function.update_of_ne (fun h => hvv (Fin.ext (by omega))), hv_c]
        have hbij1 : ∀ x y : Fin U.n, T.tin x < step + 1 → T.tin y < step + 1 →
            (t1.mem (compOfB + x.val) = t1.mem (compOfB + y.val) ↔
              tsinRoot par U.n x = tsinRoot par U.n y) := by
          intro x y hx hy; dsimp only [t1]
          by_cases hxv : x = vF <;> by_cases hyv : y = vF
          · subst hxv; subst hyv; simp
          · subst hxv
            have hyt : T.tin y < step := by
              have : T.tin y ≠ step := fun h => hyv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_self, Function.update_of_ne (fun h => hyv (Fin.ext (by omega))),
              hroot_v]
            have h1 := hlt_c y hyt
            have h2 := hroot_ne_old y hyt
            exact ⟨fun heq => by omega, fun heq => absurd heq.symm h2⟩
          · subst hyv
            have hxt : T.tin x < step := by
              have : T.tin x ≠ step := fun h => hxv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_self, Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              hroot_v]
            have h1 := hlt_c x hxt
            have h2 := hroot_ne_old x hxt
            exact ⟨fun heq => by omega, fun heq => absurd heq h2⟩
          · have hxt : T.tin x < step := by
              have : T.tin x ≠ step := fun h => hxv (T.tin_inj (h.trans htin_v.symm)); omega
            have hyt : T.tin y < step := by
              have : T.tin y ≠ step := fun h => hyv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              Function.update_of_ne (fun h => hyv (Fin.ext (by omega)))]
            exact hbij x y hxt hyt
        have hout1 : ∀ a, a < compOfB ∨ compOfB + U.n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega)]
          exact hout a ha
        have hih := ih (step + 1) (numC + 1) t1 (by omega) (by omega) (fun _ => by omega) hfr_t
          hlt1 hsurj1 hbij1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hres1, hst1]
             exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hres1, hst1]
             exact hih.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2.2⟩
      · have hval_ne : (par vF).val ≠ vF.val := fun h => hfp (Fin.ext h)
        have hp_lt : T.tin (par vF) < step := by
          rcases hpar_mono vF with h | h
          · exact absurd h hfp
          · omega
        have hstep_pos : 0 < step := by omega
        have hpc_lt : t.mem (compOfB + (par vF).val) < numC := hlt_c (par vF) hp_lt
        set c := t.mem (compOfB + (par vF).val)
        set t1 : Memory.State := ⟨Function.update t.mem (compOfB + vF.val) c, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t (labelThreeECCStep (env, (step, numC))) =
            (step + 1, numC) := by
          unfold labelThreeECCStep
          rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hp_mem,
            ite_eq_right hval_ne, clientResult_bind_read, clientResult_bind_write,
            clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (labelThreeECCStep (env, (step, numC))) = t1 := by
          unfold labelThreeECCStep
          rw [clientState_bind_read, hv_mem, clientState_bind_read, hp_mem,
            ite_eq_right hval_ne, clientState_bind_read, clientState_bind_write,
            clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (labelThreeECCStep (env, (step, numC)))) := by
          unfold labelThreeECCStep
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          refine validHistory_read_bind (by have := vF.isLt; omega) ?_
          rw [hp_mem, ite_eq_right hval_ne]
          refine validHistory_read_bind (by have := (par vF).isLt; omega) ?_
          exact validHistory_write_bind (by have := vF.isLt; omega)
            (hfit.of_le (by omega)) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (labelThreeECCStep (env, (step, numC))) t ≤ 4 := by
          unfold labelThreeECCStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hp_mem,
            ite_eq_right hval_ne, memoryCost_bind', memoryCost_read, clientResult_read,
            clientState_read, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hrv : tsinRoot par U.n vF = tsinRoot par U.n (par vF) :=
          tsinRoot_step_eq hpar_mono T.tin_lt vF
        have hlt1 : ∀ v : Fin U.n, T.tin v < step + 1 → t1.mem (compOfB + v.val) < numC := by
          intro v hv; dsimp only [t1]
          by_cases hvv : v = vF
          · subst hvv; rw [Function.update_self]; exact hpc_lt
          · rw [Function.update_of_ne (fun h => hvv (Fin.ext (by omega)))]
            have hne_t : T.tin v ≠ step := fun h => hvv (T.tin_inj (h.trans htin_v.symm))
            exact hlt_c v (by omega)
        have hsurj1 : ∀ c' < numC, ∃ v : Fin U.n, T.tin v < step + 1 ∧
            t1.mem (compOfB + v.val) = c' := by
          intro c' hc'
          obtain ⟨v, hv_t, hv_c⟩ := hsurj c' hc'
          have hvv : v ≠ vF := fun h => by rw [h, htin_v] at hv_t; omega
          refine ⟨v, by omega, ?_⟩
          dsimp only [t1]; rw [Function.update_of_ne (fun h => hvv (Fin.ext (by omega))), hv_c]
        have hbij1 : ∀ x y : Fin U.n, T.tin x < step + 1 → T.tin y < step + 1 →
            (t1.mem (compOfB + x.val) = t1.mem (compOfB + y.val) ↔
              tsinRoot par U.n x = tsinRoot par U.n y) := by
          intro x y hx hy; dsimp only [t1]
          by_cases hxv : x = vF <;> by_cases hyv : y = vF
          · subst hxv; subst hyv; simp
          · subst hxv
            have hyt : T.tin y < step := by
              have : T.tin y ≠ step := fun h => hyv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_self, Function.update_of_ne (fun h => hyv (Fin.ext (by omega))),
              hrv]
            exact hbij (par vF) y hp_lt hyt
          · subst hyv
            have hxt : T.tin x < step := by
              have : T.tin x ≠ step := fun h => hxv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_self, Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              hrv]
            exact hbij x (par vF) hxt hp_lt
          · have hxt : T.tin x < step := by
              have : T.tin x ≠ step := fun h => hxv (T.tin_inj (h.trans htin_v.symm)); omega
            have hyt : T.tin y < step := by
              have : T.tin y ≠ step := fun h => hyv (T.tin_inj (h.trans htin_v.symm)); omega
            rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
              Function.update_of_ne (fun h => hyv (Fin.ext (by omega)))]
            exact hbij x y hxt hyt
        have hout1 : ∀ a, a < compOfB ∨ compOfB + U.n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega)]
          exact hout a ha
        have hih := ih (step + 1) numC t1 (by omega) (by omega) (fun _ => hnc_pos hstep_pos) hfr_t
          hlt1 hsurj1 hbij1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hres1, hst1]
             exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hres1, hst1]
             exact hih.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2.2⟩
  exact hgo U.n 0 0 s (Nat.zero_add _) le_rfl (fun h => by omega) rfl
    (fun _ h => by omega) (fun _ h => by omega) (fun _ _ h => by omega) (fun _ _ => rfl)

end Papers.arxiv_2605_13074
