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

public import Papers.arxiv_2602_23401.DynamicDyckTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Two-Pass Bottom-Up Greedy Tree Clustering

Partitions any symmetric degree-`≤ 3` graph on `Fin M` (`M < B * z`, `z ≥ 1`) via its BFS
spanning forest into `< 2 * B` active connected clusters of size `≤ 3 * z` plus completely
isolated dormant connected components of size `< z`, in strictly `≤ 11 * M` steps.
-/

namespace Papers.arxiv_2602_23401

public section

/-- Output of two-pass linear-time bottom-up greedy clustering of a degree-`≤ 3` graph on
`Fin M`. -/
structure ClusterDecomp (M : ℕ) where
  /-- Underlying BFS spanning forest result. -/
  bfs : BfsResult M
  /-- Number of initial active clusters emitted (`< 2 * B` when `M < B * z`). -/
  numClusters : ℕ
  /-- Active cluster assignment (`none` for vertices in dormant tiny components). -/
  clusterOf : Fin M → Option ℕ
  /-- Vertex list of each active cluster `c < numClusters` (size `≤ 3 * z`). -/
  clusterVerts : ℕ → List (Fin M)
  /-- Tree edges inside each active cluster `c < numClusters` (size `≤ 3 * z`). -/
  clusterEdges : ℕ → List (Fin M × Fin M)
  /-- Vertex list of each dormant tiny component indexed by its BFS root `r` (size `< z`). -/
  dormantVerts : Fin M → List (Fin M)
  /-- Tree edges inside each dormant tiny component indexed by its BFS root `r` (size `< z`). -/
  dormantEdges : Fin M → List (Fin M × Fin M)
  /-- Total elementary steps performed (`O(M)`). -/
  steps : ℕ

private structure ClustP1State (M : ℕ) where
  pendSize : Fin M → ℕ
  subEmitted : Fin M → Bool
  rootCluster : Fin M → Option ℕ
  isBigRoot : Fin M → Bool
  numClusters : ℕ
  steps : ℕ

private structure ClustP2State (M : ℕ) where
  clusterOf : Fin M → Option ℕ
  clusterVerts : ℕ → List (Fin M)
  clusterEdges : ℕ → List (Fin M × Fin M)
  dormantVerts : Fin M → List (Fin M)
  dormantEdges : Fin M → List (Fin M × Fin M)
  steps : ℕ

private def buildChildren {M : ℕ} (parent : Fin M → Option (Fin M)) :
    (Fin M → List (Fin M)) × ℕ :=
  let ch := (List.finRange M).foldl (fun acc x ↦
    match parent x with
    | some p => fun y ↦ if y = p then x :: acc y else acc y
    | none => acc) (fun _ ↦ [])
  (ch, M)

private def clustPass1Step {M : ℕ} (parent : Fin M → Option (Fin M))
    (children : Fin M → List (Fin M)) (z : ℕ) (st : ClustP1State M) (u : Fin M) :
    ClustP1State M :=
  let cs := children u
  let sz := 1 + cs.foldl (fun acc c ↦ acc + st.pendSize c) 0
  let anyE := cs.any (fun c ↦ st.subEmitted c)
  let stepCost := 1 + cs.length
  if z ≤ sz then
    let id := st.numClusters
    { pendSize := fun v ↦ if v = u then 0 else st.pendSize v
      subEmitted := fun v ↦ if v = u then true else st.subEmitted v
      rootCluster := fun v ↦ if v = u then some id else st.rootCluster v
      isBigRoot := fun v ↦ if v = u then true else st.isBigRoot v
      numClusters := id + 1
      steps := st.steps + stepCost }
  else if (parent u).isNone && anyE then
    let id := st.numClusters
    { pendSize := fun v ↦ if v = u then 0 else st.pendSize v
      subEmitted := fun v ↦ if v = u then true else st.subEmitted v
      rootCluster := fun v ↦ if v = u then some id else st.rootCluster v
      isBigRoot := fun v ↦ if v = u then false else st.isBigRoot v
      numClusters := id + 1
      steps := st.steps + stepCost }
  else
    { pendSize := fun v ↦ if v = u then sz else st.pendSize v
      subEmitted := fun v ↦ if v = u then anyE else st.subEmitted v
      rootCluster := fun v ↦ if v = u then none else st.rootCluster v
      isBigRoot := fun v ↦ if v = u then false else st.isBigRoot v
      numClusters := st.numClusters
      steps := st.steps + stepCost }

private def clustPass2Step {M : ℕ} (parent : Fin M → Option (Fin M))
    (comp : Fin M → Fin M) (rootCluster : Fin M → Option ℕ)
    (st : ClustP2State M) (u : Fin M) : ClustP2State M :=
  match rootCluster u with
  | some cid =>
    { st with
      clusterOf := fun v ↦ if v = u then some cid else st.clusterOf v
      clusterVerts := fun c ↦ if c = cid then u :: st.clusterVerts c else st.clusterVerts c
      steps := st.steps + 1 }
  | none =>
    match parent u with
    | none =>
      { st with
        clusterOf := fun v ↦ if v = u then none else st.clusterOf v
        dormantVerts := fun r ↦ if r = u then u :: st.dormantVerts r else st.dormantVerts r
        steps := st.steps + 1 }
    | some p =>
      match st.clusterOf p with
      | some cid =>
        { st with
          clusterOf := fun v ↦ if v = u then some cid else st.clusterOf v
          clusterVerts := fun c ↦ if c = cid then u :: st.clusterVerts c else st.clusterVerts c
          clusterEdges := fun c ↦
            if c = cid then (p, u) :: st.clusterEdges c else st.clusterEdges c
          steps := st.steps + 1 }
      | none =>
        let r := comp p
        { st with
          clusterOf := fun v ↦ if v = u then none else st.clusterOf v
          dormantVerts := fun w ↦ if w = r then u :: st.dormantVerts w else st.dormantVerts w
          dormantEdges := fun w ↦
            if w = r then (p, u) :: st.dormantEdges w else st.dormantEdges w
          steps := st.steps + 1 }

/-- Two-pass linear-time bottom-up greedy clustering of a symmetric degree-`≤ 3` graph on `Fin M`
with threshold `z`. -/
def clusterForestInit {M : ℕ} (adj : Fin M → List (Fin M)) (z : ℕ) : ClusterDecomp M :=
  let bfs := bfsSpanningForestAdj adj
  let (ch, chSteps) := buildChildren bfs.parent
  let p1_0 : ClustP1State M :=
    { pendSize := fun _ ↦ 0, subEmitted := fun _ ↦ false, rootCluster := fun _ ↦ none,
      isBigRoot := fun _ ↦ false, numClusters := 0, steps := 0 }
  let p1 := bfs.postOrder.foldl (clustPass1Step bfs.parent ch z) p1_0
  let p2_0 : ClustP2State M :=
    { clusterOf := fun _ ↦ none, clusterVerts := fun _ ↦ [], clusterEdges := fun _ ↦ [],
      dormantVerts := fun _ ↦ [], dormantEdges := fun _ ↦ [], steps := 0 }
  let p2 := bfs.postOrder.reverse.foldl (clustPass2Step bfs.parent bfs.comp p1.rootCluster) p2_0
  { bfs := bfs
    numClusters := p1.numClusters
    clusterOf := p2.clusterOf
    clusterVerts := p2.clusterVerts
    clusterEdges := p2.clusterEdges
    dormantVerts := p2.dormantVerts
    dormantEdges := p2.dormantEdges
    steps := bfs.steps + chSteps + p1.steps + p2.steps }

/-- The `bfs` field of `clusterForestInit adj z` equals `bfsSpanningForestAdj adj`. -/
theorem clusterForestInit_bfs {M : ℕ} (adj : Fin M → List (Fin M)) (z : ℕ) :
    (clusterForestInit adj z).bfs = bfsSpanningForestAdj adj := by rfl

private theorem buildChildren_spec {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) (hdeg : ∀ v : Fin M, (adj v).length ≤ 3) :
    let bfs := bfsSpanningForestAdj adj
    let ch := (buildChildren bfs.parent).1
    (∀ p x : Fin M, x ∈ ch p ↔ bfs.parent x = some p) ∧
    (∀ p : Fin M, (ch p).Nodup) ∧
    (∀ p : Fin M, (ch p).length ≤ 3) := by
  let bfs := bfsSpanningForestAdj adj
  obtain ⟨hfsub, -, -, -, hpsome, -, -, -, -⟩ := bfsSpanningForestAdj_spec hsym
  suffices h : ∀ (l : List (Fin M)) (acc : Fin M → List (Fin M)),
      l.Nodup → (∀ p, (acc p).Nodup) → (∀ p x, x ∈ acc p → x ∉ l) →
      let res := l.foldl (fun a x ↦
        match bfs.parent x with
        | some p => fun y ↦ if y = p then x :: a y else a y
        | none => a) acc
      (∀ p x, x ∈ res p ↔ x ∈ acc p ∨ (x ∈ l ∧ bfs.parent x = some p)) ∧
      (∀ p, (res p).Nodup) by
    have h0 := h (List.finRange M) (fun _ ↦ []) (List.nodup_finRange M)
      (fun _ ↦ List.nodup_nil) (fun _ _ hx ↦ by cases hx)
    have hmem : ∀ p x, x ∈ (buildChildren bfs.parent).1 p ↔ bfs.parent x = some p := by
      intro p x
      simpa [buildChildren, bfs, List.mem_finRange] using h0.1 p x
    have hnd : ∀ p, ((buildChildren bfs.parent).1 p).Nodup := h0.2
    refine ⟨hmem, hnd, fun p ↦ ?_⟩
    have hsub : ((buildChildren bfs.parent).1 p).toFinset ⊆ (adj p).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      have hp := (hmem p x).mp hx
      exact hfsub (p, x) (hpsome x p hp).1
    calc ((buildChildren bfs.parent).1 p).length
        = ((buildChildren bfs.parent).1 p).toFinset.card :=
          (List.toFinset_card_of_nodup (hnd p)).symm
      _ ≤ (adj p).toFinset.card := Finset.card_le_card hsub
      _ ≤ (adj p).length := List.toFinset_card_le _
      _ ≤ 3 := hdeg p
  intro l
  induction l with
  | nil => intro acc _ hnd _; exact ⟨fun _ _ ↦ by simp, hnd⟩
  | cons x xs ih =>
    intro acc hnd_l hnd_acc hdisj
    rcases List.nodup_cons.mp hnd_l with ⟨hx_nm, hxs_nd⟩
    rw [List.foldl_cons]
    cases hpx : bfs.parent x with
    | none =>
      obtain ⟨hm, hn⟩ := ih acc hxs_nd hnd_acc (fun p y hy hys ↦
        hdisj p y hy (List.mem_cons_of_mem _ hys))
      refine ⟨fun p y ↦ ?_, hn⟩
      rw [hm p y]
      exact ⟨fun h ↦ h.elim Or.inl fun ⟨hy, hp⟩ ↦ Or.inr ⟨List.mem_cons_of_mem _ hy, hp⟩,
        fun h ↦ h.elim Or.inl fun ⟨hy, hp⟩ ↦ (List.mem_cons.mp hy).elim
          (fun hxy ↦ by subst hxy; simp [hpx] at hp) (fun htl ↦ Or.inr ⟨htl, hp⟩)⟩
    | some q =>
      let acc1 : Fin M → List (Fin M) := fun y ↦ if y = q then x :: acc y else acc y
      have hnd1 : ∀ p, (acc1 p).Nodup := fun p ↦ by
        dsimp only [acc1]; split_ifs
        · exact List.nodup_cons.mpr ⟨fun hx ↦ hdisj p x hx List.mem_cons_self, hnd_acc p⟩
        · exact hnd_acc p
      have hdisj1 : ∀ p y, y ∈ acc1 p → y ∉ xs := fun p y hy hys ↦ by
        dsimp only [acc1] at hy; split_ifs at hy
        · exact (List.mem_cons.mp hy).elim (fun h ↦ hx_nm (h ▸ hys))
            (fun h ↦ hdisj p y h (List.mem_cons_of_mem _ hys))
        · exact hdisj p y hy (List.mem_cons_of_mem _ hys)
      obtain ⟨hm, hn⟩ := ih acc1 hxs_nd hnd1 hdisj1
      refine ⟨fun p y ↦ ?_, hn⟩
      rw [hm p y]; dsimp only [acc1]
      refine ⟨fun h ↦ h.elim (fun h ↦ ?_) (fun ⟨hy, hp⟩ ↦ Or.inr ⟨List.mem_cons_of_mem _ hy, hp⟩),
        fun h ↦ h.elim (fun h ↦ Or.inl (by split_ifs <;> simp [h])) (fun ⟨hy, hp⟩ ↦ ?_)⟩
      · split_ifs at h with hpq
        · exact (List.mem_cons.mp h).elim (fun hxy ↦ Or.inr ⟨hxy ▸ List.mem_cons_self,
            hxy ▸ hpq.symm ▸ hpx⟩) Or.inl
        · exact Or.inl h
      · exact (List.mem_cons.mp hy).elim
          (fun hxy ↦ Or.inl (by subst hxy; simp [Option.some.inj (hp.symm.trans hpx)]))
          (fun htl ↦ Or.inr ⟨htl, hp⟩)

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum
  | [], init => by simp
  | x :: xs, init => by
    rw [List.foldl_cons, foldl_add_eq_sum f xs, List.map_cons, List.sum_cons]
    omega

private theorem nodup_idxOf_getElem {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : ℕ) (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => by cases hi
  | a :: as, hnd, 0, _ => by simp
  | a :: as, hnd, i + 1, hi => by
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
    have hne : a ≠ as[i] := fun h ↦ ha (h ▸ List.getElem_mem hi')
    rw [List.getElem_cons_succ, List.idxOf_cons_ne as hne]
    exact congrArg (· + 1) (nodup_idxOf_getElem as has i hi')

private theorem foldl_pass1_preserves {M : ℕ} (parent : Fin M → Option (Fin M))
    (children : Fin M → List (Fin M)) (z : ℕ) :
    ∀ (l : List (Fin M)) (st : ClustP1State M),
      l.Nodup →
      (∀ u, u ∉ children u) →
      l.Pairwise (fun x y ↦ y ∉ children x) →
      (∀ u ∈ l, (children u).length ≤ 3) →
      (∀ x c, st.rootCluster x = some c → c < st.numClusters) →
      (∀ x y c, st.rootCluster x = some c → st.rootCluster y = some c → x = y) →
      (∀ x ∈ l, st.rootCluster x = none) →
      (∀ c < st.numClusters, ∃ r, r ∉ l ∧ st.rootCluster r = some c) →
      (∀ x, st.rootCluster x = none → st.isBigRoot x = false) →
      let st' := l.foldl (clustPass1Step parent children z) st
      (∀ x, x ∉ l →
        st'.pendSize x = st.pendSize x ∧ st'.subEmitted x = st.subEmitted x ∧
        st'.rootCluster x = st.rootCluster x ∧ st'.isBigRoot x = st.isBigRoot x) ∧
      (∀ u ∈ l,
        let sz := 1 + ((children u).map st'.pendSize).sum
        let anyE := (children u).any st'.subEmitted
        (z ≤ sz → st'.pendSize u = 0 ∧ st'.subEmitted u = true ∧
          st'.rootCluster u ≠ none ∧ st'.isBigRoot u = true) ∧
        (sz < z → (parent u).isNone = true → anyE = true →
          st'.pendSize u = 0 ∧ st'.subEmitted u = true ∧
          st'.rootCluster u ≠ none ∧ st'.isBigRoot u = false) ∧
        (sz < z → ((parent u).isNone = false ∨ anyE = false) →
          st'.pendSize u = sz ∧ st'.subEmitted u = anyE ∧
          st'.rootCluster u = none ∧ st'.isBigRoot u = false)) ∧
      (∀ x c, st'.rootCluster x = some c → c < st'.numClusters) ∧
      (∀ x y c, st'.rootCluster x = some c → st'.rootCluster y = some c → x = y) ∧
      (∀ c < st'.numClusters, ∃ r, st'.rootCluster r = some c) ∧
      (∀ x, st'.rootCluster x = none → st'.isBigRoot x = false) ∧
      st'.steps ≤ st.steps + 4 * l.length := by
  intro l
  induction l with
  | nil =>
    intro st _ _ _ _ hrc_lt hrc_inj _ hsurj hbig
    refine ⟨fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, (fun _ h ↦ by cases h), hrc_lt, hrc_inj, ?_, hbig,
      by simp⟩
    intro c hc
    obtain ⟨r, _, hr⟩ := hsurj c hc
    exact ⟨r, hr⟩
  | cons u us ih =>
    intro st hnd hirr hpw hdeg hrc_lt hrc_inj hall_none hsurj hbig
    rcases List.nodup_cons.mp hnd with ⟨hu_nus, hus_nd⟩
    rcases List.pairwise_cons.mp hpw with ⟨hu_ch_nus, hus_pw⟩
    have hch_nus : ∀ c ∈ children u, c ∉ us := fun c hc hcus ↦ hu_ch_nus c hcus hc
    have hch_neu : ∀ c ∈ children u, c ≠ u := fun c hc hcu ↦ hirr u (hcu ▸ hc)
    let st1 := clustPass1Step parent children z st u
    have hst1_ne : ∀ x, x ≠ u →
        st1.pendSize x = st.pendSize x ∧ st1.subEmitted x = st.subEmitted x ∧
        st1.rootCluster x = st.rootCluster x ∧ st1.isBigRoot x = st.isBigRoot x := by
      intro x hxu
      dsimp only [st1, clustPass1Step]
      split_ifs <;> simp [hxu]
    have hst1_lt : ∀ x c, st1.rootCluster x = some c → c < st1.numClusters := by
      intro x c hxc
      dsimp only [st1, clustPass1Step] at hxc ⊢
      split_ifs at hxc ⊢ <;> dsimp only at hxc ⊢
      · by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte, Option.some.injEq] at hxc; omega
        · simp only [hxu, ↓reduceIte] at hxc; exact Nat.lt_succ_of_lt (hrc_lt x c hxc)
      · by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte, Option.some.injEq] at hxc; omega
        · simp only [hxu, ↓reduceIte] at hxc; exact Nat.lt_succ_of_lt (hrc_lt x c hxc)
      · by_cases hxu : x = u
        · subst hxu; simp at hxc
        · simp only [hxu, ↓reduceIte] at hxc; exact hrc_lt x c hxc
    have hst1_inj : ∀ x y c, st1.rootCluster x = some c → st1.rootCluster y = some c → x = y := by
      intro x y c hx hy
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · exact hxu.trans hyu.symm
      · exfalso
        rw [(hst1_ne y hyu).2.2.1] at hy
        have hlt := hrc_lt y c hy
        dsimp only [st1, clustPass1Step] at hx
        split_ifs at hx <;> dsimp only at hx <;> simp only [hxu, ↓reduceIte] at hx
        · cases hx; omega
        · cases hx; omega
        · cases hx
      · exfalso
        rw [(hst1_ne x hxu).2.2.1] at hx
        have hlt := hrc_lt x c hx
        dsimp only [st1, clustPass1Step] at hy
        split_ifs at hy <;> dsimp only at hy <;> simp only [hyu, ↓reduceIte] at hy
        · cases hy; omega
        · cases hy; omega
        · cases hy
      · rw [(hst1_ne x hxu).2.2.1] at hx
        rw [(hst1_ne y hyu).2.2.1] at hy
        exact hrc_inj x y c hx hy
    have hst1_none : ∀ x ∈ us, st1.rootCluster x = none := by
      intro x hx
      have hxu : x ≠ u := fun h ↦ hu_nus (h ▸ hx)
      rw [(hst1_ne x hxu).2.2.1]
      exact hall_none x (List.mem_cons_of_mem _ hx)
    have hst1_surj : ∀ c < st1.numClusters, ∃ r, r ∉ us ∧ st1.rootCluster r = some c := by
      intro c hc
      dsimp only [st1, clustPass1Step] at hc ⊢
      split_ifs at hc ⊢ <;> dsimp only at hc ⊢
      · by_cases hce : c = st.numClusters
        · subst hce; exact ⟨u, hu_nus, by simp⟩
        · obtain ⟨r, hr, hrc⟩ := hsurj c (by omega)
          have hru : r ≠ u := fun h ↦ hr (h ▸ List.mem_cons_self)
          exact ⟨r, fun h ↦ hr (List.mem_cons_of_mem _ h), by simp [hru, hrc]⟩
      · by_cases hce : c = st.numClusters
        · subst hce; exact ⟨u, hu_nus, by simp⟩
        · obtain ⟨r, hr, hrc⟩ := hsurj c (by omega)
          have hru : r ≠ u := fun h ↦ hr (h ▸ List.mem_cons_self)
          exact ⟨r, fun h ↦ hr (List.mem_cons_of_mem _ h), by simp [hru, hrc]⟩
      · obtain ⟨r, hr, hrc⟩ := hsurj c hc
        have hru : r ≠ u := fun h ↦ hr (h ▸ List.mem_cons_self)
        exact ⟨r, fun h ↦ hr (List.mem_cons_of_mem _ h), by simp [hru, hrc]⟩
    have hst1_big : ∀ x, st1.rootCluster x = none → st1.isBigRoot x = false := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu
        dsimp only [st1, clustPass1Step] at hx ⊢
        split_ifs at hx ⊢ <;> dsimp only at hx ⊢
        · simp at hx
        · simp at hx
        · simp
      · rw [(hst1_ne x hxu).2.2.1] at hx
        rw [(hst1_ne x hxu).2.2.2]
        exact hbig x hx
    have hst1_steps : st1.steps ≤ st.steps + 4 := by
      have hd := hdeg u List.mem_cons_self
      dsimp only [st1, clustPass1Step]
      split_ifs <;> dsimp only <;> omega
    rw [List.foldl_cons]
    obtain ⟨hpres, hmem, hlt', hinj', hsurj', hbig', hsteps'⟩ :=
      ih st1 hus_nd hirr hus_pw (fun v hv ↦ hdeg v (List.mem_cons_of_mem _ hv))
        hst1_lt hst1_inj hst1_none hst1_surj hst1_big
    set st' := us.foldl (clustPass1Step parent children z) st1
    refine ⟨?_, ?_, hlt', hinj', hsurj', hbig', ?_⟩
    · intro x hx
      have hxu : x ≠ u := fun h ↦ hx (h ▸ List.mem_cons_self)
      have hxus : x ∉ us := fun h ↦ hx (List.mem_cons_of_mem _ h)
      obtain ⟨h1, h2, h3, h4⟩ := hpres x hxus
      obtain ⟨g1, g2, g3, g4⟩ := hst1_ne x hxu
      exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4⟩
    · intro v hv
      rcases List.mem_cons.mp hv with hvu | hvus
      · subst hvu
        obtain ⟨hu1, hu2, hu3, hu4⟩ := hpres v hu_nus
        have hch_eq_p : (children v).map st'.pendSize = (children v).map st.pendSize := by
          refine List.map_congr_left fun c hc ↦ ?_
          exact (hpres c (hch_nus c hc)).1.trans (hst1_ne c (hch_neu c hc)).1
        have hch_eq_e : (children v).any st'.subEmitted = (children v).any st.subEmitted := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          exact exists_congr fun c ↦ and_congr_right fun hc ↦ by
            rw [(hpres c (hch_nus c hc)).2.1, (hst1_ne c (hch_neu c hc)).2.1]
        have hsz_eq : 1 + (children v).foldl (fun acc c ↦ acc + st.pendSize c) 0 =
            1 + ((children v).map st'.pendSize).sum := by
          rw [hch_eq_p, foldl_add_eq_sum]; omega
        dsimp only
        rw [hu1, hu2, hu3, hu4]
        dsimp only [st1, clustPass1Step]
        rw [hsz_eq, ← hch_eq_e]
        refine ⟨?_, ?_, ?_⟩
        · intro hge
          simp only [hge, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
        · intro hlt hpn hae
          have hnge : ¬(z ≤ 1 + ((children v).map st'.pendSize).sum) := by omega
          simp only [hnge, hpn, hae, Bool.and_self, ↓reduceIte, ne_eq, reduceCtorEq,
            not_false_eq_true, and_self]
        · intro hlt hcond
          have hnge : ¬(z ≤ 1 + ((children v).map st'.pendSize).sum) := by omega
          have hband : ((parent v).isNone && (children v).any st'.subEmitted) = false := by
            rcases hcond with h | h <;> simp [h]
          simp only [hnge, hband, Bool.false_eq_true, ↓reduceIte, and_self]
      · exact hmem v hvus
    · simp only [List.length_cons]
      omega

/-- Well-founded top-root function: walks `parent` upward until hitting a cluster root
(`rootCluster u ≠ none`) or a BFS forest root (`parent u = none`). -/
private def topRootAux {M : ℕ} (parent : Fin M → Option (Fin M))
    (rootCluster : Fin M → Option ℕ) (postOrder : List (Fin M))
    (hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p)
    (hmem : ∀ x : Fin M, x ∈ postOrder) : Fin M → Fin M :=
  fun u ↦
    match hrc : rootCluster u with
    | some _ => u
    | none =>
      match hp : parent u with
      | none => u
      | some p =>
        have hlt : postOrder.length - postOrder.idxOf p <
            postOrder.length - postOrder.idxOf u := by
          have h1 := hord u p hp
          have h2 : postOrder.idxOf p < postOrder.length := List.idxOf_lt_length_iff.mpr (hmem p)
          omega
        topRootAux parent rootCluster postOrder hord hmem p
termination_by u => postOrder.length - postOrder.idxOf u

private theorem topRootAux_of_some {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {postOrder : List (Fin M)}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    {hmem : ∀ x : Fin M, x ∈ postOrder} {u : Fin M} {c : ℕ} (h : rootCluster u = some c) :
    topRootAux parent rootCluster postOrder hord hmem u = u := by
  rw [topRootAux]
  split <;> simp_all

private theorem topRootAux_of_none_none {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {postOrder : List (Fin M)}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    {hmem : ∀ x : Fin M, x ∈ postOrder} {u : Fin M}
    (h1 : rootCluster u = none) (h2 : parent u = none) :
    topRootAux parent rootCluster postOrder hord hmem u = u := by
  rw [topRootAux]
  split
  · simp_all
  · split <;> simp_all

private theorem topRootAux_of_none_some {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {postOrder : List (Fin M)}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    {hmem : ∀ x : Fin M, x ∈ postOrder} {u p : Fin M}
    (h1 : rootCluster u = none) (h2 : parent u = some p) :
    topRootAux parent rootCluster postOrder hord hmem u =
      topRootAux parent rootCluster postOrder hord hmem p := by
  conv_lhs => rw [topRootAux]
  split
  · simp_all
  · split <;> simp_all

/-- Uncut descendant subtree rooted at `u`: all vertices reaching `u` via `parent` without
crossing any intermediate vertex `w ≠ u` with `rootCluster w ≠ none`. -/
private def uncutSubtree {M : ℕ} (parent : Fin M → Option (Fin M))
    (children : Fin M → List (Fin M)) (rootCluster : Fin M → Option ℕ)
    (postOrder : List (Fin M))
    (hch : ∀ p x, x ∈ children p ↔ parent x = some p)
    (hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p)
    (u : Fin M) : Finset (Fin M) :=
  insert u (((children u).attach.map fun ⟨c, hc⟩ ↦
    have : postOrder.idxOf c < postOrder.idxOf u := hord c u ((hch u c).mp hc)
    if rootCluster c = none then uncutSubtree parent children rootCluster postOrder hch hord c
    else ∅).foldr (· ∪ ·) ∅)
termination_by postOrder.idxOf u

private theorem mem_foldr_union {α : Type*} [DecidableEq α] (x : α) :
    ∀ (l : List (Finset α)), x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s
  | [] => by simp
  | s :: ss => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_foldr_union x ss]

private theorem mem_uncutSubtree_iff {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (u v : Fin M) :
    v ∈ uncutSubtree parent children rootCluster postOrder hch hord u ↔
      v = u ∨ ∃ c ∈ children u, rootCluster c = none ∧
        v ∈ uncutSubtree parent children rootCluster postOrder hch hord c := by
  conv_lhs => rw [uncutSubtree]
  rw [Finset.mem_insert, mem_foldr_union]
  constructor
  · rintro (rfl | ⟨s, hs, hvs⟩)
    · exact Or.inl rfl
    · rcases List.mem_map.mp hs with ⟨⟨c, hc⟩, _, rfl⟩
      dsimp only at hvs
      split_ifs at hvs with hrc
      · exact Or.inr ⟨c, hc, hrc, hvs⟩
      · cases hvs
  · rintro (rfl | ⟨c, hc, hrc, hvc⟩)
    · exact Or.inl rfl
    · right
      refine ⟨uncutSubtree parent children rootCluster postOrder hch hord c, ?_, hvc⟩
      refine List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, ?_⟩
      simp [hrc]

private theorem uncutSubtree_idx_le {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (u : Fin M) :
    ∀ v ∈ uncutSubtree parent children rootCluster postOrder hch hord u,
      postOrder.idxOf v ≤ postOrder.idxOf u := by
  intro v hv
  rw [mem_uncutSubtree_iff] at hv
  rcases hv with rfl | ⟨c, hc, _, hvc⟩
  · exact Nat.le_refl _
  · have hlt : postOrder.idxOf c < postOrder.idxOf u := hord c u ((hch u c).mp hc)
    have ih := uncutSubtree_idx_le c v hvc
    omega
termination_by postOrder.idxOf u

private theorem topRootAux_eq_of_mem_uncut {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder) (x y : Fin M)
    (hxy : y ∈ uncutSubtree parent children rootCluster postOrder hch hord x)
    (hrx : rootCluster x = none) :
    topRootAux parent rootCluster postOrder hord hmem y =
      topRootAux parent rootCluster postOrder hord hmem x := by
  rw [mem_uncutSubtree_iff] at hxy
  rcases hxy with rfl | ⟨c', hc', hrc', hyc'⟩
  · rfl
  · have hlt' : postOrder.idxOf c' < postOrder.idxOf x := hord c' x ((hch x c').mp hc')
    have ih := topRootAux_eq_of_mem_uncut hmem c' y hyc' hrc'
    rw [ih, topRootAux_of_none_some hrc' ((hch x c').mp hc')]
termination_by postOrder.idxOf x

private theorem uncutSubtree_disjoint {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder) :
    ∀ u v : Fin M, v ∈ uncutSubtree parent children rootCluster postOrder hch hord u →
      (rootCluster u ≠ none ∨ parent u = none) →
      topRootAux parent rootCluster postOrder hord hmem v = u := by
  intro u v hv hstop
  rw [mem_uncutSubtree_iff] at hv
  rcases hv with rfl | ⟨c, hc, hrc, hvc⟩
  · rcases hstop with h | h
    · cases h1 : rootCluster v with
      | none => exact absurd h1 h
      | some cid => exact topRootAux_of_some h1
    · cases h1 : rootCluster v with
      | none => exact topRootAux_of_none_none h1 h
      | some cid => exact topRootAux_of_some h1
  · have h1 := topRootAux_eq_of_mem_uncut hmem c v hvc hrc
    rw [h1, topRootAux_of_none_some hrc ((hch u c).mp hc)]
    rcases hstop with h | h
    · cases h2 : rootCluster u with
      | none => exact absurd h2 h
      | some cid => exact topRootAux_of_some h2
    · cases h2 : rootCluster u with
      | none => exact topRootAux_of_none_none h2 h
      | some cid => exact topRootAux_of_some h2

private theorem mem_uncutSubtree_parent {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (a v : Fin M)
    (hv : v ∈ uncutSubtree parent children rootCluster postOrder hch hord a) :
    v = a ∨ ∃ p, parent v = some p ∧
      p ∈ uncutSubtree parent children rootCluster postOrder hch hord a := by
  rw [mem_uncutSubtree_iff] at hv
  rcases hv with rfl | ⟨c, hc, hrc, hvc⟩
  · exact Or.inl rfl
  · have hlt : postOrder.idxOf c < postOrder.idxOf a := hord c a ((hch a c).mp hc)
    rcases mem_uncutSubtree_parent c v hvc with rfl | ⟨p, hpv, hpc⟩
    · exact Or.inr ⟨a, (hch a v).mp hc, (mem_uncutSubtree_iff a a).mpr (Or.inl rfl)⟩
    · exact Or.inr ⟨p, hpv, (mem_uncutSubtree_iff a p).mpr (Or.inr ⟨c, hc, hrc, hpc⟩)⟩
termination_by postOrder.idxOf a

private theorem uncutSubtree_child_disjoint_aux {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder)
    (u c₁ c₂ : Fin M) (h₁ : c₁ ∈ children u) (h₂ : c₂ ∈ children u) (hne : c₁ ≠ c₂)
    (v : Fin M)
    (hv₁ : v ∈ uncutSubtree parent children rootCluster postOrder hch hord c₁)
    (hv₂ : v ∈ uncutSubtree parent children rootCluster postOrder hch hord c₂) : False := by
  have hp1 := (hch u c₁).mp h₁
  have hp2 := (hch u c₂).mp h₂
  have hi1 : postOrder.idxOf c₁ < postOrder.idxOf u := hord c₁ u hp1
  have hi2 : postOrder.idxOf c₂ < postOrder.idxOf u := hord c₂ u hp2
  rcases mem_uncutSubtree_parent c₁ v hv₁ with rfl | ⟨p₁, hvp₁, hp₁c₁⟩
  · rcases mem_uncutSubtree_parent c₂ v hv₂ with hEq | ⟨p₂, hvp₂, hp₂c₂⟩
    · exact hne hEq
    · rw [hp1] at hvp₂; cases hvp₂
      have := uncutSubtree_idx_le c₂ u hp₂c₂; omega
  · rcases mem_uncutSubtree_parent c₂ v hv₂ with rfl | ⟨p₂, hvp₂, hp₂c₂⟩
    · rw [hp2] at hvp₁; cases hvp₁
      have := uncutSubtree_idx_le c₁ u hp₁c₁; omega
    · rw [hvp₁] at hvp₂; cases hvp₂
      have hlt : postOrder.length - postOrder.idxOf p₁ <
          postOrder.length - postOrder.idxOf v := by
        have hltv := hord v p₁ hvp₁
        have hlen := List.idxOf_lt_length_iff.mpr (hmem p₁)
        omega
      exact uncutSubtree_child_disjoint_aux hmem u c₁ c₂ h₁ h₂ hne p₁ hp₁c₁ hp₂c₂
termination_by postOrder.length - postOrder.idxOf v

private theorem uncutSubtree_child_disjoint {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder)
    (u c₁ c₂ : Fin M) (h₁ : c₁ ∈ children u) (h₂ : c₂ ∈ children u) (hne : c₁ ≠ c₂) :
    Disjoint (uncutSubtree parent children rootCluster postOrder hch hord c₁)
      (uncutSubtree parent children rootCluster postOrder hch hord c₂) :=
  Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    uncutSubtree_child_disjoint_aux hmem u c₁ c₂ h₁ h₂ hne v hv₁ hv₂

private theorem uncutSubtree_trans {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (c b a : Fin M) (hrc : rootCluster b = none)
    (hab : a ∈ uncutSubtree parent children rootCluster postOrder hch hord b)
    (hbc : b ∈ uncutSubtree parent children rootCluster postOrder hch hord c) :
    a ∈ uncutSubtree parent children rootCluster postOrder hch hord c := by
  rw [mem_uncutSubtree_iff] at hbc
  rcases hbc with rfl | ⟨c', hc', hrc', hbc'⟩
  · exact hab
  · have hlt : postOrder.idxOf c' < postOrder.idxOf c := hord c' c ((hch c c').mp hc')
    exact (mem_uncutSubtree_iff c a).mpr
      (Or.inr ⟨c', hc', hrc', uncutSubtree_trans c' b a hrc hab hbc'⟩)
termination_by postOrder.idxOf c

private theorem mem_uncutSubtree_of_topRoot {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder) (r v : Fin M)
    (htop : topRootAux parent rootCluster postOrder hord hmem v = r) :
    v ∈ uncutSubtree parent children rootCluster postOrder hch hord r := by
  cases hrc : rootCluster v with
  | some cid =>
    rw [topRootAux_of_some hrc] at htop; subst htop
    exact (mem_uncutSubtree_iff v v).mpr (Or.inl rfl)
  | none =>
    cases hp : parent v with
    | none =>
      rw [topRootAux_of_none_none hrc hp] at htop; subst htop
      exact (mem_uncutSubtree_iff v v).mpr (Or.inl rfl)
    | some p =>
      rw [topRootAux_of_none_some hrc hp] at htop
      have hlt : postOrder.length - postOrder.idxOf p <
          postOrder.length - postOrder.idxOf v := by
        have h1 := hord v p hp
        have h2 := List.idxOf_lt_length_iff.mpr (hmem p)
        omega
      have hpr : p ∈ uncutSubtree parent children rootCluster postOrder hch hord r :=
        mem_uncutSubtree_of_topRoot hmem r p htop
      have hvp : v ∈ uncutSubtree parent children rootCluster postOrder hch hord p :=
        (mem_uncutSubtree_iff p v).mpr
          (Or.inr ⟨v, (hch p v).mpr hp, hrc, (mem_uncutSubtree_iff v v).mpr (Or.inl rfl)⟩)
      cases hrcp : rootCluster p with
      | some cid =>
        rw [topRootAux_of_some hrcp] at htop; subst htop; exact hvp
      | none =>
        exact uncutSubtree_trans r p v hrcp hvp hpr
termination_by postOrder.length - postOrder.idxOf v

private theorem card_foldr_union_disjoint {α : Type*} [DecidableEq α] :
    ∀ (l : List (Finset α)),
      l.Pairwise Disjoint →
      (l.foldr (· ∪ ·) (∅ : Finset α)).card = (l.map Finset.card).sum
  | [], _ => by simp
  | s :: ss, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hs, hss⟩
    rw [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint,
      card_foldr_union_disjoint ss hss]
    rw [Finset.disjoint_left]
    intro x hxs hxss
    obtain ⟨t, ht, hxt⟩ := (mem_foldr_union x ss).mp hxss
    exact Finset.disjoint_left.mp (hs t ht) hxs hxt

private theorem uncutSubtree_card {M : ℕ} {parent : Fin M → Option (Fin M)}
    {children : Fin M → List (Fin M)} {rootCluster : Fin M → Option ℕ}
    {postOrder : List (Fin M)}
    {hch : ∀ p x, x ∈ children p ↔ parent x = some p}
    {hch_nd : ∀ p, (children p).Nodup}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder) (u : Fin M) :
    (uncutSubtree parent children rootCluster postOrder hch hord u).card =
      1 + ((children u).map fun c ↦
        if rootCluster c = none then
          (uncutSubtree parent children rootCluster postOrder hch hord c).card
        else 0).sum := by
  conv_lhs => rw [uncutSubtree]
  let fs := (children u).attach.map fun ⟨c, hc⟩ ↦
    if rootCluster c = none then
      uncutSubtree parent children rootCluster postOrder hch hord c
    else ∅
  have hu_nmem : u ∉ fs.foldr (· ∪ ·) ∅ := by
    intro h
    obtain ⟨s, hs, hus⟩ := (mem_foldr_union u fs).mp h
    rcases List.mem_map.mp hs with ⟨⟨c, hc⟩, _, rfl⟩
    dsimp only at hus
    split_ifs at hus with hrc
    · have h1 := uncutSubtree_idx_le c u hus
      have h2 := hord c u ((hch u c).mp hc)
      omega
    · cases hus
  rw [Finset.card_insert_of_notMem hu_nmem]
  have hpw : fs.Pairwise Disjoint := by
    have hnd_att : (children u).attach.Nodup := List.nodup_attach.mpr (hch_nd u)
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hnd_att
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ _ _ hne
    have hcne : c₁ ≠ c₂ := fun h ↦ hne (Subtype.ext h)
    dsimp only
    split_ifs
    · exact uncutSubtree_child_disjoint hmem u c₁ c₂ hc₁ hc₂ hcne
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
  rw [card_foldr_union_disjoint fs hpw]
  have hmap : fs.map Finset.card = (children u).map (fun c ↦
      if rootCluster c = none then
        (uncutSubtree parent children rootCluster postOrder hch hord c).card
      else 0) := by
    simp only [fs, List.map_map, Function.comp_def]
    rw [← List.attach_map_val (l := children u)]
    refine List.map_congr_left fun ⟨c, hc⟩ _ ↦ ?_
    dsimp only
    split_ifs <;> simp
  rw [hmap, Nat.add_comm]

private theorem topRootAux_stop {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {postOrder : List (Fin M)}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder) (u : Fin M) :
    let r := topRootAux parent rootCluster postOrder hord hmem u
    rootCluster r ≠ none ∨ parent r = none := by
  cases hrc : rootCluster u with
  | some cid =>
    rw [topRootAux_of_some hrc]
    exact Or.inl (by simp [hrc])
  | none =>
    cases hp : parent u with
    | none =>
      rw [topRootAux_of_none_none hrc hp]
      exact Or.inr hp
    | some p =>
      rw [topRootAux_of_none_some hrc hp]
      have hlt : postOrder.length - postOrder.idxOf p <
          postOrder.length - postOrder.idxOf u := by
        have h1 := hord u p hp
        have h2 := List.idxOf_lt_length_iff.mpr (hmem p)
        omega
      exact topRootAux_stop hmem p
termination_by postOrder.length - postOrder.idxOf u

private theorem topRootAux_comp {M : ℕ} {parent : Fin M → Option (Fin M)}
    {comp : Fin M → Fin M} {rootCluster : Fin M → Option ℕ} {postOrder : List (Fin M)}
    {hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p}
    (hmem : ∀ x : Fin M, x ∈ postOrder)
    (hpcomp : ∀ x p, parent x = some p → comp x = comp p) (u : Fin M) :
    comp (topRootAux parent rootCluster postOrder hord hmem u) = comp u := by
  cases hrc : rootCluster u with
  | some cid => rw [topRootAux_of_some hrc]
  | none =>
    cases hp : parent u with
    | none => rw [topRootAux_of_none_none hrc hp]
    | some p =>
      rw [topRootAux_of_none_some hrc hp]
      have hlt : postOrder.length - postOrder.idxOf p <
          postOrder.length - postOrder.idxOf u := by
        have h1 := hord u p hp
        have h2 := List.idxOf_lt_length_iff.mpr (hmem p)
        omega
      exact (topRootAux_comp hmem hpcomp p).trans (hpcomp u p hp).symm
termination_by postOrder.length - postOrder.idxOf u

private structure Pass2Inv {M : ℕ} (parent : Fin M → Option (Fin M))
    (rootCluster : Fin M → Option ℕ) (topRoot : Fin M → Fin M)
    (l : List (Fin M)) (st : ClustP2State M) : Prop where
  co : ∀ x, x ∉ l → st.clusterOf x = rootCluster (topRoot x)
  cv : ∀ c x, x ∈ st.clusterVerts c ↔ x ∉ l ∧ rootCluster (topRoot x) = some c
  cv_nd : ∀ c, (st.clusterVerts c).Nodup
  ce : ∀ c e, e ∈ st.clusterEdges c →
    parent e.2 = some e.1 ∧ e.1 ∉ l ∧ e.2 ∉ l ∧
    rootCluster (topRoot e.1) = some c ∧ rootCluster (topRoot e.2) = some c
  ce_len : ∀ c, (st.clusterEdges c).length ≤ (st.clusterVerts c).length
  cc : ∀ c x, x ∉ l → rootCluster (topRoot x) = some c →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ st.clusterEdges c) x (topRoot x)
  dv : ∀ r x, x ∈ st.dormantVerts r ↔ x ∉ l ∧ rootCluster (topRoot x) = none ∧ topRoot x = r
  dv_nd : ∀ r, (st.dormantVerts r).Nodup
  de : ∀ r e, e ∈ st.dormantEdges r →
    parent e.2 = some e.1 ∧ e.1 ∉ l ∧ e.2 ∉ l ∧
    rootCluster (topRoot e.1) = none ∧ topRoot e.1 = r ∧
    rootCluster (topRoot e.2) = none ∧ topRoot e.2 = r
  de_len : ∀ r, (st.dormantEdges r).length ≤ (st.dormantVerts r).length
  dc : ∀ r x, x ∉ l → rootCluster (topRoot x) = none → topRoot x = r →
    Relation.EqvGen (fun a b ↦ (a, b) ∈ st.dormantEdges r) x r

private theorem pass2_addCluster_inv {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {topRoot : Fin M → Fin M}
    {u : Fin M} {us : List (Fin M)} {st : ClustP2State M} {cid : ℕ}
    {ce' : ℕ → List (Fin M × Fin M)}
    (hu_nus : u ∉ us) (hinv : Pass2Inv parent rootCluster topRoot (u :: us) st)
    (hrcu : rootCluster (topRoot u) = some cid)
    (hce' : ∀ c e, e ∈ ce' c →
      parent e.2 = some e.1 ∧ e.1 ∉ us ∧ e.2 ∉ us ∧
      rootCluster (topRoot e.1) = some c ∧ rootCluster (topRoot e.2) = some c)
    (hce_len' : ∀ c, (ce' c).length ≤ (if c = cid then (st.clusterVerts c).length + 1
      else (st.clusterVerts c).length))
    (hce_sub : ∀ c e, e ∈ st.clusterEdges c → e ∈ ce' c)
    (hcc_u : Relation.EqvGen (fun a b ↦ (a, b) ∈ ce' cid) u (topRoot u)) :
    Pass2Inv parent rootCluster topRoot us
      { st with
        clusterOf := fun v ↦ if v = u then some cid else st.clusterOf v
        clusterVerts := fun c ↦ if c = cid then u :: st.clusterVerts c else st.clusterVerts c
        clusterEdges := ce'
        steps := st.steps + 1 } := by
  refine ⟨?_, ?_, ?_, hce', ?_, ?_, ?_, hinv.dv_nd, ?_, hinv.de_len, ?_⟩
  · intro x hx; dsimp only
    by_cases hxu : x = u
    · subst hxu; simp [hrcu]
    · simp only [hxu, ↓reduceIte]; exact hinv.co x (by simp [hxu, hx])
  · intro c x; dsimp only
    by_cases hcc' : c = cid
    · subst hcc'; simp only [↓reduceIte, List.mem_cons, hinv.cv, not_or]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ ⟨hu_nus, hrcu⟩) (fun ⟨⟨_, hnus⟩, hr⟩ ↦ ⟨hnus, hr⟩),
        fun ⟨hnus, hr⟩ ↦ if hxu : x = u then Or.inl hxu else Or.inr ⟨⟨hxu, hnus⟩, hr⟩⟩
    · simp only [hcc', ↓reduceIte, hinv.cv, List.mem_cons, not_or]
      exact ⟨fun ⟨⟨_, hnus⟩, hr⟩ ↦ ⟨hnus, hr⟩, fun ⟨hnus, hr⟩ ↦
        ⟨⟨fun hxu ↦ by subst hxu; rw [hrcu] at hr; cases hr; exact hcc' rfl, hnus⟩, hr⟩⟩
  · intro c; dsimp only
    split_ifs
    · exact List.nodup_cons.mpr ⟨fun hu ↦ ((hinv.cv c u).mp hu).1 List.mem_cons_self, hinv.cv_nd c⟩
    · exact hinv.cv_nd c
  · intro c; dsimp only
    have := hce_len' c
    split_ifs at this ⊢
    · rw [List.length_cons]; exact this
    · exact this
  · intro c x hx hrcx; dsimp only
    by_cases hxu : x = u
    · subst hxu
      have hce : c = cid := Option.some.inj (hrcx.symm.trans hrcu)
      subst hce; exact hcc_u
    · exact (hinv.cc c x (by simp [hxu, hx]) hrcx).mono fun a b hab ↦ hce_sub c (a, b) hab
  · intro r x; dsimp only; rw [hinv.dv r x, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨_, hnus⟩, h1, h2⟩ ↦ ⟨hnus, h1, h2⟩, fun ⟨hnus, h1, h2⟩ ↦
      ⟨⟨(fun hxu ↦ by subst hxu; rw [hrcu] at h1; cases h1), hnus⟩, h1, h2⟩⟩
  · intro r e he; dsimp only at he
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv.de r e he
    exact ⟨h1, fun h ↦ h2 (List.mem_cons_of_mem _ h), fun h ↦ h3 (List.mem_cons_of_mem _ h),
      h4, h5, h6, h7⟩
  · intro r x hx h1 h2; dsimp only
    have hxu : x ≠ u := fun h ↦ by subst h; rw [hrcu] at h1; cases h1
    exact hinv.dc r x (by simp [hxu, hx]) h1 h2

private theorem pass2_addDormant_inv {M : ℕ} {parent : Fin M → Option (Fin M)}
    {rootCluster : Fin M → Option ℕ} {topRoot : Fin M → Fin M}
    {u : Fin M} {us : List (Fin M)} {st : ClustP2State M} {r₀ : Fin M}
    {de' : Fin M → List (Fin M × Fin M)}
    (hu_nus : u ∉ us) (hinv : Pass2Inv parent rootCluster topRoot (u :: us) st)
    (hrcu : rootCluster (topRoot u) = none) (htu : topRoot u = r₀)
    (hde' : ∀ r e, e ∈ de' r →
      parent e.2 = some e.1 ∧ e.1 ∉ us ∧ e.2 ∉ us ∧
      rootCluster (topRoot e.1) = none ∧ topRoot e.1 = r ∧
      rootCluster (topRoot e.2) = none ∧ topRoot e.2 = r)
    (hde_len' : ∀ r, (de' r).length ≤ (if r = r₀ then (st.dormantVerts r).length + 1
      else (st.dormantVerts r).length))
    (hde_sub : ∀ r e, e ∈ st.dormantEdges r → e ∈ de' r)
    (hdc_u : Relation.EqvGen (fun a b ↦ (a, b) ∈ de' r₀) u r₀) :
    Pass2Inv parent rootCluster topRoot us
      { st with
        clusterOf := fun v ↦ if v = u then none else st.clusterOf v
        dormantVerts := fun r ↦ if r = r₀ then u :: st.dormantVerts r else st.dormantVerts r
        dormantEdges := de'
        steps := st.steps + 1 } := by
  refine ⟨?_, ?_, hinv.cv_nd, ?_, hinv.ce_len, ?_, ?_, ?_, hde', ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hxu : x = u
    · subst hxu; simp [hrcu]
    · simp only [hxu, ↓reduceIte]; exact hinv.co x (by simp [hxu, hx])
  · intro c x; dsimp only; rw [hinv.cv c x, List.mem_cons, not_or]
    exact ⟨fun ⟨⟨_, hnus⟩, hr⟩ ↦ ⟨hnus, hr⟩, fun ⟨hnus, hr⟩ ↦
      ⟨⟨(fun hxu ↦ by subst hxu; rw [hrcu] at hr; cases hr), hnus⟩, hr⟩⟩
  · intro c e he; dsimp only at he
    obtain ⟨h1, h2, h3, h4, h5⟩ := hinv.ce c e he
    exact ⟨h1, fun h ↦ h2 (List.mem_cons_of_mem _ h), fun h ↦ h3 (List.mem_cons_of_mem _ h), h4, h5⟩
  · intro c x hx hrcx; dsimp only
    have hxu : x ≠ u := fun h ↦ by subst h; rw [hrcu] at hrcx; cases hrcx
    exact hinv.cc c x (by simp [hxu, hx]) hrcx
  · intro r x; dsimp only
    by_cases hrr : r = r₀
    · subst hrr; simp only [↓reduceIte, List.mem_cons, hinv.dv, not_or]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ ⟨hu_nus, hrcu, htu⟩)
          (fun ⟨⟨_, hnus⟩, h1, h2⟩ ↦ ⟨hnus, h1, h2⟩),
        fun ⟨hnus, h1, h2⟩ ↦ if hxu : x = u then Or.inl hxu else Or.inr ⟨⟨hxu, hnus⟩, h1, h2⟩⟩
    · simp only [hrr, ↓reduceIte, hinv.dv, List.mem_cons, not_or]
      exact ⟨fun ⟨⟨_, hnus⟩, h1, h2⟩ ↦ ⟨hnus, h1, h2⟩, fun ⟨hnus, h1, h2⟩ ↦
        ⟨⟨(fun hxu ↦ by subst hxu; exact hrr (h2.symm.trans htu)), hnus⟩, h1, h2⟩⟩
  · intro r; dsimp only
    split_ifs
    · exact List.nodup_cons.mpr ⟨fun hu ↦ ((hinv.dv r u).mp hu).1 List.mem_cons_self, hinv.dv_nd r⟩
    · exact hinv.dv_nd r
  · intro r; dsimp only
    have := hde_len' r
    split_ifs at this ⊢
    · rw [List.length_cons]; exact this
    · exact this
  · intro r x hx h1 h2; dsimp only
    by_cases hxu : x = u
    · subst hxu
      have hre : r = r₀ := h2.symm.trans htu
      subst hre; exact hdc_u
    · exact (hinv.dc r x (by simp [hxu, hx]) h1 h2).mono fun a b hab ↦ hde_sub r (a, b) hab

private theorem foldl_pass2_preserves {M : ℕ} (parent : Fin M → Option (Fin M))
    (comp : Fin M → Fin M) (rootCluster : Fin M → Option ℕ) (postOrder : List (Fin M))
    (hord : ∀ x p, parent x = some p → postOrder.idxOf x < postOrder.idxOf p)
    (hmem : ∀ x : Fin M, x ∈ postOrder)
    (hpcomp : ∀ x p, parent x = some p → comp x = comp p)
    (hnone_comp : ∀ x, parent x = none → comp x = x) :
    let topRoot := topRootAux parent rootCluster postOrder hord hmem
    ∀ (l : List (Fin M)) (st : ClustP2State M),
      l.Nodup →
      l.Pairwise (fun x y ↦ parent x ≠ some y) →
      (∀ x, parent x ≠ some x) →
      Pass2Inv parent rootCluster topRoot l st →
      let st' := l.foldl (clustPass2Step parent comp rootCluster) st
      Pass2Inv parent rootCluster topRoot [] st' ∧ st'.steps = st.steps + l.length := by
  intro topRoot l
  induction l with
  | nil => intro st _ _ _ hinv; exact ⟨hinv, by simp⟩
  | cons u us ih =>
    intro st hnd hpw hirr hinv
    rcases List.nodup_cons.mp hnd with ⟨hu_nus, hus_nd⟩
    rcases List.pairwise_cons.mp hpw with ⟨hu_pw, hus_pw⟩
    let st1 := clustPass2Step parent comp rootCluster st u
    rw [List.foldl_cons]
    have hstep : Pass2Inv parent rootCluster topRoot us st1 ∧ st1.steps = st.steps + 1 := by
      have hce_old : ∀ c e, e ∈ st.clusterEdges c →
          parent e.2 = some e.1 ∧ e.1 ∉ us ∧ e.2 ∉ us ∧
          rootCluster (topRoot e.1) = some c ∧ rootCluster (topRoot e.2) = some c :=
        fun c e he ↦ let ⟨h1, h2, h3, h4, h5⟩ := hinv.ce c e he
          ⟨h1, fun h ↦ h2 (List.mem_cons_of_mem _ h), fun h ↦ h3 (List.mem_cons_of_mem _ h), h4, h5⟩
      have hde_old : ∀ r e, e ∈ st.dormantEdges r →
          parent e.2 = some e.1 ∧ e.1 ∉ us ∧ e.2 ∉ us ∧
          rootCluster (topRoot e.1) = none ∧ topRoot e.1 = r ∧
          rootCluster (topRoot e.2) = none ∧ topRoot e.2 = r :=
        fun r e he ↦ let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hinv.de r e he
          ⟨h1, fun h ↦ h2 (List.mem_cons_of_mem _ h), fun h ↦ h3 (List.mem_cons_of_mem _ h),
            h4, h5, h6, h7⟩
      dsimp only [st1, clustPass2Step]
      cases hrc : rootCluster u with
      | some cid =>
        dsimp only
        have htu : topRoot u = u := topRootAux_of_some hrc
        exact ⟨pass2_addCluster_inv hu_nus hinv (by rw [htu, hrc]) hce_old
          (fun c ↦ by have := hinv.ce_len c; split_ifs <;> omega)
          (fun _ _ h ↦ h) (by rw [htu]; exact .refl u), rfl⟩
      | none =>
        dsimp only
        cases hpu : parent u with
        | none =>
          dsimp only
          have htu : topRoot u = u := topRootAux_of_none_none hrc hpu
          exact ⟨pass2_addDormant_inv hu_nus hinv (by rw [htu, hrc]) htu hde_old
            (fun r ↦ by have := hinv.de_len r; split_ifs <;> omega)
            (fun _ _ h ↦ h) (.refl u), rfl⟩
        | some p =>
          dsimp only
          have htu : topRoot u = topRoot p := topRootAux_of_none_some hrc hpu
          have hp_ncons : p ∉ u :: us := fun hm ↦
            (List.mem_cons.mp hm).elim (fun h ↦ hirr p (h ▸ hpu)) (fun h ↦ hu_pw p h hpu)
          have hp_nus : p ∉ us := fun h ↦ hp_ncons (List.mem_cons_of_mem _ h)
          have hcop : st.clusterOf p = rootCluster (topRoot p) := hinv.co p hp_ncons
          cases hst_p : st.clusterOf p with
          | some cid =>
            dsimp only
            have hrcp : rootCluster (topRoot p) = some cid := hcop.symm.trans hst_p
            have hrcu : rootCluster (topRoot u) = some cid := htu ▸ hrcp
            refine ⟨pass2_addCluster_inv hu_nus hinv hrcu ?_ ?_ ?_ ?_, rfl⟩
            · intro c e he
              by_cases hcc' : c = cid
              · subst hcc'; simp only [↓reduceIte, List.mem_cons] at he
                exact he.elim (fun h ↦ h ▸ ⟨hpu, hp_nus, hu_nus, hrcp, hrcu⟩) (hce_old c e)
              · simp only [hcc', ↓reduceIte] at he; exact hce_old c e he
            · intro c; have := hinv.ce_len c; split_ifs; · rw [List.length_cons]; omega
              · omega
            · intro c e he; split_ifs <;> simp [he]
            · rw [htu]
              exact .trans _ _ _ (.symm _ _ (.rel p u (by simp)))
                ((hinv.cc cid p hp_ncons hrcp).mono fun a b hab ↦ by simp [hab])
          | none =>
            dsimp only
            have hrcp : rootCluster (topRoot p) = none := hcop.symm.trans hst_p
            have hrcu : rootCluster (topRoot u) = none := htu ▸ hrcp
            have htp_root : parent (topRoot p) = none :=
              (topRootAux_stop hmem p).elim (fun h ↦ absurd hrcp h) id
            have hcp_eq : comp p = topRoot p := by
              rw [← topRootAux_comp (hord := hord) hmem hpcomp p, hnone_comp _ htp_root]
            refine ⟨pass2_addDormant_inv hu_nus hinv hrcu (htu.trans hcp_eq.symm) ?_ ?_ ?_ ?_, rfl⟩
            · intro r e he
              by_cases hrr : r = comp p
              · subst hrr; simp only [↓reduceIte, List.mem_cons] at he
                exact he.elim (fun h ↦
                    h ▸ ⟨hpu, hp_nus, hu_nus, hrcp, hcp_eq.symm, hrcu, htu.trans hcp_eq.symm⟩)
                  (hde_old (comp p) e)
              · simp only [hrr, ↓reduceIte] at he; exact hde_old r e he
            · intro r; have := hinv.de_len r; split_ifs; · rw [List.length_cons]; omega
              · omega
            · intro r e he; split_ifs <;> simp [he]
            · exact .trans _ _ _ (.symm _ _ (.rel p u (by simp)))
                ((hinv.dc (comp p) p hp_ncons hrcp hcp_eq.symm).mono fun a b hab ↦ by simp [hab])
    obtain ⟨hinv', hst'⟩ := ih st1 hus_nd hus_pw hirr hstep.1
    refine ⟨hinv', ?_⟩
    change (us.foldl (clustPass2Step parent comp rootCluster) st1).steps =
      st.steps + (u :: us).length
    simp only [List.length_cons]
    omega

/-- **Complete specification of `clusterForestInit`**: on any symmetric degree-`≤ 3` graph on
`Fin M` with `z ≥ 1` and `M < B * z`, produces `< 2 * B` active connected clusters of size
`≤ 3 * z` plus completely isolated dormant connected components of size `< z` in `≤ 11 * M`
steps. -/
theorem clusterForestInit_spec {M B z : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) (hdeg : ∀ v : Fin M, (adj v).length ≤ 3)
    (hz : 1 ≤ z) (hMB : M < B * z) :
    let res := clusterForestInit adj z
    res.numClusters < 2 * B ∧
    (∀ v c, res.clusterOf v = some c → c < res.numClusters) ∧
    (∀ c v, v ∈ res.clusterVerts c ↔ res.clusterOf v = some c) ∧
    (∀ c, (res.clusterVerts c).Nodup) ∧
    (∀ c, (res.clusterVerts c).length ≤ 3 * z) ∧
    (∀ c e, e ∈ res.clusterEdges c →
      e.2 ∈ adj e.1 ∧ res.clusterOf e.1 = some c ∧ res.clusterOf e.2 = some c) ∧
    (∀ c, (res.clusterEdges c).length ≤ 3 * z) ∧
    (∀ c u v, u ∈ res.clusterVerts c → v ∈ res.clusterVerts c →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ res.clusterEdges c) u v) ∧
    (∀ r v, v ∈ res.dormantVerts r ↔ res.clusterOf v = none ∧ res.bfs.comp v = r) ∧
    (∀ r, (res.dormantVerts r).Nodup) ∧
    (∀ r, (res.dormantVerts r).length < z) ∧
    (∀ r e, e ∈ res.dormantEdges r →
      e.2 ∈ adj e.1 ∧ res.clusterOf e.1 = none ∧ res.bfs.comp e.1 = r ∧
      res.clusterOf e.2 = none ∧ res.bfs.comp e.2 = r) ∧
    (∀ r, (res.dormantEdges r).length < z) ∧
    (∀ r u v, u ∈ res.dormantVerts r → v ∈ res.dormantVerts r →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ res.dormantEdges r) u v) ∧
    (∀ a b, b ∈ adj a →
      (res.clusterOf a = none ↔ res.clusterOf b = none) ∧
      (res.clusterOf a = none → res.bfs.comp a = res.bfs.comp b)) ∧
    res.steps ≤ 11 * M := by
  unfold clusterForestInit
  dsimp only
  obtain ⟨hfsub, -, -, hcomp_adj, hpsome, hpost_nd, hpost_mem, hpost_ord, hbfs_steps⟩ :=
    bfsSpanningForestAdj_spec hsym
  obtain ⟨-, hnone_comp⟩ := bfsSpanningForestAdj_tree_spec hsym
  obtain ⟨hch_mem, hch_nd, hch_len⟩ := buildChildren_spec hsym hdeg
  set bfs := bfsSpanningForestAdj adj
  set ch := (buildChildren bfs.parent).1
  have hirr_ch : ∀ u, u ∉ ch u := fun u hu ↦ by
    have := hpost_ord u u ((hch_mem u u).mp hu); omega
  have hpw_post : bfs.postOrder.Pairwise (fun x y ↦ y ∉ ch x) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hy
    have hlt := hpost_ord bfs.postOrder[j] bfs.postOrder[i] ((hch_mem _ _).mp hy)
    rw [nodup_idxOf_getElem bfs.postOrder hpost_nd j hj,
      nodup_idxOf_getElem bfs.postOrder hpost_nd i hi] at hlt
    omega
  let p1_0 : ClustP1State M :=
    { pendSize := fun _ ↦ 0, subEmitted := fun _ ↦ false, rootCluster := fun _ ↦ none,
      isBigRoot := fun _ ↦ false, numClusters := 0, steps := 0 }
  obtain ⟨-, hp1_u, hp1_lt, hp1_inj, hp1_surj, hp1_big, hp1_steps⟩ :=
    foldl_pass1_preserves bfs.parent ch z bfs.postOrder p1_0 hpost_nd hirr_ch hpw_post
      (fun u _ ↦ hch_len u) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
      (fun _ _ ↦ rfl) (fun _ h ↦ by dsimp only [p1_0] at h; omega) (fun _ _ ↦ rfl)
  set p1 := bfs.postOrder.foldl (clustPass1Step bfs.parent ch z) p1_0
  let topRoot := topRootAux bfs.parent p1.rootCluster bfs.postOrder hpost_ord hpost_mem
  let uncut := uncutSubtree bfs.parent ch p1.rootCluster bfs.postOrder hch_mem hpost_ord
  have hp1_card_aux : ∀ k : ℕ, ∀ u : Fin M, bfs.postOrder.idxOf u = k →
      (p1.rootCluster u = none → p1.pendSize u = (uncut u).card ∧ (uncut u).card < z) ∧
      (p1.rootCluster u ≠ none → p1.pendSize u = 0 ∧ (uncut u).card ≤ 3 * z) ∧
      (p1.isBigRoot u = true → z ≤ (uncut u).card) := by
    intro k
    refine Nat.strongRecOn k fun k ih u hidx ↦ ?_
    have hch_ih : ∀ c ∈ ch u,
        (p1.rootCluster c = none → p1.pendSize c = (uncut c).card ∧ (uncut c).card < z) ∧
        (p1.rootCluster c ≠ none → p1.pendSize c = 0 ∧ (uncut c).card ≤ 3 * z) := by
      intro c hc
      have hlt : bfs.postOrder.idxOf c < k := hidx ▸ hpost_ord c u ((hch_mem u c).mp hc)
      exact ⟨(ih _ hlt c rfl).1, (ih _ hlt c rfl).2.1⟩
    have hmap_eq : (ch u).map p1.pendSize = (ch u).map (fun c ↦
        if p1.rootCluster c = none then (uncut c).card else 0) := by
      refine List.map_congr_left fun c hc ↦ ?_
      split_ifs with hrc
      · exact (hch_ih c hc).1 hrc |>.1
      · exact (hch_ih c hc).2 hrc |>.1
    have hsz_eq : 1 + ((ch u).map p1.pendSize).sum = (uncut u).card := by
      rw [hmap_eq, ← uncutSubtree_card (hch_nd := hch_nd) hpost_mem u]
    have hsz_le_3z : (uncut u).card ≤ 3 * z := by
      rw [← hsz_eq]
      have hsum_le : ((ch u).map p1.pendSize).sum ≤ (ch u).length * (z - 1) := by
        have hpt : ∀ x ∈ (ch u).map p1.pendSize, x ≤ z - 1 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          by_cases hrc : p1.rootCluster c = none
          · have := (hch_ih c hc).1 hrc; omega
          · have := (hch_ih c hc).2 hrc; omega
        have := List.sum_le_length_nsmul ((ch u).map p1.pendSize) (z - 1) hpt
        simpa [List.length_map] using this
      have hdeg_u := hch_len u
      have hmul : (ch u).length * (z - 1) ≤ 3 * (z - 1) := Nat.mul_le_mul_right _ hdeg_u
      omega
    obtain ⟨hge, hrem, hpass⟩ := hp1_u u (hpost_mem u)
    rw [hsz_eq] at hge hrem hpass
    by_cases hzle : z ≤ (uncut u).card
    · obtain ⟨hp0, -, hrcne, _⟩ := hge hzle
      exact ⟨fun h ↦ absurd h hrcne, fun _ ↦ ⟨hp0, hsz_le_3z⟩, fun _ ↦ hzle⟩
    · have hltz : (uncut u).card < z := by omega
      by_cases hcond : (bfs.parent u).isNone = true ∧ (ch u).any p1.subEmitted = true
      · obtain ⟨hp0, -, hrcne, hbigf⟩ := hrem hltz hcond.1 hcond.2
        exact ⟨fun h ↦ absurd h hrcne, fun _ ↦ ⟨hp0, hsz_le_3z⟩,
          fun h ↦ by rw [hbigf] at h; cases h⟩
      · have hnot : (bfs.parent u).isNone = false ∨ (ch u).any p1.subEmitted = false := by
          cases h1 : (bfs.parent u).isNone
          · exact Or.inl rfl
          · cases h2 : (ch u).any p1.subEmitted
            · exact Or.inr rfl
            · exact absurd ⟨h1, h2⟩ hcond
        obtain ⟨hpsz, -, hrcn, hbigf⟩ := hpass hltz hnot
        exact ⟨fun _ ↦ ⟨hpsz, hltz⟩, fun h ↦ absurd hrcn h,
          fun h ↦ by rw [hbigf] at h; cases h⟩
  have hp1_card := fun u ↦ hp1_card_aux (bfs.postOrder.idxOf u) u rfl
  have hsubE_big_aux : ∀ k : ℕ, ∀ u : Fin M, bfs.postOrder.idxOf u = k →
      p1.subEmitted u = true →
      ∃ w : Fin M, bfs.comp w = bfs.comp u ∧ p1.isBigRoot w = true := by
    intro k
    refine Nat.strongRecOn k fun k ih u hidx hse ↦ ?_
    obtain ⟨hge, _, hpass⟩ := hp1_u u (hpost_mem u)
    by_cases hzle : z ≤ 1 + ((ch u).map p1.pendSize).sum
    · exact ⟨u, rfl, (hge hzle).2.2.2⟩
    · have hltz : 1 + ((ch u).map p1.pendSize).sum < z := by omega
      have hany : (ch u).any p1.subEmitted = true := by
        cases h : (ch u).any p1.subEmitted
        · have := (hpass hltz (Or.inr h)).2.1; rw [h] at this; rw [this] at hse; cases hse
        · rfl
      obtain ⟨c, hc, hsec⟩ := List.any_eq_true.mp hany
      have hlt : bfs.postOrder.idxOf c < k := hidx ▸ hpost_ord c u ((hch_mem u c).mp hc)
      obtain ⟨w, hcw, hbw⟩ := ih _ hlt c rfl hsec
      exact ⟨w, hcw.trans (hpsome c u ((hch_mem u c).mp hc)).2, hbw⟩
  have hsubE_big := fun u ↦ hsubE_big_aux (bfs.postOrder.idxOf u) u rfl
  have hsubE_up : ∀ u p : Fin M, bfs.parent u = some p → p1.subEmitted u = true →
      p1.subEmitted p = true := by
    intro u p hup hse
    have hu_in : u ∈ ch p := (hch_mem p u).mpr hup
    have hany : (ch p).any p1.subEmitted = true := List.any_eq_true.mpr ⟨u, hu_in, hse⟩
    obtain ⟨hge, hrem, hpass⟩ := hp1_u p (hpost_mem p)
    by_cases hzle : z ≤ 1 + ((ch p).map p1.pendSize).sum
    · exact (hge hzle).2.1
    · cases hpn : (bfs.parent p).isNone
      · rw [(hpass (by omega) (Or.inl hpn)).2.1, hany]
      · exact (hrem (by omega) hpn hany).2.1
  have hsubE_root_aux : ∀ k : ℕ, ∀ u : Fin M,
      bfs.postOrder.length - bfs.postOrder.idxOf u = k →
      p1.subEmitted u = true → p1.subEmitted (bfs.comp u) = true := by
    intro k
    refine Nat.strongRecOn k fun k ih u hidx hse ↦ ?_
    cases hp : bfs.parent u with
    | none => rw [hnone_comp u hp]; exact hse
    | some p =>
      have hlt : bfs.postOrder.length - bfs.postOrder.idxOf p < k := by
        have h1 := hpost_ord u p hp
        have h2 := List.idxOf_lt_length_iff.mpr (hpost_mem p)
        omega
      rw [(hpsome u p hp).2]
      exact ih _ hlt p rfl (hsubE_up u p hp hse)
  have hsubE_root := fun u ↦ hsubE_root_aux _ u rfl
  have hrc_subE : ∀ u : Fin M, p1.rootCluster u ≠ none → p1.subEmitted u = true := by
    intro u hrc
    obtain ⟨hge, hrem, hpass⟩ := hp1_u u (hpost_mem u)
    by_cases hzle : z ≤ 1 + ((ch u).map p1.pendSize).sum
    · exact (hge hzle).2.1
    · cases h1 : (bfs.parent u).isNone
      · exact absurd (hpass (by omega) (Or.inl h1)).2.2.1 hrc
      · cases h2 : (ch u).any p1.subEmitted
        · exact absurd (hpass (by omega) (Or.inr h2)).2.2.1 hrc
        · exact (hrem (by omega) h1 h2).2.1
  have hrem_root : ∀ u : Fin M, p1.rootCluster u ≠ none → p1.isBigRoot u = false →
      bfs.parent u = none := by
    intro u hrc hnb
    obtain ⟨hge, hrem, hpass⟩ := hp1_u u (hpost_mem u)
    by_cases hzle : z ≤ 1 + ((ch u).map p1.pendSize).sum
    · rw [(hge hzle).2.2.2] at hnb; cases hnb
    · cases h1 : (bfs.parent u).isNone
      · exact absurd (hpass (by omega) (Or.inl h1)).2.2.1 hrc
      · exact Option.isNone_iff_eq_none.mp h1
  -- Bound `p1.numClusters < 2 * B`
  have hnum_lt : p1.numClusters < 2 * B := by
    let S_all := Finset.univ.filter (fun u : Fin M ↦ p1.rootCluster u ≠ none)
    let S_big := Finset.univ.filter (fun u : Fin M ↦ p1.isBigRoot u = true)
    let S_rem := Finset.univ.filter
      (fun u : Fin M ↦ p1.rootCluster u ≠ none ∧ p1.isBigRoot u = false)
    have hS_eq : p1.numClusters = S_all.card := by
      have hbij : (Finset.range p1.numClusters).card = S_all.card := by
        refine Finset.card_bij (fun c hc ↦ Classical.choose (hp1_surj c (Finset.mem_range.mp hc)))
          ?_ ?_ ?_
        · intro c hc
          have hr := Classical.choose_spec (hp1_surj c (Finset.mem_range.mp hc))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := Classical.choose_spec (hp1_surj c₁ (Finset.mem_range.mp hc₁))
          have h2 := Classical.choose_spec (hp1_surj c₂ (Finset.mem_range.mp hc₂))
          rw [heq, h2] at h1; exact Option.some.inj h1.symm
        · intro r hr
          have hne := (Finset.mem_filter.mp hr).2
          cases hrc : p1.rootCluster r with
          | none => exact absurd hrc hne
          | some c =>
            refine ⟨c, Finset.mem_range.mpr (hp1_lt r c hrc), ?_⟩
            exact hp1_inj _ r c (Classical.choose_spec (hp1_surj c (hp1_lt r c hrc))) hrc
      rw [Finset.card_range] at hbij
      exact hbij
    have hS_split : S_all.card = S_big.card + S_rem.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [S_all, S_big, S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hne
          cases hb : p1.isBigRoot u
          · exact Or.inr ⟨hne, rfl⟩
          · exact Or.inl rfl
        · rintro (hb | ⟨hne, _⟩)
          · intro h0; rw [hp1_big u h0] at hb; cases hb
          · exact hne
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2.2
        rw [h1] at h2; cases h2
    have hbig_lt : S_big.card < B := by
      have hdisj : (S_big : Set (Fin M)).PairwiseDisjoint uncut := by
        intro r₁ hr₁ r₂ hr₂ hne
        change Disjoint (uncut r₁) (uncut r₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        have hne1 : p1.rootCluster r₁ ≠ none := fun h ↦ by
          have := hp1_big r₁ h; rw [(Finset.mem_filter.mp hr₁).2] at this; cases this
        have hne2 : p1.rootCluster r₂ ≠ none := fun h ↦ by
          have := hp1_big r₂ h; rw [(Finset.mem_filter.mp hr₂).2] at this; cases this
        have h1 := uncutSubtree_disjoint hpost_mem r₁ v hv₁ (Or.inl hne1)
        have h2 := uncutSubtree_disjoint hpost_mem r₂ v hv₂ (Or.inl hne2)
        exact hne (h1.symm.trans h2)
      have hsum_le : S_big.card * z ≤ M := by
        calc S_big.card * z
            = S_big.sum (fun _ ↦ z) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ S_big.sum (fun r ↦ (uncut r).card) := Finset.sum_le_sum fun r hr ↦
              (hp1_card r).2.2 (Finset.mem_filter.mp hr).2
          _ = (S_big.biUnion uncut).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = M := Fintype.card_fin M
      nlinarith
    have hrem_le : S_rem.card ≤ S_big.card := by
      have hsub : S_rem ⊆ S_big.image bfs.comp := by
        intro r hr
        obtain ⟨hne, hnb⟩ := (Finset.mem_filter.mp hr).2
        have hse := hrc_subE r hne
        obtain ⟨w, hcw, hbw⟩ := hsubE_big r hse
        have hpr := hrem_root r hne hnb
        rw [hnone_comp r hpr] at hcw
        exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw⟩, hcw⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    omega
  -- Pass 2 on `bfs.postOrder.reverse`
  have hrev_nd : bfs.postOrder.reverse.Nodup := List.nodup_reverse.mpr hpost_nd
  have hrev_pw : bfs.postOrder.reverse.Pairwise (fun x y ↦ bfs.parent x ≠ some y) := by
    rw [List.pairwise_reverse]
    refine List.Pairwise.imp ?_ hpw_post
    intro x y h hpar
    exact h ((hch_mem x y).mpr hpar)
  have hirr_par : ∀ x : Fin M, bfs.parent x ≠ some x := fun x hx ↦ by
    have := hpost_ord x x hx; omega
  let p2_0 : ClustP2State M :=
    { clusterOf := fun _ ↦ none, clusterVerts := fun _ ↦ [], clusterEdges := fun _ ↦ [],
      dormantVerts := fun _ ↦ [], dormantEdges := fun _ ↦ [], steps := 0 }
  have hmem_rev : ∀ x : Fin M, x ∈ bfs.postOrder.reverse :=
    fun x ↦ List.mem_reverse.mpr (hpost_mem x)
  have hinv2_0 : Pass2Inv bfs.parent p1.rootCluster topRoot bfs.postOrder.reverse p2_0 :=
    ⟨(fun x hx ↦ absurd (hmem_rev x) hx), (fun _ _ ↦ by simp [p2_0, hmem_rev]),
      (fun _ ↦ List.nodup_nil), (fun _ _ h ↦ by cases h), (fun _ ↦ Nat.zero_le _),
      (fun _ x hx ↦ absurd (hmem_rev x) hx), (fun _ _ ↦ by simp [p2_0, hmem_rev]),
      (fun _ ↦ List.nodup_nil), (fun _ _ h ↦ by cases h), (fun _ ↦ Nat.zero_le _),
      (fun _ x hx ↦ absurd (hmem_rev x) hx)⟩
  obtain ⟨hp2_inv, hp2_steps⟩ :=
    foldl_pass2_preserves bfs.parent bfs.comp p1.rootCluster bfs.postOrder hpost_ord hpost_mem
      (fun x p hp ↦ (hpsome x p hp).2) hnone_comp bfs.postOrder.reverse p2_0
      hrev_nd hrev_pw hirr_par hinv2_0
  set p2 := bfs.postOrder.reverse.foldl (clustPass2Step bfs.parent bfs.comp p1.rootCluster) p2_0
  have hco : ∀ x, p2.clusterOf x = p1.rootCluster (topRoot x) :=
    fun x ↦ hp2_inv.co x List.not_mem_nil
  have hcv : ∀ c x, x ∈ p2.clusterVerts c ↔ p1.rootCluster (topRoot x) = some c := fun c x ↦ by
    simpa only [List.not_mem_nil, not_false_eq_true, true_and] using hp2_inv.cv c x
  have hcv_nd := hp2_inv.cv_nd
  have hce : ∀ c e, e ∈ p2.clusterEdges c →
      bfs.parent e.2 = some e.1 ∧ p1.rootCluster (topRoot e.1) = some c ∧
      p1.rootCluster (topRoot e.2) = some c :=
    fun c e he ↦ ⟨(hp2_inv.ce c e he).1, (hp2_inv.ce c e he).2.2.2.1, (hp2_inv.ce c e he).2.2.2.2⟩
  have hce_len := hp2_inv.ce_len
  have hcc : ∀ c x, p1.rootCluster (topRoot x) = some c →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ p2.clusterEdges c) x (topRoot x) :=
    fun c x hx ↦ hp2_inv.cc c x List.not_mem_nil hx
  have hdv : ∀ r x, x ∈ p2.dormantVerts r ↔ p1.rootCluster (topRoot x) = none ∧ topRoot x = r :=
    fun r x ↦ by
      simpa only [List.not_mem_nil, not_false_eq_true, true_and] using hp2_inv.dv r x
  have hdv_nd := hp2_inv.dv_nd
  have hde : ∀ r e, e ∈ p2.dormantEdges r →
      bfs.parent e.2 = some e.1 ∧ p1.rootCluster (topRoot e.1) = none ∧ topRoot e.1 = r ∧
      p1.rootCluster (topRoot e.2) = none ∧ topRoot e.2 = r :=
    fun r e he ↦ ⟨(hp2_inv.de r e he).1, (hp2_inv.de r e he).2.2.2.1,
      (hp2_inv.de r e he).2.2.2.2.1, (hp2_inv.de r e he).2.2.2.2.2.1,
      (hp2_inv.de r e he).2.2.2.2.2.2⟩
  have hde_len := hp2_inv.de_len
  have hdc : ∀ r x, p1.rootCluster (topRoot x) = none → topRoot x = r →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ p2.dormantEdges r) x r :=
    fun r x h1 h2 ↦ hp2_inv.dc r x List.not_mem_nil h1 h2
  have hdorm_top : ∀ v : Fin M, p1.rootCluster (topRoot v) = none → topRoot v = bfs.comp v := by
    intro v hnone
    have hpr : bfs.parent (topRoot v) = none := by
      rcases topRootAux_stop hpost_mem v with h | h
      · exact absurd hnone h
      · exact h
    rw [← topRootAux_comp (hord := hpost_ord) hpost_mem (fun x p hp ↦ (hpsome x p hp).2) v,
      hnone_comp _ hpr]
  have hdorm_iso : ∀ a b : Fin M, b ∈ adj a →
      (p1.rootCluster (topRoot a) = none ↔ p1.rootCluster (topRoot b) = none) ∧
      (p1.rootCluster (topRoot a) = none → bfs.comp a = bfs.comp b) := by
    have hcomp_eq : ∀ a b, b ∈ adj a → bfs.comp a = bfs.comp b :=
      fun a b hab ↦ (hcomp_adj a b).mpr (.rel a b hab)
    have hcomp_none : ∀ x y : Fin M, bfs.comp x = bfs.comp y →
        p1.rootCluster (topRoot x) = none → p1.rootCluster (topRoot y) = none := by
      intro x y hxy hnx
      have htx := hdorm_top x hnx
      have hroot_none : p1.rootCluster (bfs.comp x) = none := htx ▸ hnx
      have hroot_subf : p1.subEmitted (bfs.comp x) = false := by
        cases htrue : p1.subEmitted (bfs.comp x)
        · rfl
        · exfalso
          obtain ⟨hge, hrem, hpass⟩ := hp1_u (bfs.comp x) (hpost_mem _)
          have hpar_r : bfs.parent (bfs.comp x) = none := by
            rw [← htx]
            exact (topRootAux_stop hpost_mem x).elim (fun h ↦ absurd hnx h) id
          by_cases hzle : z ≤ 1 + ((ch (bfs.comp x)).map p1.pendSize).sum
          · exact (hge hzle).2.2.1 hroot_none
          · cases haf : (ch (bfs.comp x)).any p1.subEmitted
            · have := (hpass (by omega) (Or.inr haf)).2.1
              rw [haf] at this; rw [this] at htrue; cases htrue
            · exact (hrem (by omega) (Option.isNone_iff_eq_none.mpr hpar_r) haf).2.2.1 hroot_none
      by_contra hny
      have hse_ty := hrc_subE (topRoot y) hny
      have hse_cy := hsubE_root (topRoot y) hse_ty
      rw [topRootAux_comp hpost_mem (fun u p hp ↦ (hpsome u p hp).2) y, ← hxy, hroot_subf] at hse_cy
      cases hse_cy
    intro a b hab
    have hcab := hcomp_eq a b hab
    exact ⟨⟨hcomp_none a b hcab, hcomp_none b a hcab.symm⟩, fun _ ↦ hcab⟩
  have hcv_len_le : ∀ c : ℕ, (p2.clusterVerts c).length ≤ 3 * z := by
    intro c
    by_cases hlt : c < p1.numClusters
    · obtain ⟨r, hr⟩ := hp1_surj c hlt
      have hsub : (p2.clusterVerts c).toFinset ⊆ uncut r := by
        intro v hv
        rw [List.mem_toFinset, hcv c v] at hv
        have htr : topRoot v = r := hp1_inj (topRoot v) r c hv hr
        exact mem_uncutSubtree_of_topRoot hpost_mem r v htr
      calc (p2.clusterVerts c).length
          = (p2.clusterVerts c).toFinset.card := (List.toFinset_card_of_nodup (hcv_nd c)).symm
        _ ≤ (uncut r).card := Finset.card_le_card hsub
        _ ≤ 3 * z := (hp1_card r).2.1 (by simp [hr]) |>.2
    · have hempty : p2.clusterVerts c = [] := by
        cases hl : p2.clusterVerts c with
        | nil => rfl
        | cons v _ =>
          exfalso
          have := (hcv c v).mp (by rw [hl]; exact List.mem_cons_self)
          exact hlt (hp1_lt _ c this)
      rw [hempty]; exact Nat.zero_le _
  have hdv_len_lt : ∀ r : Fin M, (p2.dormantVerts r).length < z := by
    intro r
    by_cases hrc : p1.rootCluster r = none
    · have hsub : (p2.dormantVerts r).toFinset ⊆ uncut r := by
        intro v hv
        rw [List.mem_toFinset, hdv r v] at hv
        exact mem_uncutSubtree_of_topRoot hpost_mem r v hv.2
      calc (p2.dormantVerts r).length
          = (p2.dormantVerts r).toFinset.card := (List.toFinset_card_of_nodup (hdv_nd r)).symm
        _ ≤ (uncut r).card := Finset.card_le_card hsub
        _ < z := (hp1_card r).1 hrc |>.2
    · have hempty : p2.dormantVerts r = [] := by
        cases hl : p2.dormantVerts r with
        | nil => rfl
        | cons v _ =>
          exfalso
          obtain ⟨h1, h2⟩ := (hdv r v).mp (by rw [hl]; exact List.mem_cons_self)
          rw [h2] at h1; exact hrc h1
      rw [hempty, List.length_nil]; omega
  refine ⟨hnum_lt, fun v c hvc ↦ hp1_lt _ c (hco v ▸ hvc), fun c v ↦ by rw [hco v]; exact hcv c v,
    hcv_nd, hcv_len_le, ?_, fun c ↦ le_trans (hce_len c) (hcv_len_le c), ?_, ?_, hdv_nd,
    hdv_len_lt, ?_, fun r ↦ lt_of_le_of_lt (hde_len r) (hdv_len_lt r), ?_, ?_, ?_⟩
  · intro c e he
    obtain ⟨hpe, h1, h2⟩ := hce c e he
    exact ⟨hfsub e (hpsome e.2 e.1 hpe).1, (hco e.1).trans h1, (hco e.2).trans h2⟩
  · intro c u v hu hv
    have hcu := (hcv c u).mp hu
    have hcv' := (hcv c v).mp hv
    have htop_eq : topRoot u = topRoot v := hp1_inj _ _ c hcu hcv'
    exact .trans _ _ _ (hcc c u hcu) (htop_eq ▸ .symm _ _ (hcc c v hcv'))
  · intro r v
    rw [hdv r v, hco v]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hdorm_top v h1).symm.trans h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hdorm_top v h1).trans h2⟩
  · intro r e he
    obtain ⟨hpe, h1, h2, h3, h4⟩ := hde r e he
    exact ⟨hfsub e (hpsome e.2 e.1 hpe).1, (hco e.1).trans h1, (hdorm_top e.1 h1).symm.trans h2,
      (hco e.2).trans h3, (hdorm_top e.2 h3).symm.trans h4⟩
  · intro r u v hu hv
    obtain ⟨hu1, hu2⟩ := (hdv r u).mp hu
    obtain ⟨hv1, hv2⟩ := (hdv r v).mp hv
    exact .trans _ _ _ (hdc r u hu1 hu2) (.symm _ _ (hdc r v hv1 hv2))
  · intro a b hab; rw [hco a, hco b]; exact hdorm_iso a b hab
  · have hsum_deg : (Finset.univ.sum fun v : Fin M ↦ (adj v).length) ≤ 3 * M :=
      le_trans (Finset.sum_le_sum fun v _ ↦ hdeg v)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm])
    have hpost_len : bfs.postOrder.length = M := by
      rw [← List.toFinset_card_of_nodup hpost_nd, show bfs.postOrder.toFinset = Finset.univ by
        ext x; simp [hpost_mem x], Finset.card_univ, Fintype.card_fin]
    have hrev_len : bfs.postOrder.reverse.length = M := by rw [List.length_reverse, hpost_len]
    have hch_steps : (buildChildren bfs.parent).2 = M := rfl
    have hp1_0s : p1_0.steps = 0 := rfl
    have hp2_0s : p2_0.steps = 0 := rfl
    change bfs.steps + (buildChildren bfs.parent).2 + p1.steps + p2.steps ≤ 11 * M; omega

end

end Papers.arxiv_2602_23401
