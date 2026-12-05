module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, John Iacono, Eva
   Rotenberg, Daniel Rutschmann, "Near-Optimal Working-Set Heaps and Dijkstra on Pointer
   Machines", arXiv:2604.24134, https://arxiv.org/abs/2604.24134. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24134.BufferedFibCut

/-!
# Buffered Fibonacci Heap: Zipper Helpers and Cascading Cuts

Proves the pure tree/zipper permutation and key-update lemmas (including `drop_head?_eq_none_of_ge`)
together with `wp_fibCascadeLoop`, verifying the cascading-cut `while` loop of `fibDecreaseKeyCode`
by induction on the zipper ancestor list `rest`.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine
open FibPM

section FibCascade

variable {α : Type} [LinearOrder α]

/-! ### Pure tree/zipper helpers for `DecreaseKey` and cascading cuts -/

omit [LinearOrder α] in
theorem list_sum_map_perm {β : Type} (f : β → ℕ) {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    (l₁.map f).sum = (l₂.map f).sum :=
  (h.map f).sum_eq

omit [LinearOrder α] in
theorem list_mem_le_sum {β : Type} (f : β → ℕ) :
    ∀ {l : List β} {a : β}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => by cases h
  | x :: l, a, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have ih := list_mem_le_sum f h'; omega

omit [LinearOrder α] in
theorem eq_of_mem_nodup_map_fst :
    ∀ {xs : List (ℕ × α)} {a : ℕ} {k₁ k₂ : α},
      (xs.map Prod.fst).Nodup → (a, k₁) ∈ xs → (a, k₂) ∈ xs → k₁ = k₂
  | [], _, _, _, _, h, _ => by cases h
  | (b, v) :: xs, a, k₁, k₂, hnd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | h1'
    · rcases h2 with ⟨_, rfl⟩ | h2'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨(a, k₂), h2', rfl⟩) hnd.1
    · rcases h2 with ⟨rfl, rfl⟩ | h2'
      · exact absurd (List.mem_map.mpr ⟨(a, k₁), h1', rfl⟩) hnd.1
      · exact eq_of_mem_nodup_map_fst hnd.2 h1' h2'

omit [LinearOrder α] in
theorem fibValid_drop_frame_root {f : FibFrame α} {t : FibTree α}
    (h : (f.plug t).FibValid) :
    (FibTree.node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)).FibValid := by
  rw [FibFrame.plug_eq_node, FibTree.fibValid_node_iff] at h
  rw [FibTree.fibValid_node_iff]
  refine ⟨FibTree.fibValid_erase_child h.1, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hl | hr
  · exact h.2 c (List.mem_append_left _ hl)
  · exact h.2 c (List.mem_append_right _ (List.mem_cons_of_mem t hr))

theorem heapOrdered_drop_frame {rest : List (FibFrame α)} {f : FibFrame α}
    {t : FibTree α} {m' : Bool} (h : (FibCtx.plug (f :: rest) t).HeapOrdered) :
    (FibCtx.plug rest (.node f.addr f.key m' (f.leftSibs ++ f.rightSibs))).HeapOrdered := by
  have hf : (f.plug t).HeapOrdered := heapOrdered_plug_extract rest h
  refine FibCtx.plug_heapOrdered_replace rest h ?_ le_rfl
  rw [FibFrame.plug_eq_node, FibTree.heapOrdered_node_iff] at hf
  rw [FibTree.heapOrdered_node_iff]
  intro c hc
  rcases List.mem_append.mp hc with hl | hr
  · exact hf c (List.mem_append_left _ hl)
  · exact hf c (List.mem_append_right _ (List.mem_cons_of_mem t hr))

theorem heapOrdered_setRootKey_le {t : FibTree α} {k' : α}
    (h : t.HeapOrdered) (hle : k' ≤ t.rootKey) : (t.setRootKey k').HeapOrdered := by
  cases t with
  | node a k m cs =>
    rw [FibTree.setRootKey_node, FibTree.heapOrdered_node_iff]
    rw [FibTree.heapOrdered_node_iff] at h
    intro c hc
    obtain ⟨hkc, hcho⟩ := h c hc
    exact ⟨le_trans hle hkc, hcho⟩

theorem plug_heapOrdered_dec_ge {rest : List (FibFrame α)} {f : FibFrame α}
    {sub : FibTree α} {k' : α}
    (hho : (FibCtx.plug (f :: rest) sub).HeapOrdered)
    (hle : k' ≤ sub.rootKey) (hfle : f.key ≤ k') :
    (FibCtx.plug (f :: rest) (sub.setRootKey k')).HeapOrdered := by
  have hf : (f.plug sub).HeapOrdered := heapOrdered_plug_extract rest hho
  have hsub : sub.HeapOrdered := heapOrdered_plug_extract (f :: rest) hho
  refine FibCtx.plug_heapOrdered_replace rest hho ?_ le_rfl
  rw [FibFrame.plug_eq_node, FibTree.heapOrdered_node_iff] at hf ⊢
  intro c hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hl | rfl | hr
  · exact hf c (by simp [hl])
  · refine ⟨?_, heapOrdered_setRootKey_le hsub hle⟩
    cases sub; exact hfle
  · exact hf c (by simp [hr])

omit [LinearOrder α] in
theorem fibValid_setRootKey {t : FibTree α} {k' : α} (h : t.FibValid) :
    (t.setRootKey k').FibValid := by
  cases t with
  | node a k m cs =>
    rw [FibTree.setRootKey_node, FibTree.fibValid_node_iff]
    rw [FibTree.fibValid_node_iff] at h
    exact h

omit [LinearOrder α] in
theorem plug_fibValid_setRootKey :
    ∀ (ctx : List (FibFrame α)) {t : FibTree α} (k' : α),
      (FibCtx.plug ctx t).FibValid → (FibCtx.plug ctx (t.setRootKey k')).FibValid
  | [], _, k', h => fibValid_setRootKey h
  | f :: rest, t, k', h => by
    have h1 : ∀ (ctx' : List (FibFrame α)) (u v : FibTree α),
        (FibCtx.plug ctx' u).FibValid →
        v.FibValid → u.isMarked = v.isMarked → u.degree = v.degree →
        (FibCtx.plug ctx' v).FibValid := by
      intro ctx'
      induction ctx' with
      | nil => intro _ _ _ hv _ _; exact hv
      | cons fr frs ih =>
        intro u v hfr hv hm hd
        refine ih (fr.plug u) (fr.plug v) hfr ?_ rfl
          (by simp [FibFrame.plug_eq_node, FibTree.degree_node])
        have hfrv := fibValid_plug_extract frs hfr
        rw [FibFrame.plug_eq_node, FibTree.fibValid_node_iff] at hfrv ⊢
        refine ⟨?_, ?_⟩
        · intro j hj
          have hj' : j < (fr.leftSibs ++ u :: fr.rightSibs).reverse.length := by simpa using hj
          have hord := hfrv.1 j hj'
          simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at hord ⊢
          by_cases h1 : j < fr.rightSibs.reverse.length
          · rw [List.getElem_append_left h1] at hord ⊢; exact hord
          · rw [List.getElem_append_right (by omega)] at hord ⊢
            simp only [List.singleton_append] at hord ⊢
            by_cases h0 : j = fr.rightSibs.reverse.length
            · have hz : j - fr.rightSibs.reverse.length = 0 := by omega
              simp only [hz, List.getElem_cons_zero] at hord ⊢
              rw [← hm, ← hd]; exact hord
            · set m := j - fr.rightSibs.reverse.length - 1
              have hk : j - fr.rightSibs.reverse.length = m + 1 := by omega
              simp only [hk, List.getElem_cons_succ] at hord ⊢; exact hord
        · intro c hc
          simp only [List.mem_append, List.mem_cons] at hc
          rcases hc with hl | rfl | hr
          · exact hfrv.2 c (by simp [hl])
          · exact hv
          · exact hfrv.2 c (by simp [hr])
    have ht_val : t.FibValid := fibValid_plug_extract (f :: rest) h
    refine h1 (f :: rest) t (t.setRootKey k') h (fibValid_setRootKey ht_val) ?_ ?_
    · cases t; rfl
    · cases t; rfl

omit [LinearOrder α] in
theorem addrs_setRootKey (t : FibTree α) (k' : α) : (t.setRootKey k').addrs = t.addrs := by
  cases t with
  | node a k m cs => rw [FibTree.setRootKey_node, FibTree.addrs_node, FibTree.addrs_node]

omit [LinearOrder α] in
theorem size_setRootKey (t : FibTree α) (k' : α) : (t.setRootKey k').size = t.size := by
  cases t with
  | node a k m cs => rw [FibTree.setRootKey_node, FibTree.size_node, FibTree.size_node]

omit [LinearOrder α] in
theorem numMarked_setRootKey (t : FibTree α) (k' : α) :
    (t.setRootKey k').numMarked = t.numMarked := by
  cases t with
  | node a k m cs => rw [FibTree.setRootKey_node, FibTree.numMarked_node, FibTree.numMarked_node]

omit [LinearOrder α] in
theorem entries_setRootKey_map {t : FibTree α} (hnd : t.addrs.Nodup) (k' : α) :
    (t.setRootKey k').entries =
      t.entries.map (fun p => if p.1 = t.rootAddr then (p.1, k') else p) := by
  cases t with
  | node a k m cs =>
    rw [FibTree.addrs_node] at hnd
    obtain ⟨ha_nch, _⟩ := List.nodup_cons.mp hnd
    rw [FibTree.setRootKey_node, FibTree.entries_node, FibTree.entries_node, List.map_cons]
    simp only [FibTree.rootAddr_node, ↓reduceIte]
    congr 1
    symm
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    have hne : p.1 ≠ a := fun h => by
      obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.mp hp
      have hp_addr : p.1 ∈ c.addrs := by
        rw [← FibTree.entries_map_fst]
        exact List.mem_map.mpr ⟨p, hpc, rfl⟩
      exact ha_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ hp_addr⟩)
    simp [hne]

omit [LinearOrder α] in
theorem map_update_id_of_not_mem {xs : List (ℕ × α)} {a : ℕ} {k' : α}
    (h : a ∉ xs.map Prod.fst) :
    xs.map (fun p => if p.1 = a then (p.1, k') else p) = xs := by
  refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
  have hne : p.1 ≠ a := fun heq => h (List.mem_map.mpr ⟨p, hp, heq⟩)
  simp [hne]

omit [LinearOrder α] in
theorem ctxEntries_map_fst : ∀ ctx : List (FibFrame α),
    (ctxEntries ctx).map Prod.fst = ctxAddrs ctx
  | [] => rfl
  | f :: rest => by
    simp only [ctxEntries_cons, ctxAddrs_cons, List.map_cons, List.map_append]
    congr 1
    rw [List.map_flatMap, List.map_flatMap, ctxEntries_map_fst rest]
    congr 1; congr 1
    · exact List.flatMap_congr fun c _ => c.entries_map_fst
    · exact List.flatMap_congr fun c _ => c.entries_map_fst

omit [LinearOrder α] in
theorem list_flatMap_entries_map_fst (ts : List (FibTree α)) :
    (ts.flatMap FibTree.entries).map Prod.fst = ts.flatMap FibTree.addrs := by
  rw [List.map_flatMap]
  exact List.flatMap_congr fun t _ => t.entries_map_fst

omit [LinearOrder α] in
theorem entries_update_perm {inCons : Bool} {c1 c2 n1 n2 : List (FibTree α)}
    {ctx : List (FibFrame α)} {sub : FibTree α} {k' : α}
    (hnd : (((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).2).flatMap FibTree.addrs).Nodup) :
    (((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx (sub.setRootKey k'))).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx (sub.setRootKey k'))).2).flatMap
        FibTree.entries).Perm
    ((((replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).1 ++
      (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).2).flatMap FibTree.entries).map
      (fun p => if p.1 = sub.rootAddr then (p.1, k') else p)) := by
  set other := c1 ++ c2 ++ n1 ++ n2
  have hp1 := perm_flatMap FibTree.entries
    (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug ctx (sub.setRootKey k')))
  have hp2 := perm_flatMap FibTree.entries
    (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug ctx sub))
  have hnd_all := (perm_flatMap FibTree.addrs
    (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug ctx sub))).nodup_iff.mp hnd
  rw [List.flatMap_cons, List.nodup_append] at hnd_all
  obtain ⟨hT_nd, _, hT_disj_oth⟩ := hnd_all
  have hT_nd' := (plug_addrs_perm ctx sub).nodup_iff.mp hT_nd
  rw [List.nodup_append] at hT_nd'
  obtain ⟨hsub_nd, _, hsub_disj_ctx⟩ := hT_nd'
  have hsub_nctx : sub.rootAddr ∉ (ctxEntries ctx).map Prod.fst := by
    rw [ctxEntries_map_fst]
    exact fun hm => hsub_disj_ctx _ sub.rootAddr_mem_addrs _ hm rfl
  have hsub_noth : sub.rootAddr ∉ (other.flatMap FibTree.entries).map Prod.fst := by
    rw [list_flatMap_entries_map_fst]
    exact fun hm => hT_disj_oth sub.rootAddr
      ((plug_addrs_perm ctx sub).mem_iff.mpr (List.mem_append_left _ sub.rootAddr_mem_addrs))
      sub.rootAddr hm rfl
  have hstep : ((FibCtx.plug ctx (sub.setRootKey k')).entries ++
      other.flatMap FibTree.entries).Perm
      (((FibCtx.plug ctx sub).entries ++ other.flatMap FibTree.entries).map
        (fun p => if p.1 = sub.rootAddr then (p.1, k') else p)) := by
    refine ((plug_entries_perm ctx (sub.setRootKey k')).append_right _).trans ?_
    rw [entries_setRootKey_map hsub_nd k']
    have hmap_ctx := (map_update_id_of_not_mem (k' := k') hsub_nctx).symm
    have hmap_oth := (map_update_id_of_not_mem (k' := k') hsub_noth).symm
    conv_lhs => rw [hmap_ctx, hmap_oth]
    rw [← List.map_append, ← List.map_append]
    exact ((plug_entries_perm ctx sub).symm.append_right _).map _
  refine (hp1.trans ?_).trans (hp2.symm.map _)
  rw [List.flatMap_cons, List.flatMap_cons]
  exact hstep

omit [LinearOrder α] in
theorem exists_forest_zipper {F : FibForest α} {x : ℕ} (hx : x ∈ F.allAddrs) :
    ∃ (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α)) (ctx : List (FibFrame α))
      (sub : FibTree α),
      sub.rootAddr = x ∧
      F.consTrees = (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).1 ∧
      F.newTrees = (replaceTree inCons c1 c2 n1 n2 (FibCtx.plug ctx sub)).2 := by
  rw [FibForest.allAddrs_eq_cons_append_new, List.mem_append, List.mem_flatMap,
    List.mem_flatMap] at hx
  rcases hx with ⟨T, hT, hxT⟩ | ⟨T, hT, hxT⟩
  · obtain ⟨c1, c2, hce⟩ := List.append_of_mem hT
    obtain ⟨ctx, sub, hrt, hpl⟩ := T.exists_zipper_of_mem hxT
    refine ⟨true, c1, c2, F.newTrees, [], ctx, sub, hrt, ?_, ?_⟩
    · simp [replaceTree_true, hce, hpl]
    · simp [replaceTree_true]
  · obtain ⟨n1, n2, hne⟩ := List.append_of_mem hT
    obtain ⟨ctx, sub, hrt, hpl⟩ := T.exists_zipper_of_mem hxT
    refine ⟨false, F.consTrees, [], n1, n2, ctx, sub, hrt, ?_, ?_⟩
    · simp [replaceTree_false]
    · simp [replaceTree_false, hne, hpl]

omit [LinearOrder α] in
theorem plug_root_isMarked_drop {rest : List (FibFrame α)} {f : FibFrame α}
    {t : FibTree α} (h : (FibCtx.plug (f :: rest) t).isMarked = false) :
    (FibCtx.plug rest (.node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs))).isMarked =
      false := by
  cases rest with
  | nil => exact h
  | cons g gs =>
    exact (plug_isMarked_eq (g :: gs)
      (.node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)) (f.plug t) rfl).trans h

omit [LinearOrder α] in
theorem cut_addrs_perm (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (f : FibFrame α) (rest : List (FibFrame α)) (t : FibTree α) :
    let f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
    let T' : FibTree α := FibCtx.plug rest f'
    let oldP := replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)
    let newP := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
    ((newP.1 ++ newP.2).flatMap FibTree.addrs).Perm
      ((oldP.1 ++ oldP.2).flatMap FibTree.addrs) := by
  dsimp only
  set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
  set T' : FibTree α := FibCtx.plug rest f'
  have h1 := perm_flatMap FibTree.addrs (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T')
  have h2 := perm_flatMap FibTree.addrs
    (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t))
  have hmid : (T' :: (c1 ++ c2 ++ (t.unmark :: n1) ++ n2)).Perm
      (T' :: t.unmark :: (c1 ++ c2 ++ n1 ++ n2)) := by
    refine List.Perm.cons T' ?_
    rw [List.append_assoc (c1 ++ c2) (t.unmark :: n1) n2, List.cons_append]
    have hm := List.perm_middle (l₁ := c1 ++ c2) (a := t.unmark) (l₂ := n1 ++ n2)
    simpa only [List.append_assoc] using hm
  have hT_split : (T'.addrs ++ t.unmark.addrs).Perm (FibCtx.plug (f :: rest) t).addrs := by
    rw [FibTree.addrs_unmark]
    refine ((plug_addrs_perm rest f').append_right t.addrs).trans ?_
    refine (List.perm_append_comm.trans ?_).trans (plug_addrs_perm (f :: rest) t).symm
    have hf'_a : f'.addrs =
        f.addr :: (f.leftSibs.flatMap FibTree.addrs ++ f.rightSibs.flatMap FibTree.addrs) := by
      rw [FibTree.addrs_node, List.flatMap_append]
    rw [hf'_a]
    simp only [ctxAddrs_cons, List.cons_append]
    exact List.Perm.refl _
  refine (h1.trans (perm_flatMap FibTree.addrs hmid)).trans ?_
  rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
  exact ((hT_split.append_right _).trans (by rw [← List.flatMap_cons]; exact h2.symm))

omit [LinearOrder α] in
theorem cut_entries_perm (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (f : FibFrame α) (rest : List (FibFrame α)) (t : FibTree α) :
    let f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
    let T' : FibTree α := FibCtx.plug rest f'
    let oldP := replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)
    let newP := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
    ((newP.1 ++ newP.2).flatMap FibTree.entries).Perm
      ((oldP.1 ++ oldP.2).flatMap FibTree.entries) := by
  dsimp only
  set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
  set T' : FibTree α := FibCtx.plug rest f'
  have h1 := perm_flatMap FibTree.entries
    (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T')
  have h2 := perm_flatMap FibTree.entries
    (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t))
  have hmid : (T' :: (c1 ++ c2 ++ (t.unmark :: n1) ++ n2)).Perm
      (T' :: t.unmark :: (c1 ++ c2 ++ n1 ++ n2)) := by
    refine List.Perm.cons T' ?_
    rw [List.append_assoc (c1 ++ c2) (t.unmark :: n1) n2, List.cons_append]
    have hm := List.perm_middle (l₁ := c1 ++ c2) (a := t.unmark) (l₂ := n1 ++ n2)
    simpa only [List.append_assoc] using hm
  have hT_split : (T'.entries ++ t.unmark.entries).Perm (FibCtx.plug (f :: rest) t).entries := by
    rw [FibTree.entries_unmark]
    refine ((plug_entries_perm rest f').append_right t.entries).trans ?_
    refine (List.perm_append_comm.trans ?_).trans (plug_entries_perm (f :: rest) t).symm
    have hf'_e : f'.entries = (f.addr, f.key) ::
        (f.leftSibs.flatMap FibTree.entries ++ f.rightSibs.flatMap FibTree.entries) := by
      rw [FibTree.entries_node, List.flatMap_append]
    rw [hf'_e]
    simp only [ctxEntries_cons, List.cons_append]
    exact List.Perm.refl _
  refine (h1.trans (perm_flatMap FibTree.entries hmid)).trans ?_
  rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
  exact ((hT_split.append_right _).trans (by rw [← List.flatMap_cons]; exact h2.symm))

omit [LinearOrder α] in
theorem cut_size_eq (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (f : FibFrame α) (rest : List (FibFrame α)) (t : FibTree α) :
    let f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
    let T' : FibTree α := FibCtx.plug rest f'
    let oldP := replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)
    let newP := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
    ((newP.1 ++ newP.2).map FibTree.size).sum =
      ((oldP.1 ++ oldP.2).map FibTree.size).sum := by
  dsimp only
  set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
  set T' : FibTree α := FibCtx.plug rest f'
  rw [list_sum_map_perm FibTree.size (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T'),
    list_sum_map_perm FibTree.size
      (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t))]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, FibTree.size_unmark]
  rw [plug_size rest f', plug_size (f :: rest) t]
  have hf'_s : f'.size = 1 + (f.leftSibs.map FibTree.size).sum +
      (f.rightSibs.map FibTree.size).sum := by
    rw [FibTree.size_node, List.map_append, List.sum_append]; omega
  simp only [ctxSize_cons] at *
  omega

omit [LinearOrder α] in
theorem cut_numMarked_eq (inCons : Bool) (c1 c2 n1 n2 : List (FibTree α))
    (f : FibFrame α) (rest : List (FibFrame α)) (t : FibTree α) :
    let f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
    let T' : FibTree α := FibCtx.plug rest f'
    let oldP := replaceTree inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t)
    let newP := replaceTree inCons c1 c2 (t.unmark :: n1) n2 T'
    ((newP.1 ++ newP.2).map FibTree.numMarked).sum + (if t.isMarked then 1 else 0) =
      ((oldP.1 ++ oldP.2).map FibTree.numMarked).sum := by
  dsimp only
  set f' : FibTree α := .node f.addr f.key f.marked (f.leftSibs ++ f.rightSibs)
  set T' : FibTree α := FibCtx.plug rest f'
  rw [list_sum_map_perm FibTree.numMarked
      (replaceTree_all_perm inCons c1 c2 (t.unmark :: n1) n2 T'),
    list_sum_map_perm FibTree.numMarked
      (replaceTree_all_perm inCons c1 c2 n1 n2 (FibCtx.plug (f :: rest) t))]
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
  rw [plug_numMarked rest f', plug_numMarked (f :: rest) t]
  have hf'_m : f'.numMarked = (if f.marked then 1 else 0) +
      (f.leftSibs.map FibTree.numMarked).sum + (f.rightSibs.map FibTree.numMarked).sum := by
    rw [FibTree.numMarked_node, List.map_append, List.sum_append]; omega
  have ht_m : t.unmark.numMarked + (if t.isMarked then 1 else 0) = t.numMarked := by
    cases t with
    | node a k m cs =>
      rw [FibTree.unmark_node, FibTree.numMarked_node, FibTree.numMarked_node]
      cases m <;> simp [FibTree.isMarked_node, Nat.add_comm]
  simp only [ctxMarked_cons] at *
  omega

omit [LinearOrder α] in
theorem drop_head?_eq_none_of_ge {xs : List ℕ} {k : ℕ} (hk : xs.length ≤ k) :
    (xs.drop k).head? = none := by
  rw [List.drop_eq_nil_of_le hk, List.head?_nil]

omit [LinearOrder α] in
theorem drop_head?_ne_none_of_lt {xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    (xs.drop k).head? ≠ none := by
  rw [List.drop_eq_getElem_cons hk, List.head?_cons]
  simp

/-! ### Cascading-cut loop verification (`wp_fibCascadeLoop`) -/

/-- The cascading-cut `while` loop inside `fibDecreaseKeyCode`. -/
@[expose] def fibCascadeLoopCode : Code (cmpModel α) pmLayout := pm[
  while rFibDP ≠ rFibNull do [
    rFibTmp ← rFibDCur[fFibMark];
    if rFibTmp = rFibNull then [
      rFibDCur[fFibMark] ← rFibDCur;
      rFibDP ← null ]
    else [
      rFibGP ← rFibDP[fFibPar];
      ⟪fibCutAndBufferCode (α := α)⟫;
      rFibDCur ← rFibDP;
      rFibDP ← rFibGP ] ] ]

/-- Cascading-cut loop invariant: starting immediately after cutting `tCut` from `fCur` inside
ancestor context `rest` (so `fCur` currently holds `fCur.leftSibs ++ fCur.rightSibs` and
`FibCtx.plug (fCur :: rest) tCut` was `FibValid`), `fibCascadeLoopCode` performs `c_cuts`
additional cascading cuts in `≤ 38 * c_cuts + 8` steps, restores `FibValid` on all root trees,
and satisfies `totalMarked' + c_cuts ≤ totalMarked + 1`. -/
theorem wp_fibCascadeLoop {hdr : ℕ} {limNodes rankNodes : List ℕ}
    {inCons : Bool} {c1 c2 : List (FibTree α)} :
    ∀ (rest : List (FibFrame α)) (fCur : FibFrame α) (tCut : FibTree α)
      {n1 n2 : List (FibTree α)} {minRoot : ℕ} {x0 : State (cmpModel α) pmLayout},
      let fCurTree : FibTree α :=
        .node fCur.addr fCur.key fCur.marked (fCur.leftSibs ++ fCur.rightSibs)
      let Tcur : FibTree α := FibCtx.plug rest fCurTree
      let oldPair := replaceTree inCons c1 c2 n1 n2 Tcur
      RankChain x0.heap rankNodes →
      SlotsEmpty x0.heap rankNodes →
      hdr < x0.heap.length →
      LinkedList x0.heap fLimNext (heapPtr x0.heap hdr fHdrLimHead) limNodes →
      heapPtr x0.heap hdr fHdrLimCur = (limNodes.drop oldPair.2.length).head? →
      LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrCons)
        (oldPair.1.map FibTree.rootAddr) →
      LinkedList x0.heap fFibNext (heapPtr x0.heap hdr fHdrNew)
        (oldPair.2.map FibTree.rootAddr) →
      heapPtr x0.heap hdr fHdrMin = some minRoot →
      (∃ tm ∈ oldPair.1 ++ oldPair.2,
        tm.rootAddr = minRoot ∧ ∀ q ∈ oldPair.1 ++ oldPair.2, tm.rootKey ≤ q.rootKey) →
      ((oldPair.1 ++ oldPair.2).flatMap FibTree.addrs).Nodup →
      (∀ q ∈ oldPair.1 ++ oldPair.2, q.Rep x0.heap rankNodes none) →
      (FibCtx.plug (fCur :: rest) tCut).FibValid →
      Tcur.HeapOrdered →
      Tcur.isMarked = false →
      (∀ q ∈ c1 ++ c2 ++ n1 ++ n2, q.isMarked = false ∧ q.HeapOrdered ∧ q.FibValid) →
      hdr ∉ (oldPair.1 ++ oldPair.2).flatMap FibTree.addrs →
      hdr ∉ limNodes → hdr ∉ rankNodes →
      (∀ l ∈ limNodes, l ∉ (oldPair.1 ++ oldPair.2).flatMap FibTree.addrs) →
      (∀ g ∈ rankNodes, g ∉ (oldPair.1 ++ oldPair.2).flatMap FibTree.addrs) →
      x0.ptr rFibNull = none →
      x0.ptr rFibHdr = some hdr →
      x0.ptr rFibDCur = some fCur.addr →
      x0.ptr rFibDP = ctxPar rest →
      WP (fibCascadeLoopCode (α := α)) x0 fun y n =>
        ∃ (c_cuts : ℕ) (cons' new' : List (FibTree α)) (minRoot' : ℕ),
          n ≤ 38 * c_cuts + 8 ∧
          y.heap.length = x0.heap.length ∧
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 5 ∨ 21 ≤ r.1) → y.ptr r = x0.ptr r) ∧
          cons'.length = oldPair.1.length ∧
          new'.length = oldPair.2.length + c_cuts ∧
          ((cons' ++ new').flatMap FibTree.addrs).Perm
            ((oldPair.1 ++ oldPair.2).flatMap FibTree.addrs) ∧
          ((cons' ++ new').flatMap FibTree.entries).Perm
            ((oldPair.1 ++ oldPair.2).flatMap FibTree.entries) ∧
          ((cons' ++ new').map FibTree.size).sum =
            ((oldPair.1 ++ oldPair.2).map FibTree.size).sum ∧
          ((cons' ++ new').map FibTree.numMarked).sum + c_cuts ≤
            ((oldPair.1 ++ oldPair.2).map FibTree.numMarked).sum + 1 ∧
          (∀ q ∈ cons' ++ new', q.isMarked = false ∧ q.HeapOrdered ∧ q.FibValid) ∧
          RankChain y.heap rankNodes ∧
          SlotsEmpty y.heap rankNodes ∧
          LinkedList y.heap fLimNext (heapPtr y.heap hdr fHdrLimHead) limNodes ∧
          heapPtr y.heap hdr fHdrLimCur = (limNodes.drop new'.length).head? ∧
          LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrCons)
            (cons'.map FibTree.rootAddr) ∧
          LinkedList y.heap fFibNext (heapPtr y.heap hdr fHdrNew)
            (new'.map FibTree.rootAddr) ∧
          heapPtr y.heap hdr fHdrMin = some minRoot' ∧
          (∃ tm ∈ cons' ++ new', tm.rootAddr = minRoot' ∧
            ∀ q ∈ cons' ++ new', tm.rootKey ≤ q.rootKey) ∧
          (∀ q ∈ cons' ++ new', q.Rep y.heap rankNodes none) ∧
          (∀ b, b ≠ hdr → b ∉ Tcur.addrs → y.heap[b]? = x0.heap[b]?) ∧
          (∀ b fl, fl ≠ fFibPar → fl ≠ fFibChild → fl ≠ fFibNext → fl ≠ fFibPrev →
            fl ≠ fFibRank → fl ≠ fFibMark → heapPtr y.heap b fl = heapPtr x0.heap b fl) ∧
          (∀ b df, heapData y.heap b df = heapData x0.heap b df)
  | [], fCur, tCut, n1, n2, minRoot, x0,
      hrc, hse, hhdr_lt, hlim_ll, hlim_cur, hcons_ll, hnew_ll, hmin_eq, hmin_spec,
      hnd, hrep, hval_orig, hT_ho, hT_unm, hoth_val, hhdr_nd, hhdr_nl, hhdr_nr,
      hlim_dd, hrk_dd, hnull, hhdr, hdcur, hdp => by
    unfold fibCascadeLoopCode
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, ctxPar_nil, hdp, hnull]) ?_
    dsimp only [FibCtx.plug_nil] at *
    set fCurTree : FibTree α :=
      .node fCur.addr fCur.key fCur.marked (fCur.leftSibs ++ fCur.rightSibs)
    set oldPair := replaceTree inCons c1 c2 n1 n2 fCurTree
    have hfval : fCurTree.FibValid := fibValid_drop_frame_root hval_orig
    refine ⟨0, oldPair.1, oldPair.2, minRoot, by omega, rfl, fun _ _ => rfl, rfl, by omega,
      List.Perm.refl _, List.Perm.refl _, rfl, by omega, ?_, hrc, hse, hlim_ll, hlim_cur,
      hcons_ll, hnew_ll, hmin_eq, hmin_spec, hrep, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    intro q hq
    rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 fCurTree).mem_iff.mp hq)
      with rfl | hqo
    · exact ⟨hT_unm, hT_ho, hfval⟩
    · exact hoth_val q hqo
  | g :: rest', fCur, tCut, n1, n2, minRoot, x0,
      hrc, hse, hhdr_lt, hlim_ll, hlim_cur, hcons_ll, hnew_ll, hmin_eq, hmin_spec,
      hnd, hrep, hval_orig, hT_ho, hT_unm, hoth_val, hhdr_nd, hhdr_nl, hhdr_nr,
      hlim_dd, hrk_dd, hnull, hhdr, hdcur, hdp => by
    cases x0 with
    | mk pc0 ptr0 data0 heap0 =>
    dsimp only at *
    set fCurTree : FibTree α :=
      .node fCur.addr fCur.key fCur.marked (fCur.leftSibs ++ fCur.rightSibs)
    set Tcur : FibTree α := FibCtx.plug (g :: rest') fCurTree
    set oldPair := replaceTree inCons c1 c2 n1 n2 Tcur
    set other := c1 ++ c2 ++ n1 ++ n2
    have hT_mem : Tcur ∈ oldPair.1 ++ oldPair.2 :=
      (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur).mem_iff.mpr (List.mem_cons_self ..)
    have hT_rep : Tcur.Rep heap0 rankNodes none := hrep Tcur hT_mem
    have hf_rep : fCurTree.Rep heap0 rankNodes (some g.addr) :=
      rep_plug_extract (g :: rest') hT_rep
    rw [FibTree.rep_node_iff] at hf_rep
    obtain ⟨hf_lt, hf_val, hf_par, hf_mk, hf_rk, hf_dll, hf_cs⟩ := hf_rep
    have hnd_all := (perm_flatMap FibTree.addrs
      (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur)).nodup_iff.mp hnd
    rw [List.flatMap_cons, List.nodup_append] at hnd_all
    obtain ⟨hT_nd, _, hT_disj_oth⟩ := hnd_all
    have hT_ap : Tcur.addrs.Perm (fCurTree.addrs ++ ctxAddrs (g :: rest')) :=
      plug_addrs_perm (g :: rest') fCurTree
    have hT_nd' := hT_ap.nodup_iff.mp hT_nd
    rw [List.nodup_append] at hT_nd'
    obtain ⟨hf_nd, _, hf_disj_ctx⟩ := hT_nd'
    have hf_in_T : fCur.addr ∈ Tcur.addrs :=
      hT_ap.mem_iff.mpr (List.mem_append_left _ (by rw [FibTree.addrs_node]; simp))
    unfold fibCascadeLoopCode
    refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, ctxPar_cons, hdp, hnull]) ?_
    refine WP_seq_loadPtr_flat (a := fCur.addr)
      (v := if fCur.marked then some fCur.addr else none) hdcur hf_lt hf_mk ?_
    cases hmk : fCur.marked with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Cslib.Program.WP.branch_pos (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : rFibNull ≠ rFibTmp), hnull]) ?_
      refine WP_seq_storePtr_flat (a := fCur.addr) (v := some fCur.addr)
        ((Function.update_of_ne (by decide) _ _).trans hdcur)
        ((Function.update_of_ne (by decide) _ _).trans hdcur) ?_
      refine WP_null_flat ?_
      dsimp only
      set h1 := setHeapPtr heap0 fCur.addr fFibMark (some fCur.addr)
      set ptr1 := Function.update (Function.update ptr0 rFibTmp none) rFibDP none
      have hlen1 : h1.length = heap0.length := by simp [h1]
      refine Cslib.Program.WP.loopUntil_exit (by
        simp [pm_simps, ptr1, Function.update_self,
          Function.update_of_ne (by decide : rFibNull ≠ rFibDP),
          Function.update_of_ne (by decide : rFibNull ≠ rFibTmp), hnull]) ?_
      dsimp only
      set fMarked : FibTree α :=
        .node fCur.addr fCur.key true (fCur.leftSibs ++ fCur.rightSibs)
      set T' : FibTree α := FibCtx.plug (g :: rest') fMarked
      set newPair := replaceTree inCons c1 c2 n1 n2 T'
      have h1_ne (b : ℕ) (hbf : b ≠ fCur.addr) : h1[b]? = heap0[b]? :=
        getElem?_modify_ne heap0 hbf.symm _
      have h1_fld (b : ℕ) (fl : Fin pmLayout.ptrFields) (hfl : fl ≠ fFibMark) :
          heapPtr h1 b fl = heapPtr heap0 b fl :=
        heapPtr_setHeapPtr_ne_field heap0 fCur.addr b hfl _
      have h1_dat (b : ℕ) (df : Fin pmLayout.dataFields) :
          heapData h1 b df = heapData heap0 b df := by simp [h1]
      have hrc1 : RankChain h1 rankNodes :=
        ⟨hrc.ne_nil, hrc.nodup, hrc.dll.transport (by omega)
          (fun _ _ => h1_fld _ _ (by decide)) (fun _ _ => h1_fld _ _ (by decide))⟩
      have hse1 : SlotsEmpty h1 rankNodes := fun g' hg' =>
        (h1_fld g' fGRankSlot (by decide)).trans (hse g' hg')
      have hlim1 : LinkedList h1 fLimNext (heapPtr h1 hdr fHdrLimHead) limNodes := by
        rw [h1_fld hdr fHdrLimHead (by decide)]
        exact linkedList_transport_ptr hlim_ll (by omega) fun _ _ => h1_fld _ _ (by decide)
      have hlimC1 : heapPtr h1 hdr fHdrLimCur = (limNodes.drop newPair.2.length).head? := by
        have hlen_new : newPair.2.length = oldPair.2.length := by
          cases inCons <;> simp [newPair, oldPair, replaceTree_true, replaceTree_false]
        rw [hlen_new, h1_fld hdr fHdrLimCur (by decide)]; exact hlim_cur
      have hmap_rt := replaceTree_map_rootAddr inCons c1 c2 n1 n2 (T := Tcur) (T' := T')
        (plug_rootAddr_eq (g :: rest') fMarked fCurTree rfl)
      have hcons1 : LinkedList h1 fFibNext (heapPtr h1 hdr fHdrCons)
          (newPair.1.map FibTree.rootAddr) := by
        rw [hmap_rt.1, h1_fld hdr fHdrCons (by decide)]
        exact linkedList_transport_ptr hcons_ll (by omega) fun _ _ => h1_fld _ _ (by decide)
      have hnew1 : LinkedList h1 fFibNext (heapPtr h1 hdr fHdrNew)
          (newPair.2.map FibTree.rootAddr) := by
        rw [hmap_rt.2, h1_fld hdr fHdrNew (by decide)]
        exact linkedList_transport_ptr hnew_ll (by omega) fun _ _ => h1_fld _ _ (by decide)
      have hmin1 : heapPtr h1 hdr fHdrMin = some minRoot :=
        (h1_fld hdr fHdrMin (by decide)).trans hmin_eq
      have hT'_ap : T'.addrs.Perm Tcur.addrs := by
        have hfa : fMarked.addrs = fCurTree.addrs := by rw [FibTree.addrs_node, FibTree.addrs_node]
        exact (plug_addrs_perm (g :: rest') fMarked).trans
          (hfa ▸ (plug_addrs_perm (g :: rest') fCurTree).symm)
      have hT'_ep : T'.entries.Perm Tcur.entries := by
        have hfe : fMarked.entries = fCurTree.entries := by
          rw [FibTree.entries_node, FibTree.entries_node]
        exact (plug_entries_perm (g :: rest') fMarked).trans
          (hfe ▸ (plug_entries_perm (g :: rest') fCurTree).symm)
      have hT'_sz : T'.size = Tcur.size := by
        rw [plug_size, plug_size]; congr 1; rw [FibTree.size_node, FibTree.size_node]
      have hT'_mk : T'.numMarked = Tcur.numMarked + 1 := by
        rw [plug_numMarked, plug_numMarked]
        have hf_nm : fMarked.numMarked = fCurTree.numMarked + 1 := by
          rw [FibTree.numMarked_node, FibTree.numMarked_node]
          simp only [hmk, Bool.false_eq_true, ↓reduceIte]; omega
        omega
      have hT'_ho : T'.HeapOrdered := by
        have hfm_ho : fMarked.HeapOrdered := by
          have := heapOrdered_plug_extract (g :: rest') hT_ho
          rw [FibTree.heapOrdered_node_iff] at this ⊢; exact this
        exact FibCtx.plug_heapOrdered_replace (g :: rest') hT_ho hfm_ho le_rfl
      have hT'_val : T'.FibValid := FibCtx.plug_fibValid_drop_and_mark (g :: rest') fCur tCut
        hval_orig hmk
      have hT'_unm : T'.isMarked = false :=
        (plug_isMarked_eq rest' (g.plug fMarked) (g.plug fCurTree) rfl).trans hT_unm
      have hfMarked_rep : fMarked.Rep h1 rankNodes (some g.addr) := by
        rw [FibTree.addrs_node] at hf_nd
        obtain ⟨hf_nch, _⟩ := List.nodup_cons.mp hf_nd
        rw [FibTree.rep_node_iff]
        refine ⟨by omega, by rw [h1_dat]; exact hf_val,
          (h1_fld fCur.addr fFibPar (by decide)).trans hf_par,
          by simp only [↓reduceIte]; exact heapPtr_setHeapPtr_self heap0 hf_lt _ _,
          ⟨hf_rk.1, (h1_fld fCur.addr fFibRank (by decide)).trans hf_rk.2⟩,
          by rw [h1_fld fCur.addr fFibChild (by decide)]
             exact hf_dll.transport (by omega)
               (fun _ _ => h1_fld _ _ (by decide)) (fun _ _ => h1_fld _ _ (by decide)),
          fun c hc => (hf_cs c hc).transport (by omega) (fun _ h => ⟨h, rfl⟩)
            (fun _ _ => h1_dat _ _)
            (fun b hb _ _ => by
              have hbf : b ≠ fCur.addr := fun h => hf_nch (List.mem_flatMap.mpr ⟨c, hc, h ▸ hb⟩)
              simp only [heapPtr_congr (h1_ne b hbf)])⟩
      have hT'_rep : T'.Rep h1 rankNodes none :=
        rep_plug_replace (g :: rest') (u := fCurTree) (v := fMarked) hT_rep rfl hfMarked_rep
          (by omega) (fun _ _ => h1_dat _ _)
          (fun b hb _ _ => by
            have hbf : b ≠ fCur.addr := fun h =>
              hf_disj_ctx fCur.addr (by rw [FibTree.addrs_node]; simp) b hb h.symm
            simp only [heapPtr_congr (h1_ne b hbf)])
          (h1_fld fCur.addr fFibNext (by decide))
          (h1_fld fCur.addr fFibPrev (by decide))
      have hall_addrs : ((newPair.1 ++ newPair.2).flatMap FibTree.addrs).Perm
          ((oldPair.1 ++ oldPair.2).flatMap FibTree.addrs) := by
        refine ((perm_flatMap FibTree.addrs (replaceTree_all_perm inCons c1 c2 n1 n2 T')).trans
          ?_).trans (perm_flatMap FibTree.addrs (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur)).symm
        rw [List.flatMap_cons, List.flatMap_cons]; exact hT'_ap.append_right _
      have hall_entries : ((newPair.1 ++ newPair.2).flatMap FibTree.entries).Perm
          ((oldPair.1 ++ oldPair.2).flatMap FibTree.entries) := by
        refine ((perm_flatMap FibTree.entries (replaceTree_all_perm inCons c1 c2 n1 n2 T')).trans
          ?_).trans (perm_flatMap FibTree.entries
            (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur)).symm
        rw [List.flatMap_cons, List.flatMap_cons]; exact hT'_ep.append_right _
      have hall_sz : ((newPair.1 ++ newPair.2).map FibTree.size).sum =
          ((oldPair.1 ++ oldPair.2).map FibTree.size).sum := by
        rw [list_sum_map_perm FibTree.size (replaceTree_all_perm inCons c1 c2 n1 n2 T'),
          list_sum_map_perm FibTree.size (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur),
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hT'_sz]
      have hall_mk : ((newPair.1 ++ newPair.2).map FibTree.numMarked).sum =
          ((oldPair.1 ++ oldPair.2).map FibTree.numMarked).sum + 1 := by
        rw [list_sum_map_perm FibTree.numMarked (replaceTree_all_perm inCons c1 c2 n1 n2 T'),
          list_sum_map_perm FibTree.numMarked (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur),
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hT'_mk]
        omega
      refine ⟨0, newPair.1, newPair.2, minRoot, by omega, hlen1, ?_,
        by cases inCons <;> simp [newPair, oldPair, replaceTree_true, replaceTree_false],
        by cases inCons <;> simp [newPair, oldPair, replaceTree_true, replaceTree_false],
        hall_addrs, hall_entries, hall_sz, by omega, ?_, hrc1, hse1, hlim1, hlimC1,
        hcons1, hnew1, hmin1, ?_, ?_, ?_, fun b fl _ _ _ _ _ hf5 => h1_fld b fl hf5, h1_dat⟩
      · intro r hr
        have h1 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
        have h2 : r ≠ rFibTmp := by intro h; subst h; rcases hr with h | h <;> simp at h
        simp only [ptr1, Function.update_of_ne h1, Function.update_of_ne h2]
      · intro q hq
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mp hq)
          with rfl | hqo
        · exact ⟨hT'_unm, hT'_ho, hT'_val⟩
        · exact hoth_val q hqo
      · obtain ⟨tm, htm, hma, hle⟩ := hmin_spec
        have hT'_rk : T'.rootKey = Tcur.rootKey := plug_rootKey_eq (g :: rest') fMarked fCurTree rfl
        have hT'_ra : T'.rootAddr = Tcur.rootAddr :=
          plug_rootAddr_eq (g :: rest') fMarked fCurTree rfl
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 Tcur).mem_iff.mp htm)
          with rfl | htmo
        · refine ⟨T', (replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mpr
            (List.mem_cons_self ..), hT'_ra.trans hma, fun q hq => ?_⟩
          rw [hT'_rk]
          rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mp hq)
            with rfl | hqo
          · rw [hT'_rk]
          · exact hle q ((replaceTree_all_perm inCons c1 c2 n1 n2 Tcur).mem_iff.mpr
              (List.mem_cons_of_mem Tcur hqo))
        · refine ⟨tm, (replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mpr
            (List.mem_cons_of_mem T' htmo), hma, fun q hq => ?_⟩
          rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mp hq)
            with rfl | hqo
          · rw [hT'_rk]; exact hle Tcur hT_mem
          · exact hle q ((replaceTree_all_perm inCons c1 c2 n1 n2 Tcur).mem_iff.mpr
              (List.mem_cons_of_mem Tcur hqo))
      · intro q hq
        rcases List.mem_cons.mp ((replaceTree_all_perm inCons c1 c2 n1 n2 T').mem_iff.mp hq)
          with rfl | hqo
        · exact hT'_rep
        · have hq_old : q ∈ oldPair.1 ++ oldPair.2 :=
            (replaceTree_all_perm inCons c1 c2 n1 n2 Tcur).mem_iff.mpr
              (List.mem_cons_of_mem Tcur hqo)
          exact (hrep q hq_old).transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => h1_dat _ _)
            (fun b hb _ _ => by
              have hbf : b ≠ fCur.addr := fun h => hT_disj_oth fCur.addr hf_in_T b
                (List.mem_flatMap.mpr ⟨q, hqo, hb⟩) h.symm
              simp only [heapPtr_congr (h1_ne b hbf)])
      · intro b _ hbT
        exact h1_ne b (fun h => hbT (h ▸ hf_in_T))
    | true =>
      simp only [↓reduceIte]
      have hg_rep : (g.plug fCurTree).Rep heap0 rankNodes (ctxPar rest') :=
        rep_plug_extract rest' hT_rep
      rw [FibFrame.plug_eq_node, FibTree.rep_node_iff] at hg_rep
      obtain ⟨hg_lt, _, hg_par, _, _, _, _⟩ := hg_rep
      refine Cslib.Program.WP.branch_neg (by
        simp [pm_simps, Function.update_self,
          Function.update_of_ne (by decide : rFibNull ≠ rFibTmp), hnull]) ?_
      refine WP_seq_loadPtr_flat (a := g.addr) (v := ctxPar rest')
        ((Function.update_of_ne (by decide) _ _).trans hdp) hg_lt hg_par ?_
      let ptr2 := Function.update (Function.update ptr0 rFibTmp (some fCur.addr))
        rFibGP (ctxPar rest')
      refine Cslib.Program.WP.seq ((wp_fibCutAndBufferCode (hdr := hdr) (minRoot := minRoot)
        (limNodes := limNodes) (rankNodes := rankNodes) (inCons := inCons) (c1 := c1) (c2 := c2)
        (n1 := n1) (n2 := n2) (f := g) (rest := rest') (t := fCurTree)
        (x0 := ⟨pc0, ptr2, data0, heap0⟩)
        hrc hse hhdr_lt hlim_ll hlim_cur hcons_ll hnew_ll hmin_eq hmin_spec hnd hrep
        hhdr_nd hhdr_nl hhdr_nr hlim_dd hrk_dd
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hnull)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hhdr)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hdcur)
        (by simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hdp)).mono ?_)
      rintro y1 nCut ⟨minRoot1, hnCut, hlen1, hptr1_keep, hrc1, hse1, hlim1, hlimC1,
        hcons1, hnew1, hmin1, hmin1_sp, hrep1, hy1_oth, hy1_fld, hy1_dat⟩
      cases y1 with
      | mk pc1 ptr1 data1 heap1 =>
      dsimp only at *
      have hptr1_dp : ptr1 rFibDP = some g.addr := by
        rw [hptr1_keep rFibDP (by decide)]
        simp only [ptr2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hdp
      have hptr1_gp : ptr1 rFibGP = ctxPar rest' := by
        rw [hptr1_keep rFibGP (by decide)]
        simp only [ptr2, Function.update_self]
      refine WP_seq_movePtr_flat hptr1_dp ?_
      refine WP_movePtr_flat ((Function.update_of_ne (by decide) _ _).trans hptr1_gp) ?_
      set ptr3 := Function.update (Function.update ptr1 rFibDCur (some g.addr)) rFibDP
        (ctxPar rest')
      set g' : FibTree α := .node g.addr g.key g.marked (g.leftSibs ++ g.rightSibs)
      set T1 : FibTree α := FibCtx.plug rest' g'
      set midPair := replaceTree inCons c1 c2 (fCurTree.unmark :: n1) n2 T1
      have hmid_ap := cut_addrs_perm inCons c1 c2 n1 n2 g rest' fCurTree
      have hmid_ep := cut_entries_perm inCons c1 c2 n1 n2 g rest' fCurTree
      have hmid_sz := cut_size_eq inCons c1 c2 n1 n2 g rest' fCurTree
      have hmid_mk := cut_numMarked_eq inCons c1 c2 n1 n2 g rest' fCurTree
      have hfm_is : fCurTree.isMarked = true := hmk
      simp only [hfm_is, ↓reduceIte] at hmid_mk
      have hmid_nd : ((midPair.1 ++ midPair.2).flatMap FibTree.addrs).Nodup :=
        hmid_ap.nodup_iff.mpr hnd
      have hT1_ho : T1.HeapOrdered := heapOrdered_drop_frame hT_ho
      have hT1_unm : T1.isMarked = false := plug_root_isMarked_drop hT_unm
      have hfCur_unm_val : fCurTree.unmark.isMarked = false ∧ fCurTree.unmark.HeapOrdered ∧
          fCurTree.unmark.FibValid :=
        ⟨rfl, FibTree.heapOrdered_unmark (heapOrdered_plug_extract (g :: rest') hT_ho),
          FibTree.fibValid_unmark
            (fibValid_drop_frame_root (fibValid_plug_extract (g :: rest') hval_orig))⟩
      have hoth1_val : ∀ q ∈ c1 ++ c2 ++ (fCurTree.unmark :: n1) ++ n2,
          q.isMarked = false ∧ q.HeapOrdered ∧ q.FibValid := by
        intro q hq
        simp only [List.mem_append, List.mem_cons] at hq
        rcases hq with ((h | h) | (rfl | h)) | h
        · exact hoth_val q (by simp only [other, List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
        · exact hoth_val q (by simp only [other, List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
        · exact hfCur_unm_val
        · exact hoth_val q (by simp only [other, List.mem_append]; exact Or.inl (Or.inr h))
        · exact hoth_val q (by simp only [other, List.mem_append]; exact Or.inr h)
      have hT1_sub_Tcur : ∀ b ∈ T1.addrs, b ∈ Tcur.addrs := fun b hb => by
        have hpT : (T1.addrs ++ fCurTree.addrs).Perm Tcur.addrs := by
          refine ((plug_addrs_perm rest' g').append_right fCurTree.addrs).trans ?_
          refine (List.perm_append_comm.trans ?_).trans (plug_addrs_perm (g :: rest') fCurTree).symm
          have hg'_a : g'.addrs =
              g.addr :: (g.leftSibs.flatMap FibTree.addrs ++ g.rightSibs.flatMap FibTree.addrs)
                := by
            rw [FibTree.addrs_node, List.flatMap_append]
          rw [hg'_a]; simp only [ctxAddrs_cons, List.cons_append]; exact List.Perm.refl _
        exact hpT.mem_iff.mp (List.mem_append_left _ hb)
      refine (wp_fibCascadeLoop rest' g (fCur.plug tCut) (n1 := fCurTree.unmark :: n1) (n2 := n2)
        (minRoot := minRoot1) (x0 := ⟨pc1, ptr3, data1, heap1⟩)
        hrc1 hse1 (by dsimp only; omega) hlim1 hlimC1 hcons1 hnew1 hmin1 hmin1_sp hmid_nd hrep1
        hval_orig hT1_ho hT1_unm hoth1_val
        (fun hm => hhdr_nd (hmid_ap.mem_iff.mp hm)) hhdr_nl hhdr_nr
        (fun l hl hm => hlim_dd l hl (hmid_ap.mem_iff.mp hm))
        (fun rk hrk hm => hrk_dd rk hrk (hmid_ap.mem_iff.mp hm))
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hptr1_keep rFibNull (by decide)]
            simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hnull)
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hptr1_keep rFibHdr (by decide)]
            simp only [ptr2]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]; exact hhdr)
        (by simp only [ptr3]; rw [Function.update_of_ne (by decide), Function.update_self])
        (by simp only [ptr3, Function.update_self])).mono ?_
      rintro y nRec ⟨c', cons', new', minRoot', hnRec, hlenF, hptrF_keep, hcons_len, hnew_len,
        hF_ap, hF_ep, hF_sz, hF_mk, hF_val, hrcF, hseF, hlimF, hlimCF, hconsF, hnewF,
        hminF, hminF_sp, hrepF, hF_oth, hF_fld, hF_dat⟩
      dsimp only at hlenF hcons_len hnew_len hF_ap hF_ep hF_sz hF_mk
      have hmid_lens : midPair.1.length = oldPair.1.length ∧
          midPair.2.length = oldPair.2.length + 1 := by
        cases inCons <;> simp [midPair, oldPair, replaceTree_true, replaceTree_false]
      have hmk_old : ((oldPair.1 ++ oldPair.2).map FibTree.numMarked).sum =
          ((midPair.1 ++ midPair.2).map FibTree.numMarked).sum + 1 := hmid_mk.symm
      dsimp only [midPair, T1, g'] at hmid_lens hmk_old
      refine ⟨c' + 1, cons', new', minRoot', by omega, by omega, ?_,
        hcons_len.trans hmid_lens.1, by omega, hF_ap.trans hmid_ap, hF_ep.trans hmid_ep,
        hF_sz.trans hmid_sz, by omega, hF_val, hrcF, hseF, hlimF, hlimCF, hconsF, hnewF,
        hminF, hminF_sp, hrepF,
        fun b hbh hbT => (hF_oth b hbh (fun hm => hbT (hT1_sub_Tcur b hm))).trans
          (hy1_oth b hbh hbT),
        fun b fl hf0 hf1 hf2 hf3 hf4 hf5 =>
          (hF_fld b fl hf0 hf1 hf2 hf3 hf4 hf5).trans (hy1_fld b fl hf0 hf1 hf2 hf3 hf4 hf5),
        fun b df => (hF_dat b df).trans (hy1_dat b df)⟩
      intro r hr
      have hr1 : r ≠ rFibDP := by intro h; subst h; rcases hr with h | h <;> simp at h
      have hr2 : r ≠ rFibDCur := by intro h; subst h; rcases hr with h | h <;> simp at h
      have hr3 : r ≠ rFibGP := by intro h; subst h; rcases hr with h | h <;> simp at h
      have hr4 : r ≠ rFibTmp := by intro h; subst h; rcases hr with h | h <;> simp at h
      have hr18 : r.1 ≤ 5 ∨ 18 ≤ r.1 := by rcases hr with h | h <;> omega
      rw [hptrF_keep r hr]
      simp only [ptr3, Function.update_of_ne hr1, Function.update_of_ne hr2]
      rw [hptr1_keep r hr18]
      simp only [ptr2, Function.update_of_ne hr3, Function.update_of_ne hr4]

end FibCascade

end Papers.arxiv_2604_24134
