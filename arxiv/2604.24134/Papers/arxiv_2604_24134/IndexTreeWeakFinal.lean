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

public import Papers.arxiv_2604_24134.IndexTreeWeak
import Mathlib.Tactic.Linarith

/-!
# Weak Index Tree Construction — Assembly & Lemma 7

Completes the verification of `buildHigherLevelsCode` and `buildWeakTreeCode` (from
`IndexTreeWeak.lean`), establishing Lemma 7 (`lemm:tree_weak`, `main.tex:439-445`, proof
`main.tex:467-510`) of arXiv:2604.24134 on `Cslib.PointerMachine`.

## Main results

* `Papers.arxiv_2604_24134.wp_buildWeakTreeCode`: `WP` specification and `O(m)` instruction
  bound (`≤ 99 * m + 344`) constructing a `PMTreeRep` together with `WeakTreeMeta` (bottom-up
  topological order, depth `≤ 2 * upArrowInv (i + 1)`, ancestor degree `≤ 27 * (i + 1)`).
* `Papers.arxiv_2604_24134.lemma_tree_weak`: Lemma 7 (`lemm:tree_weak`, `main.tex:439-445`)
  as a flat halting `Cslib.PointerMachine.Executes` program with `Nat.inverseAckermann` bounds.
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine IndexTreePM

section Phase2Final

variable {α : Type} [LinearOrder α]

/-- Linear growth lower bound for `upArrow 3 k n` (`k ≥ 2`, `n ≥ 1`):
`3 + 24 * (n - 1) ≤ upArrow 3 k n`. -/
private theorem upArrow_linear_ge_24 {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    3 + 24 * (n - 1) ≤ upArrow 3 k n := by
  induction n, hn using Nat.le_induction with
  | base => rw [upArrow_right_one 3 (by omega)]
  | succ m hm ih =>
    have hstep := upArrow_step_ge_24 (k := k) (j := m - 1) hk
    rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hstep
    omega

/-- Inner `while rRem ≠ rNull` loop of `buildHigherLevelsCode`: scans `prevLvl` to construct
level `k + 1` nodes `newAll` extending `newLvl`. -/
private theorem wp_higherLevelWhile {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves prevLvl oldNS spine : List ℕ} {k : ℕ} :
    ∀ (fuel : ℕ) (newLvl : List ℕ) (F : ForestData) (x : State (cmpModel α) pmLayout),
      (prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2)).length ≤ fuel →
      InnerLevelInv h0 leaves k prevLvl oldNS spine newLvl F x →
      WP (.loopUntil (.ptrEq rRem rNull) (higherLevelNodeCode (α := α))) x fun y t =>
        ∃ newAll F',
          newLvl.length ≤ newAll.length ∧
          t ≤ 14 * (prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2)).length +
              22 * (newAll.length - newLvl.length) + 2 ∧
          InnerLevelInv h0 leaves k prevLvl oldNS spine newAll F' y ∧
          prevLvl.drop (upArrow 3 (k + 1) (newAll.length + 1) - 2) = [] ∧
          (newLvl.length < newAll.length →
            upArrow 3 (k + 1) newAll.length - 2 < prevLvl.length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro newLvl F x hfuel inv
    have hnil : prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 1) - 2) = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    have hrem : x.ptr rRem = none := by rw [inv.rem_reg, hnil]; rfl
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
    exact ⟨newLvl, F, le_rfl, by omega, inv, hnil, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  | succ fuel ih =>
    intro newLvl F x hfuel inv
    set pos := upArrow 3 (k + 1) (newLvl.length + 1) - 2
    set rem := prevLvl.drop pos
    cases hrem_eq : rem with
    | nil =>
      have hrem : x.ptr rRem = none := by
        rw [inv.rem_reg]; simpa [rem, pos] using congrArg List.head? hrem_eq
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
      exact ⟨newLvl, F, le_rfl, by omega, inv, hrem_eq, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
    | cons hd tl =>
      have hrem_ne : rem ≠ [] := by simp [hrem_eq]
      have hpos_lt : pos < prevLvl.length := by
        by_contra hge; push Not at hge
        exact hrem_ne (List.drop_eq_nil_iff.mpr hge)
      have hrem_some : x.ptr rRem = some hd := by
        rw [inv.rem_reg]; simp [rem, pos, hrem_eq]
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hrem_some, inv.null_reg]) ?_
      refine (wp_higherLevelNodeCode inv hrem_ne).mono ?_
      rintro y t1 ⟨ht1, F1, inv1⟩
      have hk1 := inv.k_pos
      set span := upArrow 3 (k + 1) (newLvl.length + 2) - upArrow 3 (k + 1) (newLvl.length + 1)
      have ha_step : upArrow 3 (k + 1) (newLvl.length + 1) + 24 ≤
          upArrow 3 (k + 1) (newLvl.length + 2) := upArrow_step_ge_24 (by omega)
      have ha_ge3 : 3 ≤ upArrow 3 (k + 1) (newLvl.length + 1) := by
        have := add_two_le_upArrow_three (k := k + 1) (b := newLvl.length + 1) (by omega) (by omega)
        omega
      have hrem_next : prevLvl.drop (upArrow 3 (k + 1) (newLvl.length + 2) - 2) =
          rem.drop span := by
        simp only [rem, List.drop_drop, pos, span]
        congr 1; omega
      have hlen_split : (rem.take span).length + (rem.drop span).length = rem.length := by
        rw [← List.length_append, List.take_append_drop]
      have htake_pos : 1 ≤ (rem.take span).length := by
        rw [List.length_take]; simp only [hrem_eq, List.length_cons]; omega
      have hfuel1 : (prevLvl.drop (upArrow 3 (k + 1)
          ((newLvl ++ [x.heap.length]).length + 1) - 2)).length ≤ fuel := by
        simp only [List.length_append, List.length_singleton]
        rw [show newLvl.length + 1 + 1 = newLvl.length + 2 by omega, hrem_next]; omega
      refine (ih (newLvl ++ [x.heap.length]) F1 y hfuel1 inv1).mono ?_
      rintro z t2 ⟨newAll, F', hlen_all, ht2, inv2, hnil2, hlt2⟩
      simp only [List.length_append, List.length_singleton] at hlen_all ht2 hlt2
      rw [show newLvl.length + 1 + 1 = newLvl.length + 2 by omega, hrem_next] at ht2
      refine ⟨newAll, F', by omega, ?_, inv2, hnil2, fun _ => ?_⟩
      · have ht1' : t1 ≤ 14 * (rem.take span).length + 20 := ht1
        rw [← hrem_eq]; omega
      · by_cases heq : newLvl.length + 1 = newAll.length
        · rw [← heq]; exact hpos_lt
        · exact hlt2 (by omega)

/-- One outer iteration of `buildHigherLevelsCode`: builds level `k + 1` from level `k` (`curLvl`
with `curLvl.length ≥ 2`), links the new spine head `(2, k + 1)` to `(2, k)`, and preserves
`Phase2Inv` while shrinking `curLvl.length - 1` by a factor of at least `24`. -/
private theorem wp_buildOneLevel {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves curLvl nonSpine spine : List ℕ} {k : ℕ} {F : ForestData}
    {x0 : State (cmpModel α) pmLayout}
    (inv : Phase2Inv h0 leaves k curLvl nonSpine spine F x0)
    (htail_ne : curLvl.tail ≠ []) :
    WP (pm[
      rLeafCur ← rLeaf3;
      rCurLvlHead ← null;
      rLvlTail ← null;
      while rRem ≠ rNull do [ ⟪higherLevelNodeCode (α := α)⟫ ];
      rCurLvlHead[fPar] ← rPrevHead;
      rTmp ← rPrevHead[fChild];
      rCurLvlHead[fNextSib] ← rTmp;
      rPrevHead[fChild] ← rCurLvlHead;
      rCurLvlHead[fSpinePrev] ← rSpineTail;
      rSpineTail ← rCurLvlHead;
      rPrevHead ← rCurLvlHead;
      rRem ← rPrevHead[fLvlNext] ] : Code (cmpModel α) pmLayout) x0 fun y t =>
      ∃ newLvl nh spine' F',
        newLvl.head? = some nh ∧
        spine' = nh :: spine ∧
        24 * (newLvl.length - 1) ≤ curLvl.length - 1 ∧
        t ≤ 50 * (curLvl.length - 1) ∧
        Phase2Inv h0 leaves (k + 1) newLvl (nonSpine ++ newLvl.tail) spine' F' y := by
  have hk1 := inv.k_pos
  have hcur_len2 : 2 ≤ curLvl.length := by
    cases hcl : curLvl with
    | nil => exact absurd hcl inv.curLvl_ne
    | cons _ tl =>
      rw [hcl, List.tail_cons] at htail_ne
      cases tl with
      | nil => exact absurd rfl htail_ne
      | cons _ _ => simp
  have hdrop1 : curLvl.drop 1 = curLvl.tail := List.drop_one
  have ha1 : upArrow 3 (k + 1) 1 = 3 := upArrow_right_one 3 (by omega)
  have hrem_chain0 : LinkedList x0.heap fLvlNext curLvl.tail.head? curLvl.tail := by
    cases hcl : curLvl with
    | nil => exact absurd hcl inv.curLvl_ne
    | cons hd tl =>
      rw [hcl] at inv
      obtain ⟨_, _, htl⟩ := inv.curLvl_chain.uncons
      simpa [htl.head?_eq] using htl
  -- Step 1: initialize `rLeafCur`, `rCurLvlHead`, `rLvlTail`
  refine WP_seq_movePtr_val (v := leaves[2]?) inv.leaf3_reg ?_
  refine WP_seq_null ?_
  refine WP_seq_null ?_
  have hinner0 : InnerLevelInv h0 leaves k curLvl nonSpine spine [] F
      (((x0.setPtr rLeafCur leaves[2]?).setPtr rCurLvlHead none).setPtr rLvlTail none) := {
    k_pos := hk1, prev_len_ge := hcur_len2, pos_eq := le_total _ _
    null_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans inv.null_reg))
    root_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans inv.root_reg))
    leaf3_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans inv.leaf3_reg))
    prevHead_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans inv.prevHead_reg))
    spineTail_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans inv.spineTail_reg))
    rem_reg := by
      simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 2 = 1 by decide, hdrop1]
      exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans
        ((ptr_setPtr_ne (by decide)).trans inv.rem_reg))
    leafCur_reg := fun _ => by
      simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 1 = 2 by decide]
      exact (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
    newLvl_tail := by
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_self, ptr_setPtr_self]
      exact tailList_nil _ fLvlNext
    nonSpine_tail := by
      simp only [State.heap_setPtr, List.tail_nil, List.append_nil]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact inv.nonSpine_tail
    spine_chain := by simp only [State.heap_setPtr]; exact inv.spine_chain
    leafChain := by simp only [State.heap_setPtr]; exact inv.leafChain
    rem_chain := by
      simp only [State.heap_setPtr, List.length_nil, Nat.zero_add, ha1,
        show 3 - 2 = 1 by decide, hdrop1]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        inv.rem_reg]
      exact hrem_chain0
    prev_head := inv.curLvl_head, spine_len := inv.spine_len, spine_last := inv.spine_last
    all_nodup := by simpa using inv.internal_nodup
    all_bounds := fun u hu => by
      simp only [State.heap_setPtr, List.append_nil] at hu ⊢; exact inv.internal_bounds u hu
    prev_tail_sub := inv.curLvl_tail_sub, prev_nodup := inv.curLvl_nodup
    leaves_lt := inv.leaves_lt, leaves_nodup := inv.leaves_nodup
    leaves_minLeaf := by simp only [State.heap_setPtr]; exact inv.leaves_minLeaf
    leaves_child_none := by simp only [State.heap_setPtr]; exact inv.leaves_child_none
    root_parent := inv.root_parent
    rem_parent_none := fun u hu => by
      simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 2 = 1 by decide, hdrop1] at hu
      exact inv.curTail_parent u hu
    newLvl_parent_none := fun _ hu => nomatch hu
    leaves_no_children := inv.leaves_no_children, leaves_lvl := inv.leaves_lvl
    leaves_minIdx := inv.leaves_minIdx, leaves_parent := inv.leaves_parent
    heap_par := fun u hu => by
      simp only [State.heap_setPtr, List.append_nil] at hu ⊢; exact inv.heap_par u hu
    heap_children := fun p hp => by
      simp only [State.heap_setPtr, List.append_nil] at hp ⊢; exact inv.heap_children p hp
    children_nodup := fun p hp => by
      simp only [List.append_nil] at hp; exact inv.children_nodup p hp
    child_parent := fun p hp c hc => by
      simp only [List.append_nil] at hp ⊢; exact inv.child_parent p hp c hc
    oldNS_parent := fun u hu hnot => by
      simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 2 = 1 by decide, hdrop1] at hnot
      simpa using inv.nonSpine_parent u hu hnot
    oldNS_lvl_le := inv.nonSpine_lvl_le, oldNS_deg := inv.nonSpine_deg
    spine_lvl := inv.spine_lvl, spine_parent := inv.spine_parent
    spine_root_deg := inv.spine_root_deg, spine_root_minIdx := inv.spine_root_minIdx
    spine_high_props := inv.spine_high_props, prev_props := inv.curTail_props
    newLvl_props := fun _ hidx => by simp at hidx
    newHead_spinePrev := fun _ hw => by simp at hw
    topo_old := inv.topo_order
    data_eq := by simp only [State.heap_setPtr]; exact inv.data_eq
    ext := by simp only [State.heap_setPtr]; exact inv.ext }
  -- Step 2: run the inner while loop to construct `newLvl`
  refine WP_seq_bind (wp_higherLevelWhile (curLvl.length - 1) [] F _
    (by simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 2 = 1 by decide,
          List.length_drop]; omega) hinner0) ?_
  rintro x1 t1 ⟨newLvl, F1, _, ht1, inv1, hnil1, hlt1⟩
  simp only [List.length_nil, Nat.zero_add, ha1, show 3 - 2 = 1 by decide,
    List.length_drop, Nat.sub_zero] at ht1 hlt1
  have hnew_ne : newLvl ≠ [] := by
    intro heq; rw [heq, List.length_nil, Nat.zero_add, ha1, show 3 - 2 =
      1 by decide, hdrop1] at hnil1
    exact htail_ne hnil1
  have hnew_shrink : 24 * (newLvl.length - 1) ≤ curLvl.length - 1 := by
    rcases Nat.lt_or_ge newLvl.length 2 with h1 | h2
    · omega
    · have hlt_p := hlt1 (by omega)
      have hlin := upArrow_linear_ge_24 (k := k + 1) (n := newLvl.length) (by omega) (by omega)
      omega
  cases hnl : newLvl with
  | nil => exact absurd hnl hnew_ne
  | cons nh nt =>
    rw [hnl] at inv1 hnil1 hnew_shrink ht1
    have hnh_reg : x1.ptr rCurLvlHead = some nh := inv1.newLvl_tail.1.head?_eq
    cases hsp : spine with
    | nil => have := inv1.spine_len; rw [hsp] at this; simp at this; omega
    | cons ph spRest =>
      rw [hsp] at inv1
      have hph_reg : x1.ptr rPrevHead = some ph := inv1.prevHead_reg
      have hst_reg : x1.ptr rSpineTail = some ph := inv1.spineTail_reg
      have hnh_lt : nh < x1.heap.length := (inv1.all_bounds nh (by simp)).2
      have hph_lt : ph < x1.heap.length := (inv1.all_bounds ph (by simp)).2
      have hnh_ne_ph : nh ≠ ph := by
        have hnd := inv1.all_nodup
        simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
        have hsp_nd := (List.nodup_append.mp hnd).2.1
        exact fun heq => (List.nodup_cons.mp hsp_nd).1 (heq ▸ List.mem_cons_self ..)
      have hnh_not_old : nh ∉ nonSpine ++ nt := by
        have hnd := inv1.all_nodup
        simp only [List.tail_cons, List.head?_cons, Option.toList_some, List.cons_append] at hnd
        exact fun hm => (List.nodup_append.mp hnd).2.2 nh hm nh (List.mem_cons_self ..) rfl
      have hnh_not_sp : nh ∉ ph :: spRest := by
        have hnd := inv1.all_nodup
        simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
        exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hnh_not_leaves : nh ∉ leaves := fun hm => by
        have h1 := inv1.leaves_lt nh hm
        have h2 := (inv1.all_bounds nh (by simp)).1; omega
      have hnh_not_ch : nh ∉ F1.childrenOf ph := fun hm => by
        have hpar := (inv1.child_parent ph (by simp) nh hm).2.1
        have hnone := inv1.newLvl_parent_none nh (by simp)
        rw [hnone] at hpar; cases hpar
      -- Step 3: link red spine edge `nh → ph` and advance `rSpineTail`, `rPrevHead`, `rRem`
      refine WP_seq_storePtr_val (v := some ph) hnh_reg hph_reg ?_
      set ha1 := setHeapPtr x1.heap nh fPar (some ph)
      refine WP_seq_loadPtr_val (v := heapPtr x1.heap ph fChild) hph_reg
        (by simp [ha1, hph_lt])
        (by simp only [ha1]; exact heapPtr_setHeapPtr_ne_addr x1.heap hnh_ne_ph.symm _ _ _) ?_
      refine WP_seq_storePtr_val (v := heapPtr x1.heap ph fChild)
        ((ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTmp)).trans hnh_reg) ptr_setPtr_self ?_
      refine WP_seq_storePtr_val (v := some nh)
        (by dsimp only; exact (ptr_setPtr_ne (by decide : rPrevHead ≠ rTmp)).trans hph_reg)
        (by dsimp only; exact (ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTmp)).trans hnh_reg) ?_
      refine WP_seq_storePtr_val (v := some ph)
        (by dsimp only; exact (ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTmp)).trans hnh_reg)
        (by dsimp only; exact (ptr_setPtr_ne (by decide : rSpineTail ≠ rTmp)).trans hst_reg) ?_
      set ha2 := setHeapPtr ha1 nh fNextSib (heapPtr x1.heap ph fChild)
      set ha3 := setHeapPtr ha2 ph fChild (some nh)
      set ha4 := setHeapPtr ha3 nh fSpinePrev (some ph)
      have hlen4 : ha4.length = x1.heap.length := by simp [ha4, ha3, ha2, ha1]
      have hnh_lvlNext : heapPtr ha4 nh fLvlNext = nt.head? := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        obtain ⟨_, _, hnt⟩ := inv1.newLvl_tail.1.uncons
        exact hnt.head?_eq
      refine WP_seq_movePtr_val (v := some nh)
        (by dsimp only; exact (ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTmp)).trans hnh_reg) ?_
      refine WP_seq_movePtr_val (v := some nh)
        (by rw [ptr_setPtr_ne (by decide : rCurLvlHead ≠ rSpineTail)]; dsimp only
            exact (ptr_setPtr_ne (by decide : rCurLvlHead ≠ rTmp)).trans hnh_reg) ?_
      refine WP_loadPtr_val (v := nt.head?) ptr_setPtr_self
        (by simp only [State.heap_setPtr, length_setHeapPtr, ha1]; exact hnh_lt)
        (by simp only [State.heap_setPtr]; exact hnh_lvlNext) ?_
      suffices ∀ (sf : State (cmpModel α) pmLayout),
          sf.heap = ha4 →
          sf.ptr rNull = none → sf.ptr rRoot = some h0.length →
          sf.ptr rLeaf3 = leaves[2]? → sf.ptr rPrevHead = some nh →
          sf.ptr rSpineTail = some nh → sf.ptr rRem = nt.head? →
          sf.ptr rNonSpineHead = x1.ptr rNonSpineHead →
          sf.ptr rNonSpineTail = x1.ptr rNonSpineTail →
          ∃ newLvl nh' spine' F',
            newLvl.head? = some nh' ∧ spine' = nh' :: ph :: spRest ∧
            24 * (newLvl.length - 1) ≤ curLvl.length - 1 ∧
            1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + t1 + 1 + 1 + 1 ≤ 50 * (curLvl.length - 1) ∧
            Phase2Inv h0 leaves (k + 1) newLvl (nonSpine ++ newLvl.tail) spine' F' sf by
        refine this _ (by simp only [State.heap_setPtr, ha4, ha3, ha2])
          (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
              dsimp only; exact (ptr_setPtr_ne (by decide)).trans inv1.null_reg)
          (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
              dsimp only; exact (ptr_setPtr_ne (by decide)).trans inv1.root_reg)
          (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
              dsimp only; exact (ptr_setPtr_ne (by decide)).trans inv1.leaf3_reg)
          ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self)
          ((ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans ptr_setPtr_self))
          ptr_setPtr_self
          (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
              dsimp only; exact ptr_setPtr_ne (by decide))
          (by rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
              dsimp only; exact ptr_setPtr_ne (by decide))
      intro sf hsf_heap hsf_null hsf_root hsf_l3 hsf_ph hsf_st hsf_rem hsf_nsh hsf_nst
      -- Frame lemmas for `ha4`
      have h4_ptr_other (b : ℕ) (f : Fin pmLayout.ptrFields) (hf1 : f ≠ fPar)
          (hf2 : f ≠ fChild) (hf3 : f ≠ fNextSib) (hf4 : f ≠ fSpinePrev) :
          heapPtr ha4 b f = heapPtr x1.heap b f := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ hf4, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
          heapPtr_setHeapPtr_ne_field _ _ _ hf3, heapPtr_setHeapPtr_ne_field _ _ _ hf1]
      have h4_get_ne (b : ℕ) (h1 : b ≠ nh) (h2 : b ≠ ph) : ha4[b]? = x1.heap[b]? := by
        rw [getElem?_setHeapPtr_ne _ h1.symm, getElem?_setHeapPtr_ne _ h2.symm,
          getElem?_setHeapPtr_ne _ h1.symm, getElem?_setHeapPtr_ne _ h1.symm]
      have h4_nh_par : heapPtr ha4 nh fPar = some ph := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hnh_ne_ph,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self x1.heap hnh_lt _ _
      have h4_nh_nextSib : heapPtr ha4 nh fNextSib = heapPtr x1.heap ph fChild := by
        simp only [ha4, ha3, ha2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hnh_ne_ph]
        exact heapPtr_setHeapPtr_self ha1 (by simp [ha1, hnh_lt]) _ _
      have h4_ph_child : heapPtr ha4 ph fChild = some nh := by
        simp only [ha4, ha3]
        rw [heapPtr_setHeapPtr_ne_addr _ hnh_ne_ph.symm]
        exact heapPtr_setHeapPtr_self ha2 (by simp [ha2, ha1, hph_lt]) _ _
      have h4_nh_sp : heapPtr ha4 nh fSpinePrev = some ph :=
        heapPtr_setHeapPtr_self ha3 (by simp [ha3, ha2, ha1, hnh_lt]) _ _
      have h4_par_ne (b : ℕ) (hb : b ≠ nh) : heapPtr ha4 b fPar = heapPtr x1.heap b fPar := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hb]
      have h4_child_ne (b : ℕ) (hb : b ≠ ph) : heapPtr ha4 b fChild = heapPtr x1.heap b fChild := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hb,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      have h4_nextSib_ne (b : ℕ) (hb : b ≠ nh) :
          heapPtr ha4 b fNextSib = heapPtr x1.heap b fNextSib := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_addr _ hb,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      have h4_sp_ne (b : ℕ) (hb : b ≠ nh) :
          heapPtr ha4 b fSpinePrev = heapPtr x1.heap b fSpinePrev := by
        simp only [ha4, ha3, ha2, ha1]
        rw [heapPtr_setHeapPtr_ne_addr _ hb,
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      let F2 : ForestData := {
        parentOf := Function.update F1.parentOf nh (some ph)
        childrenOf := Function.update F1.childrenOf ph (nh :: F1.childrenOf ph)
        lvlOf := F1.lvlOf
        minIdx := F1.minIdx }
      have hnh_props := inv1.newLvl_props 0 (by simp)
      simp only [List.getElem_cons_zero, ↓reduceIte] at hnh_props
      have hph_min_le : F1.minIdx ph ≤ F1.minIdx nh := by
        rw [hnh_props.2.1]
        by_cases hphr : ph = h0.length
        · rw [hphr, inv1.spine_root_minIdx]
          have := upArrow_step_ge_24 (k := k + 1) (j := 0) (by omega)
          omega
        · have hsp0 := inv1.spine_high_props 0 (by simp) hphr
          simp only [List.getElem_cons_zero, Nat.sub_zero] at hsp0
          rw [hsp0.1]
          exact upArrow_three_mono_left hk1 (by omega) (by omega)
      have hall_nodup2 : ((nonSpine ++ nt) ++ (nh :: ph :: spRest)).Nodup := by
        simpa [List.tail_cons, List.head?_cons, Option.toList_some, List.cons_append] using
          inv1.all_nodup
      have hnh_ne_root : nh ≠ h0.length := fun heq =>
        hnh_not_sp (heq ▸ List.mem_of_getLast? inv1.spine_last)
      have hmem_equiv (b : ℕ) :
          b ∈ (nonSpine ++ nt) ++ (nh :: ph :: spRest) ↔
          b ∈ nonSpine ++ (nh :: nt) ++ (ph :: spRest) := by
        simp [or_left_comm]
      have hcard_new : ((nonSpine ++ nt) ++ (nh :: ph :: spRest)).length +
          3 * ((nh :: nt).length - 1) ≤ leaves.length + 1 := by
        have hbud := inv.card_budget
        rw [hsp] at hbud
        simp only [List.length_append, List.length_cons] at hbud hnew_shrink ⊢
        omega
      refine ⟨nh :: nt, nh, nh :: ph :: spRest, F2, rfl, rfl, hnew_shrink, ?_, {
        k_pos := by omega
        null_reg := hsf_null, root_reg := hsf_root, leaf3_reg := hsf_l3
        prevHead_reg := hsf_ph, spineTail_reg := hsf_st, rem_reg := hsf_rem
        curLvl_ne := List.cons_ne_nil _ _
        spine_len := by simp [inv1.spine_len]
        curLvl_head := rfl
        spine_last := by simpa using inv1.spine_last
        internal_nodup := hall_nodup2
        internal_bounds := fun u hu => by
          rw [hsf_heap, hlen4]; exact inv1.all_bounds u ((hmem_equiv u).mp hu)
        curLvl_tail_sub := fun u hu => List.mem_append.mpr (Or.inr hu)
        curLvl_nodup := by
          have hnd := inv1.all_nodup
          simp only [List.tail_cons, List.head?_cons, Option.toList_some, List.cons_append] at hnd
          exact List.nodup_cons.mpr ⟨fun hm => hnh_not_old (by simp [hm]),
            (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1⟩
        curLvl_chain := by
          rw [hsf_heap]; change LinkedList ha4 fLvlNext (some nh) (nh :: nt); rw [← hnh_reg]
          exact inv1.newLvl_tail.1.transport_field (by rw [hlen4]) (fun b _ =>
            h4_ptr_other b fLvlNext (by decide) (by decide) (by decide) (by decide))
        nonSpine_tail := by
          rw [hsf_heap, hsf_nsh, hsf_nst]
          exact ⟨inv1.nonSpine_tail.1.transport_field (by rw [hlen4]) (fun b _ =>
            h4_ptr_other b fAux (by decide) (by decide) (by decide) (by decide)),
            inv1.nonSpine_tail.2⟩
        spine_chain := by
          rw [hsf_heap]
          refine LinkedList.cons (hlen4 ▸ hnh_lt) ?_
          rw [h4_nh_sp]
          exact inv1.spine_chain.transport_field (by rw [hlen4]) (fun b hb =>
            h4_sp_ne b (fun heq => hnh_not_sp (heq ▸ hb)))
        leafChain := by
          rw [hsf_heap]
          exact inv1.leafChain.transport_field (by rw [hlen4]) (fun b _ =>
            h4_ptr_other b fLeafNext (by decide) (by decide) (by decide) (by decide))
        leaves_lt := inv1.leaves_lt, leaves_nodup := inv1.leaves_nodup
        leaves_minLeaf := fun a ha => by
          rw [hsf_heap]
          exact (h4_ptr_other a fMinLeaf (by decide) (by decide) (by decide) (by decide)).trans
            (inv1.leaves_minLeaf a ha)
        leaves_child_none := fun a ha => by
          rw [hsf_heap]
          exact (h4_child_ne a (by
            have h1 := inv1.leaves_lt a ha
            have h2 := (inv1.all_bounds ph (by simp)).1; omega)).trans
            (inv1.leaves_child_none a ha)
        root_parent := by simp [F2, Function.update_of_ne hnh_ne_root.symm, inv1.root_parent]
        curTail_parent := fun u hu => by
          have hunh : u ≠ nh :=
            fun heq => hnh_not_old (by rw [← heq]; exact List.mem_append_right _ hu)
          simp [F2, Function.update_of_ne hunh,
            inv1.newLvl_parent_none u (List.mem_cons_of_mem nh hu)]
        leaves_no_children := fun a ha => by
          have haph : a ≠ ph := by
            have h1 := inv1.leaves_lt a ha
            have h2 := (inv1.all_bounds ph (by simp)).1; omega
          simp [F2, Function.update_of_ne haph, inv1.leaves_no_children a ha]
        leaves_lvl := inv1.leaves_lvl, leaves_minIdx := inv1.leaves_minIdx
        leaves_parent := fun a ha => by
          obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv1.leaves_parent a ha
          have hanh : a ≠ nh := fun heq => hnh_not_leaves (heq ▸ ha)
          refine ⟨p, by rcases List.mem_append.mp hp_mem with h | h <;> simp [h],
            by simp [F2, Function.update_of_ne hanh, hpar], ?_, hlvl⟩
          by_cases hpp : p = ph
          · subst hpp; simp [F2, hch]
          · simp [F2, Function.update_of_ne hpp, hch]
        heap_par := fun u hu => by
          rw [hsf_heap]
          by_cases hunh : u = nh
          · rw [hunh]; simp [F2, h4_nh_par]
          · have hu1 : u ∈ leaves ∨ u ∈ nonSpine ++ (nh :: nt) ++ (ph :: spRest) :=
              hu.imp id (hmem_equiv u).mp
            rw [h4_par_ne u hunh, inv1.heap_par u hu1]
            simp [F2, Function.update_of_ne hunh]
        heap_children := fun p hp => by
          rw [hsf_heap]
          by_cases hpp : p = ph
          · rw [hpp]
            simp only [F2, Function.update_self, h4_ph_child]
            refine LinkedList.cons (hlen4 ▸ hnh_lt) ?_
            rw [h4_nh_nextSib]
            exact (inv1.heap_children ph (by simp)).transport_field (by rw [hlen4]) (fun c hc =>
              h4_nextSib_ne c (fun heq => hnh_not_ch (heq ▸ hc)))
          · simp only [F2, Function.update_of_ne hpp]
            rw [h4_child_ne p hpp]
            exact (inv1.heap_children p ((hmem_equiv p).mp hp)).transport_field (by rw [hlen4])
              (fun c hc => h4_nextSib_ne c (fun heq => by
                have hpar := (inv1.child_parent p ((hmem_equiv p).mp hp) c hc).2.1
                rw [heq, inv1.newLvl_parent_none nh (by simp)] at hpar; cases hpar))
        children_nodup := fun p hp => by
          by_cases hpp : p = ph
          · rw [hpp]
            simp only [F2, Function.update_self]
            exact List.nodup_cons.mpr ⟨hnh_not_ch, inv1.children_nodup ph (by simp)⟩
          · simp [F2, Function.update_of_ne hpp, inv1.children_nodup p ((hmem_equiv p).mp hp)]
        child_parent := fun p hp c hc => by
          by_cases hpp : p = ph
          · rw [hpp] at hc ⊢
            simp only [F2, Function.update_self, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · exact ⟨Or.inr (by simp), by simp [F2], hph_min_le⟩
            · have hcp := inv1.child_parent ph (by simp) c hc'
              have hcnh : c ≠ nh := fun heq => hnh_not_ch (heq ▸ hc')
              exact ⟨hcp.1.imp id (hmem_equiv c).mpr,
                by simp [F2, Function.update_of_ne hcnh, hcp.2.1], hcp.2.2⟩
          · simp only [F2, Function.update_of_ne hpp] at hc
            have hcp := inv1.child_parent p ((hmem_equiv p).mp hp) c hc
            have hcnh : c ≠ nh := fun heq => by
              rw [heq, inv1.newLvl_parent_none nh (by simp)] at hcp; cases hcp.2.1
            exact ⟨hcp.1.imp id (hmem_equiv c).mpr,
              by simp [F2, Function.update_of_ne hcnh, hcp.2.1], hcp.2.2⟩
        nonSpine_parent := fun u hu hu_not_nt => by
          rcases List.mem_append.mp hu with ho | hnt
          · have hunh : u ≠ nh :=
              fun heq => hnh_not_old (by rw [← heq]; exact List.mem_append_left _ ho)
            obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv1.oldNS_parent u ho (by rw [hnil1]; simp)
            refine ⟨p, (hmem_equiv p).mpr hp_mem,
              by simp [F2, Function.update_of_ne hunh, hpar], ?_, hlvl⟩
            by_cases hpp : p = ph
            · subst hpp; simp [F2, hch]
            · simp [F2, Function.update_of_ne hpp, hch]
          · exact absurd hnt hu_not_nt
        nonSpine_lvl_le := fun u hu => by
          simp only [List.tail_cons] at hu
          simp only [F2]
          rcases List.mem_append.mp hu with ho | hnt
          · obtain ⟨h1, h2⟩ := inv1.oldNS_lvl_le u ho; exact ⟨h1, by omega⟩
          · obtain ⟨r, hr, hru⟩ := List.mem_iff_getElem.mp hnt
            have hnp := inv1.newLvl_props (r + 1) (by simp only [List.length_cons]; omega)
            have heq : (nh :: nt)[r + 1]'(by simp only [List.length_cons]; omega) = u := hru
            rw [heq] at hnp
            have hlvl := hnp.1
            exact ⟨by omega, by omega⟩
        nonSpine_deg := fun u hu => by
          simp only [List.tail_cons] at hu
          have huph : u ≠ ph := fun heq => by
            have hnd := inv1.all_nodup
            simp only [List.tail_cons, List.head?_cons, Option.toList_some, List.cons_append] at hnd
            exact (List.nodup_append.mp hnd).2.2 u hu ph (by simp) heq
          simp only [F2, Function.update_of_ne huph]
          rcases List.mem_append.mp hu with ho | hnt
          · exact inv1.oldNS_deg u ho
          · obtain ⟨r, hr, hru⟩ := List.mem_iff_getElem.mp hnt
            have hnp := inv1.newLvl_props (r + 1) (by simp only [List.length_cons]; omega)
            have heq : (nh :: nt)[r + 1]'(by simp only [List.length_cons]; omega) = u := hru
            rw [heq] at hnp
            have hdeg := hnp.2.2.2.2.1
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hdeg
            rw [hnp.2.1]; omega
        spine_lvl := fun t ht => by
          cases t with
          | zero => simpa using hnh_props.1
          | succ t' =>
            have h := inv1.spine_lvl t' (by simp only [List.length_cons] at ht ⊢; omega)
            simpa [Nat.succ_sub_succ] using h
        spine_parent := fun t ht => by
          cases t with
          | zero => exact ⟨by simp [F2], by simp [F2]⟩
          | succ t' =>
            have hsp' := inv1.spine_parent t' (by simp only [List.length_cons] at ht ⊢; omega)
            have hne_nh : (ph :: spRest)[t']'(by simp only [List.length_cons] at ht ⊢; omega) ≠
              nh :=
              fun heq => hnh_not_sp (heq ▸ List.getElem_mem _)
            have hne_ph : spRest[t']'(by simp only [List.length_cons] at ht; omega) ≠ ph := by
              have hnd := (List.nodup_append.mp inv1.all_nodup).2.1
              simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
              have hnd_sp := (List.nodup_cons.mp hnd).2
              exact fun heq => (List.nodup_cons.mp hnd_sp).1 (heq ▸ List.getElem_mem _)
            exact ⟨by simpa [F2, Function.update_of_ne hne_nh] using hsp'.1,
              by simpa [F2, Function.update_of_ne hne_ph] using hsp'.2⟩
        spine_root_deg := by
          simp only [show k + 1 ≠ 1 by omega, ↓reduceIte]
          by_cases hphr : ph = h0.length
          · have hk_eq1 : k = 1 := by
              have hsp_nd : (ph :: spRest).Nodup := by
                have hnd := (List.nodup_append.mp inv1.all_nodup).2.1
                simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
                exact (List.nodup_cons.mp hnd).2
              cases spRest with
              | nil => have := inv1.spine_len; simp at this; omega
              | cons s1 sr =>
                have hgl := inv1.spine_last
                have hmem : ph ∈ s1 :: sr := by
                  have := List.mem_of_getLast? (show (s1 :: sr).getLast? =
                    some ph by simpa [hphr] using hgl)
                  exact this
                exact absurd hmem (List.nodup_cons.mp hsp_nd).1
            have hd0 := inv1.spine_root_deg
            rw [hk_eq1] at hd0; simp only [↓reduceIte] at hd0
            rw [← hphr]; simp only [F2, Function.update_self, List.length_cons]; rw [hphr]; omega
          · simp only [F2, Function.update_of_ne (Ne.symm hphr)]
            have hd0 := inv1.spine_root_deg
            split_ifs at hd0 <;> omega
        spine_root_minIdx := inv1.spine_root_minIdx
        spine_high_props := fun t ht hne => by
          cases t with
          | zero =>
            simp only [List.getElem_cons_zero, Nat.sub_zero, ↓reduceIte, F2,
              Function.update_of_ne hnh_ne_ph]
            exact ⟨hnh_props.2.1, hnh_props.2.2.2.2.1⟩
          | succ t' =>
            cases t' with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.succ_sub_succ,
                Nat.sub_zero, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, F2, Function.update_self,
                List.length_cons]
              have hsp0 := inv1.spine_high_props 0 (by simp) (by simpa using hne)
              simp only [List.getElem_cons_zero, Nat.sub_zero, ↓reduceIte] at hsp0
              have hd := hsp0.2
              have h3 : 3 ≤ upArrow 3 k 2 := by
                have := add_two_le_upArrow_three (k := k) (b := 2) hk1 (by omega); omega
              exact ⟨hsp0.1, by omega⟩
            | succ t'' =>
              have hne_ph : spRest[t'']'(by simp only [List.length_cons] at ht; omega) ≠ ph := by
                have hnd := (List.nodup_append.mp inv1.all_nodup).2.1
                simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
                have hnd_sp := (List.nodup_cons.mp hnd).2
                exact fun heq => (List.nodup_cons.mp hnd_sp).1 (heq ▸ List.getElem_mem _)
              have hsp' := inv1.spine_high_props (t'' + 1)
                (by simp only [List.length_cons] at ht ⊢; omega) (by simpa using hne)
              simpa [F2, Function.update_of_ne hne_ph, Nat.succ_sub_succ] using hsp'
        curTail_props := fun idx hidx h1 => by
          rw [hsf_heap]
          have hnp := inv1.newLvl_props idx hidx
          exact ⟨hnp.1, hnp.2.1,
            (h4_ptr_other _ fFirstLeaf (by decide) (by decide) (by decide) (by decide)).trans
              hnp.2.2.1, hnp.2.2.2.1⟩
        topo_order := fun i hi c hc => by
          set all2 := (nonSpine ++ nt) ++ (nh :: ph :: spRest)
          have hlen_all2 : all2.length =
              nonSpine.length + nt.length + 1 + (ph :: spRest).length := by
            simp [all2]; omega
          have hi' : i < all2.length := hi
          have hc' : c ∈ F2.childrenOf all2[i] := hc
          by_cases hi1 : i < nonSpine.length
          · have hget : all2[i] = nonSpine[i] := by
              simp only [all2]
              rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_left hi1]
            have hne_ph : nonSpine[i] ≠ ph := fun heq => by
              have hnd := inv1.all_nodup
              simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
              exact (List.nodup_append.mp hnd).2.2 nonSpine[i]
                (by simp [List.getElem_mem hi1]) ph (by simp) heq
            rw [hget] at hc'
            simp only [F2, Function.update_of_ne hne_ph] at hc'
            have htold := inv1.topo_old i (by simp; omega) c (by
              rwa [List.getElem_append_left hi1])
            rcases htold with hl | ⟨j, hj, hjeq⟩
            · exact Or.inl hl
            · refine Or.inr ⟨j, hj, ?_⟩
              have hj1 : j < nonSpine.length := lt_trans hj hi1
              rw [List.getElem_append_left hj1] at hjeq
              change all2[j] = c
              simp only [all2]
              rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_left hj1]
          · by_cases hi2 : i < nonSpine.length + nt.length
            · have hr : i - nonSpine.length < nt.length := by omega
              have hget : all2[i] = nt[i - nonSpine.length] := by
                simp only [all2]
                rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                  List.getElem_append_right (by omega)]
              have hne_ph : nt[i - nonSpine.length] ≠ ph := fun heq => by
                have hnd := inv1.all_nodup
                simp only [List.tail_cons, List.head?_cons, Option.toList_some,
                  List.cons_append] at hnd
                exact (List.nodup_append.mp hnd).2.2 nt[i - nonSpine.length]
                  (by simp [List.getElem_mem hr]) ph (by simp) heq
              rw [hget] at hc'
              simp only [F2, Function.update_of_ne hne_ph] at hc'
              have hnp := inv1.newLvl_props (i - nonSpine.length + 1)
                (by simp only [List.length_cons]; omega)
              have hc_old : c ∈ nonSpine := hnp.2.2.2.2.2 c hc'
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc_old
              refine Or.inr ⟨j, by omega, ?_⟩
              change all2[j] = c
              simp only [all2]
              rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_left hj]
            · by_cases hi3 : i = nonSpine.length + nt.length
              · have hget : all2[i] = nh := by
                  subst hi3
                  simp only [all2]
                  rw [List.getElem_append_right (by simp)]
                  simp
                rw [hget] at hc'
                simp only [F2, Function.update_of_ne hnh_ne_ph] at hc'
                have hc_old : c ∈ nonSpine := hnh_props.2.2.2.2.2 c hc'
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc_old
                refine Or.inr ⟨j, by omega, ?_⟩
                change all2[j] = c
                simp only [all2]
                rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
                  List.getElem_append_left hj]
              · set t := i - (nonSpine.length + nt.length + 1)
                have ht_lt : t < (ph :: spRest).length := by omega
                have hget : all2[i] = (ph :: spRest)[t] := by
                  simp only [all2]
                  rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
                  have hsub : i - (nonSpine ++ nt).length = t + 1 := by
                    simp only [List.length_append]; omega
                  simp only [hsub, List.getElem_cons_succ]
                rw [hget] at hc'
                by_cases ht0 : t = 0
                · simp only [ht0, List.getElem_cons_zero, F2, Function.update_self,
                    List.mem_cons] at hc'
                  rcases hc' with rfl | hc''
                  · refine Or.inr ⟨nonSpine.length + nt.length, by omega, ?_⟩
                    change all2[nonSpine.length + nt.length] = c
                    simp only [all2]
                    rw [List.getElem_append_right (by simp)]
                    simp
                  · have htold := inv1.topo_old nonSpine.length (by simp) c (by
                      simpa [List.getElem_append_right le_rfl] using hc'')
                    rcases htold with hl | ⟨j, hj, hjeq⟩
                    · exact Or.inl hl
                    · refine Or.inr ⟨j, by omega, ?_⟩
                      rw [List.getElem_append_left hj] at hjeq
                      change all2[j] = c
                      simp only [all2]
                      rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
                        List.getElem_append_left hj]
                · have hne_ph : (ph :: spRest)[t] ≠ ph := by
                    have hnd := (List.nodup_append.mp inv1.all_nodup).2.1
                    simp only [List.head?_cons, Option.toList_some, List.cons_append] at hnd
                    have hnd_sp := (List.nodup_cons.mp hnd).2
                    intro heq
                    have := (List.Nodup.getElem_inj_iff hnd_sp).mp
                      (show (ph :: spRest)[t] = (ph :: spRest)[0]'(by simp) from heq)
                    omega
                  simp only [F2, Function.update_of_ne hne_ph] at hc'
                  have htold := inv1.topo_old (nonSpine.length + t)
                    (by simp only [List.length_append]; omega) c (by
                      rw [List.getElem_append_right (by omega)]
                      simpa [show nonSpine.length + t - nonSpine.length = t by omega] using hc')
                  rcases htold with hl | ⟨j, hj, hjeq⟩
                  · exact Or.inl hl
                  · by_cases hj1 : j < nonSpine.length
                    · refine Or.inr ⟨j, by omega, ?_⟩
                      rw [List.getElem_append_left hj1] at hjeq
                      change all2[j] = c
                      simp only [all2]
                      rwa [List.getElem_append_left (by simp only [List.length_append]; omega),
                        List.getElem_append_left hj1]
                    · refine Or.inr ⟨nt.length + 1 + j, by omega, ?_⟩
                      rw [List.getElem_append_right (by omega)] at hjeq
                      change all2[nt.length + 1 + j] = c
                      simp only [all2]
                      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
                      have hsub : nt.length + 1 + j - (nonSpine ++ nt).length =
                          (j - nonSpine.length) + 1 := by simp only [List.length_append]; omega
                      simp only [hsub, List.getElem_cons_succ]
                      exact hjeq
        card_budget := hcard_new
        data_eq := fun a ha => by
          rw [hsf_heap]
          simp only [ha4, ha3, ha2, ha1, heapData_setHeapPtr]; exact inv1.data_eq a ha
        ext := by
          rw [hsf_heap]
          refine ⟨by rw [hlen4]; exact inv1.ext.1, fun b hb hnb => ?_⟩
          have hbnh : b ≠ nh := by have := (inv1.all_bounds nh (by simp)).1; omega
          have hbph : b ≠ ph := by have := (inv1.all_bounds ph (by simp)).1; omega
          exact (h4_get_ne b hbnh hbph).trans (inv1.ext.2 b hb hnb) }⟩
      · simp only [List.length_cons] at ht1 hnew_shrink ⊢; omega

/-- Outer `while rRem ≠ rNull` loop of `buildHigherLevelsCode`: builds all higher levels until
`curLvl.tail = []` in `≤ 60 * (curLvl.length - 1) + 2` instructions. -/
private theorem wp_buildHigherLevelsWhile {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves : List ℕ} :
    ∀ (fuel k : ℕ) (curLvl nonSpine spine : List ℕ) (F : ForestData)
      (x : State (cmpModel α) pmLayout),
      curLvl.length - 1 ≤ fuel →
      Phase2Inv h0 leaves k curLvl nonSpine spine F x →
      WP (.loopUntil (.ptrEq rRem rNull) (pm[
        rLeafCur ← rLeaf3;
        rCurLvlHead ← null;
        rLvlTail ← null;
        while rRem ≠ rNull do [ ⟪higherLevelNodeCode (α := α)⟫ ];
        rCurLvlHead[fPar] ← rPrevHead;
        rTmp ← rPrevHead[fChild];
        rCurLvlHead[fNextSib] ← rTmp;
        rPrevHead[fChild] ← rCurLvlHead;
        rCurLvlHead[fSpinePrev] ← rSpineTail;
        rSpineTail ← rCurLvlHead;
        rPrevHead ← rCurLvlHead;
        rRem ← rPrevHead[fLvlNext] ] : Code (cmpModel α) pmLayout)) x fun y t =>
        t ≤ 60 * (curLvl.length - 1) + 2 ∧
        ∃ K curFin nonSpineFin spineFin F',
          curFin.tail = [] ∧ Phase2Inv h0 leaves K curFin nonSpineFin spineFin F' y := by
  intro fuel
  induction fuel with
  | zero =>
    intro k curLvl nonSpine spine F x hfuel inv
    have htail_nil : curLvl.tail = [] := by
      cases hcl : curLvl with
      | nil => exact absurd hcl inv.curLvl_ne
      | cons _ tl =>
        rw [hcl, List.length_cons] at hfuel
        simp only [List.tail_cons]
        exact List.eq_nil_of_length_eq_zero (by omega)
    have hrem : x.ptr rRem = none := by rw [inv.rem_reg, htail_nil]; rfl
    refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
    exact ⟨by omega, k, curLvl, nonSpine, spine, F, htail_nil, inv⟩
  | succ fuel ih =>
    intro k curLvl nonSpine spine F x hfuel inv
    cases htl : curLvl.tail with
    | nil =>
      have hrem : x.ptr rRem = none := by rw [inv.rem_reg, htl]; rfl
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hrem, inv.null_reg]) ?_
      exact ⟨by omega, k, curLvl, nonSpine, spine, F, htl, inv⟩
    | cons th tt =>
      have htail_ne : curLvl.tail ≠ [] := by simp [htl]
      have hcur_ge2 : 2 ≤ curLvl.length := by
        cases hcl : curLvl with
        | nil => exact absurd hcl inv.curLvl_ne
        | cons _ tl => rw [hcl, List.tail_cons] at htl; simp [htl]
      have hrem : x.ptr rRem = some th := by rw [inv.rem_reg, htl]; rfl
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hrem, inv.null_reg]) ?_
      refine (wp_buildOneLevel inv htail_ne).mono ?_
      rintro y t1 ⟨newLvl, nh, spine', F1, _, _, hshrink, ht1, inv1⟩
      have hfuel1 : newLvl.length - 1 ≤ fuel := by omega
      refine (ih (k + 1) newLvl (nonSpine ++ newLvl.tail) spine' F1 y hfuel1 inv1).mono ?_
      rintro z t2 ⟨ht2, K, curFin, nonSpineFin, spineFin, F', hfin_nil, invFin⟩
      exact ⟨by omega, K, curFin, nonSpineFin, spineFin, F', hfin_nil, invFin⟩

/-- Every leaf index `i < 3 ^ (n + 2) - 1` falls in some `l1Slice leaves idx` (`idx < n`). -/
private theorem mem_some_l1Slice {leaves : List ℕ} :
    ∀ {n i : ℕ}, 1 ≤ n → (hi : i < leaves.length) → i < 3 ^ (n + 2) - 1 →
      ∃ idx, idx < n ∧ leaves[i] ∈ l1Slice leaves idx := by
  intro n
  induction n with
  | zero => intro _ h1; omega
  | succ m ih =>
    intro i _ hi hbound
    cases m with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      rw [l1Slice_zero]
      have hlt26 : i < 26 := by
        have : 3 ^ (0 + 1 + 2) = 27 := by decide
        omega
      have hget : (leaves.take 26)[i]'(by simp; omega) = leaves[i] := List.getElem_take
      rw [← hget]; exact List.getElem_mem _
    | succ m' =>
      by_cases hlt : i < 3 ^ (m' + 1 + 2) - 1
      · obtain ⟨idx, _, hmem⟩ := ih (by omega) hi hlt
        exact ⟨idx, by omega, hmem⟩
      · refine ⟨m' + 1, by omega, ?_⟩
        rw [l1Slice_succ]
        set s := 3 ^ (m' + 3) - 1
        have heq3 : 3 ^ (m' + 1 + 2) = 3 ^ (m' + 3) := by congr 1
        have h3s : 3 ^ (m' + 1 + 1 + 2) = 3 * 3 ^ (m' + 3) := by
          rw [show m' + 1 + 1 + 2 = (m' + 3) + 1 by omega, Nat.pow_succ]; omega
        have hpos3 : 1 ≤ 3 ^ (m' + 3) := Nat.one_le_pow _ _ (by omega)
        have hget : ((leaves.drop s).take (2 * 3 ^ (m' + 3)))[i - s]'(by
            simp only [List.length_take, List.length_drop, s]; omega) = leaves[i] := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [← hget]; exact List.getElem_mem _

/-- Every leaf in `l1Slice leaves idx` (`idx ≥ 1`) has `1`-based index `≥ 3 ^ (idx + 2)`. -/
private theorem idxOf_ge_of_mem_l1Slice {leaves : List ℕ} (hnd : leaves.Nodup) {idx a : ℕ}
    (h1 : 1 ≤ idx) (ha : a ∈ l1Slice leaves idx) :
    3 ^ (idx + 2) ≤ leaves.idxOf a + 1 := by
  cases idx with
  | zero => omega
  | succ idx' =>
    rw [l1Slice_succ] at ha
    obtain ⟨r, hr, hra⟩ := List.mem_iff_getElem.mp ha
    have hr_lt : (3 ^ (idx' + 3) - 1) + r < leaves.length := by
      simp only [List.length_take, List.length_drop] at hr; omega
    have heq : leaves[(3 ^ (idx' + 3) - 1) + r]'hr_lt = a := by
      simpa [List.getElem_take, List.getElem_drop] using hra
    rw [← heq, List.Nodup.idxOf_getElem hnd, show idx' + 1 + 2 = idx' + 3 by omega]
    have hpos := Nat.one_le_pow (idx' + 3) 3 (by omega)
    omega

/-- Convert Phase 1 output (`Level1Result`) after `rPrevHead ← rRoot; rRem ← rPrevHead[fLvlNext]`
into the initial `Phase2Inv` at `k = 1`. -/
private theorem phase2Inv_of_level1Result {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves l1Nodes : List ℕ} {x : State (cmpModel α) pmLayout}
    (res : Level1Result h0 leaves l1Nodes x) :
    ∃ F, Phase2Inv h0 leaves 1 l1Nodes l1Nodes.tail [h0.length] F
      ((x.setPtr rPrevHead (some h0.length)).setPtr rRem l1Nodes.tail.head?) := by
  have hl1_ne : l1Nodes ≠ [] := by
    intro h; have := res.l1_head; rw [h] at this; simp at this
  have hlen1 : 1 ≤ l1Nodes.length := List.length_pos_of_ne_nil hl1_ne
  have hl1_0 : l1Nodes[0] = h0.length := by
    have := res.l1_head
    cases l1Nodes with
    | nil => exact absurd rfl hl1_ne
    | cons hd tl => simpa using this
  let F : ForestData := {
    parentOf := fun u => if u ∈ leaves then heapPtr x.heap u fPar else none
    childrenOf := fun p => if p ∈ l1Nodes then (l1Slice leaves (l1Nodes.idxOf p)).reverse else []
    lvlOf := fun u => if u ∈ l1Nodes then 1 else 0
    minIdx := fun u =>
      if u = h0.length then 1
      else if u ∈ l1Nodes then 3 ^ (l1Nodes.idxOf u + 2)
      else if u ∈ leaves then leaves.idxOf u + 1
      else 0 }
  have hnot_l1_of_leaf (a : ℕ) (ha : a ∈ leaves) : a ∉ l1Nodes := fun hm => by
    have h1 := res.leaves_lt a ha; have h2 := (res.l1_bounds a hm).1; omega
  have hroot_not_leaf : h0.length ∉ leaves := fun hm => by
    have := res.leaves_lt h0.length hm; omega
  have hroot_mem_l1 : h0.length ∈ l1Nodes := List.mem_of_head? res.l1_head
  have hnot_root_tail (u : ℕ) (hu : u ∈ l1Nodes.tail) : u ≠ h0.length := by
    cases h : l1Nodes with
    | nil => exact absurd h hl1_ne
    | cons hd tl =>
      have hhd : hd = h0.length := by simpa [h] using res.l1_head
      rw [h, List.tail_cons] at hu
      have hnd := res.l1_nodup; rw [h] at hnd
      intro heq; rw [heq, ← hhd] at hu; exact (List.nodup_cons.mp hnd).1 hu
  have hint_nodup : (l1Nodes.tail ++ [h0.length]).Nodup := by
    cases h : l1Nodes with
    | nil => exact absurd h hl1_ne
    | cons hd tl =>
      have hhd : hd = h0.length := by simpa [h] using res.l1_head
      have hnd := res.l1_nodup; rw [h, hhd] at hnd
      rw [List.tail_cons, List.nodup_append]
      exact ⟨(List.nodup_cons.mp hnd).2, List.nodup_singleton _, fun a ha b hb heq => by
        rw [List.mem_singleton.mp hb] at heq; subst heq; exact (List.nodup_cons.mp hnd).1 ha⟩
  have hmem_int (u : ℕ) : u ∈ l1Nodes.tail ++ [h0.length] ↔ u ∈ l1Nodes := by
    cases h : l1Nodes with
    | nil => exact absurd h hl1_ne
    | cons hd tl =>
      have hhd : hd = h0.length := by simpa [h] using res.l1_head
      simp [hhd, or_comm]
  have hch_at (idx : ℕ) (hidx : idx < l1Nodes.length) :
      F.childrenOf l1Nodes[idx] = (l1Slice leaves idx).reverse := by
    have hmem : l1Nodes[idx] ∈ l1Nodes := List.getElem_mem hidx
    simp [F, hmem, List.Nodup.idxOf_getElem res.l1_nodup]
  refine ⟨F, {
    k_pos := le_rfl
    null_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans res.null_reg)
    root_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans res.root_reg)
    leaf3_reg := (ptr_setPtr_ne (by decide)).trans ((ptr_setPtr_ne (by decide)).trans res.leaf3_reg)
    prevHead_reg := (ptr_setPtr_ne (by decide)).trans ptr_setPtr_self
    spineTail_reg := (ptr_setPtr_ne (by decide)).trans
      ((ptr_setPtr_ne (by decide)).trans res.spineTail_reg)
    rem_reg := ptr_setPtr_self
    curLvl_ne := hl1_ne, spine_len := rfl, curLvl_head := res.l1_head, spine_last := rfl
    internal_nodup := hint_nodup
    internal_bounds := fun u hu => by
      simp only [State.heap_setPtr]; exact res.l1_bounds u ((hmem_int u).mp hu)
    curLvl_tail_sub := fun _ hu => hu
    curLvl_nodup := res.l1_nodup
    curLvl_chain := by simp only [State.heap_setPtr, res.l1_head]; exact res.l1_chain
    nonSpine_tail := by
      simp only [State.heap_setPtr]
      rw [ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide),
        ptr_setPtr_ne (by decide), ptr_setPtr_ne (by decide)]
      exact res.nonSpine_tail
    spine_chain := by
      simp only [State.heap_setPtr]
      refine LinkedList.cons (res.l1_bounds h0.length hroot_mem_l1).2 ?_
      rw [res.root_spinePrev]; exact LinkedList.nil_none _ _
    leafChain := by simp only [State.heap_setPtr]; exact res.leafChain
    leaves_lt := res.leaves_lt, leaves_nodup := res.leaves_nodup
    leaves_minLeaf := fun a ha => by
      simp only [State.heap_setPtr]
      obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨idx, hidx, hmem⟩ := mem_some_l1Slice hlen1 hi (lt_of_lt_of_le hi res.all_covered)
      exact (res.leaf_fields idx hidx a (hia ▸ hmem)).2.2
    leaves_child_none := fun a ha => by
      simp only [State.heap_setPtr]
      obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨idx, hidx, hmem⟩ := mem_some_l1Slice hlen1 hi (lt_of_lt_of_le hi res.all_covered)
      exact (res.leaf_fields idx hidx a (hia ▸ hmem)).2.1
    root_parent := by simp [F, hroot_not_leaf]
    curTail_parent := fun u hu => by
      have hunl : u ∉ leaves := fun hl => hnot_l1_of_leaf u hl (List.mem_of_mem_tail hu)
      simp [F, hunl]
    leaves_no_children := fun a ha => by simp [F, hnot_l1_of_leaf a ha]
    leaves_lvl := fun a ha => by simp [F, hnot_l1_of_leaf a ha]
    leaves_minIdx := fun i hi => by
      have hmem := List.getElem_mem hi
      have hne_r : leaves[i] ≠ h0.length := by have := res.leaves_lt _ hmem; omega
      simp [F, hne_r, hnot_l1_of_leaf _ hmem, hmem, List.Nodup.idxOf_getElem res.leaves_nodup]
    leaves_parent := fun a ha => by
      obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨idx, hidx, hmem⟩ := mem_some_l1Slice hlen1 hi (lt_of_lt_of_le hi res.all_covered)
      rw [hia] at hmem
      have hlf := res.leaf_fields idx hidx a hmem
      refine ⟨l1Nodes[idx], (hmem_int _).mpr (List.getElem_mem hidx),
        by simp [F, ha, hlf.1], by rw [hch_at idx hidx, List.mem_reverse]; exact hmem,
        by simp [F, List.getElem_mem hidx]⟩
    heap_par := fun u hu => by
      simp only [State.heap_setPtr]
      rcases hu with hl | hint
      · simp [F, hl]
      · have hu_l1 := (hmem_int u).mp hint
        have hunl : u ∉ leaves := fun hl => hnot_l1_of_leaf u hl hu_l1
        simp only [F, hunl, ↓reduceIte]
        exact res.l1_par u hu_l1
    heap_children := fun p hp => by
      simp only [State.heap_setPtr]
      have hp_l1 := (hmem_int p).mp hp
      obtain ⟨idx, hidx, hpeq⟩ := List.mem_iff_getElem.mp hp_l1
      rw [← hpeq, hch_at idx hidx]
      exact res.l1_children idx hidx
    children_nodup := fun p hp => by
      have hp_l1 := (hmem_int p).mp hp
      obtain ⟨idx, hidx, hpeq⟩ := List.mem_iff_getElem.mp hp_l1
      rw [← hpeq, hch_at idx hidx, List.nodup_reverse]
      cases idx with
      | zero => exact res.leaves_nodup.sublist (List.take_sublist _ _)
      | succ idx' =>
        exact (res.leaves_nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
    child_parent := fun p hp c hc => by
      have hp_l1 := (hmem_int p).mp hp
      obtain ⟨idx, hidx, hpeq⟩ := List.mem_iff_getElem.mp hp_l1
      rw [← hpeq, hch_at idx hidx, List.mem_reverse] at hc
      have hc_leaf : c ∈ leaves := by
        cases idx with
        | zero => exact List.mem_of_mem_take hc
        | succ idx' => exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
      have hlf := res.leaf_fields idx hidx c hc
      have hcnr : c ≠ h0.length := by have := res.leaves_lt c hc_leaf; omega
      have hmin_c : F.minIdx c = leaves.idxOf c + 1 := by
        simp [F, hcnr, hnot_l1_of_leaf c hc_leaf, hc_leaf]
      refine ⟨Or.inl hc_leaf, by simp [F, hc_leaf, hlf.1, hpeq], ?_⟩
      rw [hmin_c, ← hpeq]
      cases idx with
      | zero => simp [F, hl1_0]
      | succ idx' =>
        have hne_r : l1Nodes[idx' + 1] ≠ h0.length :=
          hnot_root_tail _ (getElem_mem_tail hidx (by omega))
        simp only [F, hne_r, ↓reduceIte, List.getElem_mem hidx,
          List.Nodup.idxOf_getElem res.l1_nodup]
        exact idxOf_ge_of_mem_l1Slice res.leaves_nodup (by omega) hc
    nonSpine_parent := fun _ hu hnot => absurd hu hnot
    nonSpine_lvl_le := fun u hu => by simp [F, List.mem_of_mem_tail hu]
    nonSpine_deg := fun u hu => by
      have hu_l1 : u ∈ l1Nodes := List.mem_of_mem_tail hu
      obtain ⟨idx, hidx, hueq⟩ := List.mem_iff_getElem.mp hu_l1
      have hne_r : u ≠ h0.length := hnot_root_tail u hu
      have hidx_eq : l1Nodes.idxOf u = idx := by
        rw [← hueq]; exact List.Nodup.idxOf_getElem res.l1_nodup idx hidx
      cases idx with
      | zero => exact absurd (hueq ▸ hl1_0) hne_r
      | succ idx' =>
        rw [← hueq, hch_at (idx' + 1) hidx, List.length_reverse]
        simp only [F, hueq, hne_r, ↓reduceIte, hu_l1, hidx_eq, l1Slice_succ]
        exact List.length_take_le _ _
    spine_lvl := fun t ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simp [F, hroot_mem_l1]
    spine_parent := fun _ ht => by simp at ht
    spine_root_deg := by
      rw [← hl1_0, hch_at 0 hlen1, List.length_reverse, l1Slice_zero]
      exact List.length_take_le _ _
    spine_root_minIdx := by simp [F]
    spine_high_props := fun t ht hne => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; exact absurd rfl hne
    curTail_props := fun idx hidx h1 => by
      simp only [State.heap_setPtr]
      have hne_r : l1Nodes[idx] ≠ h0.length := hnot_root_tail _ (getElem_mem_tail hidx h1)
      have hfl := res.l1_firstLeaf idx hidx h1
      refine ⟨by simp [F, List.getElem_mem hidx], ?_, ?_, ?_⟩
      · simp only [F, hne_r, ↓reduceIte, List.getElem_mem hidx,
          List.Nodup.idxOf_getElem res.l1_nodup, upArrow_one]
      · simpa [upArrow_one] using hfl.1
      · simpa [upArrow_one] using hfl.2
    topo_order := fun i hi c hc => by
      have hm := (hmem_int _).mp (List.getElem_mem hi)
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hm
      rw [← heq, hch_at idx hidx, List.mem_reverse] at hc
      left
      cases idx with
      | zero => exact List.mem_of_mem_take hc
      | succ idx' => exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
    card_budget := by
      have hcard := res.l1_card_bound
      simp only [List.length_append, List.length_tail, List.length_singleton]
      omega
    data_eq := by simp only [State.heap_setPtr]; exact res.data_eq
    ext := by simp only [State.heap_setPtr]; exact res.ext }⟩

/-- Bounded fuel recursion computing exact tree depth from a terminated Phase 2 forest:
spine nodes have depth `F.lvlOf u - 1`, and non-spine/leaf nodes climb `F.parentOf`. -/
private def calcDepth (F : ForestData) (spine : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, u =>
    if u ∈ spine then F.lvlOf u - 1
    else match F.parentOf u with
      | none => 0
      | some p => calcDepth F spine fuel p + 1

/-- Convert a terminated Phase 2 forest (`curLvl.tail = []`) into a `PMTreeRep` together with
`WeakTreeMeta` (topological order, linear size, `2 * upArrowInv (i + 1)` depth bound, and
`27 * (i + 1)` ancestor degree bound). -/
private theorem pmTreeRep_of_phase2Inv {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves curLvl nonSpine spine : List ℕ} {K : ℕ} {F : ForestData}
    {y : State (cmpModel α) pmLayout}
    (inv : Phase2Inv h0 leaves K curLvl nonSpine spine F y) (htail_nil : curLvl.tail = []) :
    ∃ (T : PMTreeRep y.heap leaves) (wtm : WeakTreeMeta y.heap leaves T),
      T.root = h0.length ∧
      wtm.nonSpine = nonSpine ∧
      wtm.spine = spine := by
  have hK1 := inv.k_pos
  have hroot_sp : h0.length ∈ spine := List.mem_of_getLast? inv.spine_last
  have hsp_nd : spine.Nodup := (List.nodup_append.mp inv.internal_nodup).2.1
  have hroot_idx : spine[K - 1]'(by rw [inv.spine_len]; omega) = h0.length := by
    have hgl := inv.spine_last
    have hne : spine ≠ [] := by intro h; rw [h] at hgl; simp at hgl
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hgl
    have hlen : spine.length - 1 = K - 1 := by rw [inv.spine_len]
    simpa [List.getLast_eq_getElem, hlen] using hgl
  have hroot_lvl : F.lvlOf h0.length = 1 := by
    have := inv.spine_lvl (K - 1) (by rw [inv.spine_len]; omega)
    rw [hroot_idx] at this; omega
  have hlvl_le_K (u : ℕ) (hu : u ∈ leaves ∨ u ∈ nonSpine ++ spine) : F.lvlOf u ≤ K := by
    rcases hu with hl | hint
    · rw [inv.leaves_lvl u hl]; omega
    · rcases List.mem_append.mp hint with hns | hsp
      · exact (inv.nonSpine_lvl_le u hns).2
      · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hsp
        rw [← htu, inv.spine_lvl t ht]; omega
  -- Every non-spine node `u` in `leaves ∪ nonSpine` has a parent with `lvlOf p = lvlOf u + 1`
  have hnonsp_step (u : ℕ) (hu : u ∈ leaves ∨ u ∈ nonSpine ++ spine) (hnsp : u ∉ spine) :
      ∃ p, (p ∈ leaves ∨ p ∈ nonSpine ++ spine) ∧
        F.parentOf u = some p ∧ u ∈ F.childrenOf p ∧
        F.lvlOf p = F.lvlOf u + 1 ∧ F.minIdx p ≤ F.minIdx u := by
    rcases hu with hl | hint
    · obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv.leaves_parent u hl
      have hmin := (inv.child_parent p hp_mem u hch).2.2
      exact ⟨p, Or.inr hp_mem, hpar, hch, by rw [inv.leaves_lvl u hl, hlvl], hmin⟩
    · rcases List.mem_append.mp hint with hns | hsp
      · obtain ⟨p, hp_mem, hpar, hch, hlvl⟩ := inv.nonSpine_parent u hns (by rw [htail_nil]; simp)
        have hmin := (inv.child_parent p hp_mem u hch).2.2
        exact ⟨p, Or.inr hp_mem, hpar, hch, hlvl, hmin⟩
      · exact absurd hsp hnsp
  -- Fuel independence & spine-reach invariant for `calcDepth`
  have hdepth_reach : ∀ (d : ℕ) (u : ℕ), (u ∈ leaves ∨ u ∈ nonSpine ++ spine) →
      K - F.lvlOf u ≤ d →
      ∀ (fuel : ℕ), d + 1 ≤ fuel →
        calcDepth F spine fuel u = calcDepth F spine (d + 1) u ∧
        ∃ s ∈ spine, F.lvlOf u ≤ F.lvlOf s ∧ F.minIdx s ≤ F.minIdx u ∧
          calcDepth F spine fuel u = 2 * F.lvlOf s - 1 - F.lvlOf u := by
    intro d
    induction d with
    | zero =>
      intro u hu hle fuel hfuel
      have hfu : fuel = (fuel - 1) + 1 := by omega
      by_cases hus : u ∈ spine
      · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hus
        have hlvl_pos : 1 ≤ F.lvlOf u := by
          rw [← htu, inv.spine_lvl t ht]; rw [inv.spine_len] at ht; omega
        rw [hfu]; simp only [calcDepth, hus, ↓reduceIte]
        exact ⟨trivial, u, hus, le_rfl, le_rfl, by omega⟩
      · obtain ⟨p, hp_mem, _, _, hp_lvl, _⟩ := hnonsp_step u hu hus
        have hp_le := hlvl_le_K p hp_mem
        omega
    | succ d ih =>
      intro u hu hle fuel hfuel
      have hfu : fuel = (fuel - 1) + 1 := by omega
      by_cases hus : u ∈ spine
      · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hus
        have hlvl_pos : 1 ≤ F.lvlOf u := by
          rw [← htu, inv.spine_lvl t ht]; rw [inv.spine_len] at ht; omega
        rw [hfu]; simp only [calcDepth, hus, ↓reduceIte]
        exact ⟨trivial, u, hus, le_rfl, le_rfl, by omega⟩
      · obtain ⟨p, hp_mem, hpar, _, hp_lvl, hp_min⟩ := hnonsp_step u hu hus
        have hple : K - F.lvlOf p ≤ d := by omega
        obtain ⟨heq1, s, hs_sp, hs_lvl, hs_min, hval1⟩ := ih p hp_mem hple (fuel - 1) (by omega)
        have hstep_f : calcDepth F spine fuel u = calcDepth F spine (fuel - 1) p + 1 := by
          conv_lhs => rw [hfu]; simp only [calcDepth, hus, ↓reduceIte, hpar]
        have hstep_d : calcDepth F spine (d + 1 + 1) u = calcDepth F spine (d + 1) p + 1 := by
          simp only [calcDepth, hus, ↓reduceIte, hpar]
        refine ⟨by rw [hstep_f, hstep_d, heq1], s, hs_sp, by omega, le_trans hs_min hp_min, ?_⟩
        rw [hstep_f, hval1]
        have hs_pos : 1 ≤ F.lvlOf s := by
          obtain ⟨t, ht, hts⟩ := List.mem_iff_getElem.mp hs_sp
          rw [← hts, inv.spine_lvl t ht]; rw [inv.spine_len] at ht; omega
        omega
  have hdepth_par (u p : ℕ) (hu : u ∈ leaves ∨ u ∈ nonSpine ++ spine)
      (hp : p ∈ leaves ∨ p ∈ nonSpine ++ spine) (hpar : F.parentOf u = some p) :
      calcDepth F spine (K + 2) u = calcDepth F spine (K + 2) p + 1 := by
    by_cases hus : u ∈ spine
    · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hus
      have ht_lt : t + 1 < spine.length := by
        by_contra hge
        have hteq : t = K - 1 := by have := inv.spine_len; omega
        subst hteq
        rw [hroot_idx] at htu
        rw [← htu, inv.root_parent] at hpar; cases hpar
      have hsp_par := (inv.spine_parent t ht_lt).1
      rw [htu, hpar, Option.some.injEq] at hsp_par
      have hps : p ∈ spine := hsp_par ▸ List.getElem_mem ht_lt
      simp only [calcDepth, hus, hps, ↓reduceIte]
      have hl_u := inv.spine_lvl t ht
      have hl_p := inv.spine_lvl (t + 1) ht_lt
      rw [htu] at hl_u; rw [← hsp_par] at hl_p
      have := inv.spine_len; omega
    · have hstep : calcDepth F spine (K + 2) u = calcDepth F spine (K + 1) p + 1 := by
        simp only [calcDepth, hus, ↓reduceIte, hpar]
      have hfu1 := (hdepth_reach K p hp (by omega) (K + 2) (by omega)).1
      rw [hstep, hfu1]
  have hdisj_leaves : ∀ u ∈ nonSpine ++ spine, u ∉ leaves := fun u hu hl => by
    have h1 := inv.leaves_lt u hl
    have h2 := (inv.internal_bounds u hu).1; omega
  let T : PMTreeRep y.heap leaves := {
    root := h0.length
    nodes := (leaves ++ (nonSpine ++ spine)).toFinset
    parentOf := F.parentOf
    childrenOf := F.childrenOf
    depth := calcDepth F spine (K + 2)
    nodes_lt := fun u hu => by
      rw [List.mem_toFinset, List.mem_append] at hu
      rcases hu with hl | hint
      · exact lt_of_lt_of_le (inv.leaves_lt u hl) inv.ext.1
      · exact (inv.internal_bounds u hint).2
    root_mem := by simp [hroot_sp]
    root_parent := inv.root_parent
    root_depth := by simp [calcDepth, hroot_sp, hroot_lvl]
    leaves_nodup := inv.leaves_nodup
    leaves_mem := fun a ha => by simp [ha]
    leaves_no_children := inv.leaves_no_children
    heap_par := fun u hu => by
      rw [List.mem_toFinset, List.mem_append] at hu
      exact inv.heap_par u hu
    parent_child := fun u hu hne => by
      rw [List.mem_toFinset, List.mem_append] at hu
      by_cases hus : u ∈ spine
      · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hus
        have ht_lt : t + 1 < spine.length := by
          by_contra hge
          have hteq : t = K - 1 := by have := inv.spine_len; omega
          subst hteq; rw [hroot_idx] at htu; exact hne htu.symm
        have hsp_p := inv.spine_parent t ht_lt
        rw [htu] at hsp_p
        refine ⟨spine[t + 1], by simp [List.getElem_mem ht_lt], hsp_p.1, hsp_p.2,
          hdepth_par u spine[t + 1] hu (Or.inr (by simp [List.getElem_mem ht_lt])) hsp_p.1⟩
      · obtain ⟨p, hp_mem, hpar, hch, _, _⟩ := hnonsp_step u hu hus
        refine ⟨p, by simpa using hp_mem, hpar, hch, hdepth_par u p hu hp_mem hpar⟩
    child_parent := fun p hp c hc => by
      rw [List.mem_toFinset, List.mem_append] at hp
      rcases hp with hl | hint
      · rw [inv.leaves_no_children p hl] at hc; cases hc
      · have hcp := inv.child_parent p hint c hc
        exact ⟨by simpa using hcp.1, hcp.2.1, hdepth_par c p hcp.1 (Or.inr hint) hcp.2.1⟩
    children_nodup := fun p hp => by
      rw [List.mem_toFinset, List.mem_append] at hp
      rcases hp with hl | hint
      · rw [inv.leaves_no_children p hl]; exact List.nodup_nil
      · exact inv.children_nodup p hint
    heap_children := fun p hp => by
      rw [List.mem_toFinset, List.mem_append] at hp
      rcases hp with hl | hint
      · rw [inv.leaves_no_children p hl, inv.leaves_child_none p hl]
        exact LinkedList.nil_none _ _
      · exact inv.heap_children p hint
    heap_leafChain := inv.leafChain }
  -- Ancestor `minIdx` monotonicity
  have hanc_minIdx : ∀ u v, v ∈ T.nodes → T.Anc u v → F.minIdx u ≤ F.minIdx v := by
    intro u v hv hanc
    induction hanc with
    | refl => exact le_rfl
    | @step p w hp _ ih =>
      have hwr : w ≠ T.root := by rintro rfl; rw [T.root_parent] at hp; cases hp
      obtain ⟨p', hp'm, hp'eq, hwc, _⟩ := T.parent_child w hv hwr
      rw [hp] at hp'eq; cases Option.some.inj hp'eq
      have hp_int : p ∈ nonSpine ++ spine := by
        have hpm : p ∈ leaves ∨ p ∈ nonSpine ++ spine := by
          simpa [T, List.mem_toFinset, List.mem_append] using hp'm
        rcases hpm with hl | hint
        · change w ∈ F.childrenOf p at hwc
          rw [inv.leaves_no_children p hl] at hwc; cases hwc
        · exact hint
      exact le_trans (ih hp'm) (inv.child_parent p hp_int w hwc).2.2
  refine ⟨T, {
    nonSpine := nonSpine
    spine := spine
    internal_nodup := inv.internal_nodup
    internal_disjoint_leaves := hdisj_leaves
    nodes_eq := fun u => by simp [T]
    nonSpine_chain := by
      have hc := inv.nonSpine_tail.1; rwa [hc.head?_eq] at hc
    spine_chain := inv.spine_chain
    leaves_minLeaf := inv.leaves_minLeaf
    topo_order := inv.topo_order
    internal_card_le := by have := inv.card_budget; omega
    depth_bound := fun i hi => by
      have ha_mem : leaves[i] ∈ leaves := List.getElem_mem hi
      obtain ⟨_, s, hs_sp, _, hs_min, hval⟩ :=
        hdepth_reach K leaves[i] (Or.inl ha_mem) (by omega) (K + 2) (by omega)
      rw [inv.leaves_lvl _ ha_mem, Nat.sub_zero] at hval
      rw [inv.leaves_minIdx i hi] at hs_min
      change calcDepth F spine (K + 2) leaves[i] ≤ 2 * upArrowInv (i + 1)
      rw [hval]
      by_cases hsr : s = h0.length
      · rw [hsr, hroot_lvl]
        have := one_le_upArrowInv (i + 1); omega
      · obtain ⟨t, ht, hts⟩ := List.mem_iff_getElem.mp hs_sp
        have hsp_h := inv.spine_high_props t ht (hts.symm ▸ hsr)
        have hlvl_s := inv.spine_lvl t ht
        rw [hts] at hsp_h hlvl_s
        have hup_le : upArrow 3 (F.lvlOf s) 2 ≤ i + 1 := by
          rw [hlvl_s, ← hsp_h.1]; exact hs_min
        have hlvl_pos : 1 ≤ F.lvlOf s := by rw [hlvl_s]; rw [inv.spine_len] at ht; omega
        have hlt_inv : F.lvlOf s < upArrowInv (i + 1) := by
          by_contra hge; push Not at hge
          have := (upArrowInv_le_iff hlvl_pos).mp hge; omega
        omega
    degree_bound := fun i hi u hanc => by
      have hu_mem : u ∈ T.nodes := T.anc_mem (T.leaves_mem _ (List.getElem_mem hi)) hanc
      have hmin_le : F.minIdx u ≤ i + 1 := by
        simpa [inv.leaves_minIdx i hi] using
          hanc_minIdx u leaves[i] (T.leaves_mem _ (List.getElem_mem hi)) hanc
      have hu_m : u ∈ leaves ∨ u ∈ nonSpine ++ spine := by
        simpa [T, List.mem_toFinset, List.mem_append] using hu_mem
      change (F.childrenOf u).length ≤ 27 * (i + 1)
      rcases hu_m with hl | hint
      · rw [inv.leaves_no_children u hl]; simp
      · rcases List.mem_append.mp hint with hns | hsp
        · have := inv.nonSpine_deg u hns; omega
        · by_cases hur : u = h0.length
          · rw [hur]; have hd := inv.spine_root_deg; split_ifs at hd <;> omega
          · obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hsp
            have hsh := inv.spine_high_props t ht (htu.symm ▸ hur)
            rw [htu] at hsh
            have hd := hsh.2; rw [hsh.1] at hmin_le
            split_ifs at hd <;> omega }, rfl, rfl, rfl⟩

/-- Soundness and `O(m)` instruction bound for Phase 2 (`buildHigherLevelsCode`). -/
theorem wp_buildHigherLevelsCode {h0 : List (Record (cmpModel α) pmLayout)}
    {leaves l1Nodes : List ℕ} {x0 : State (cmpModel α) pmLayout}
    (res : Level1Result h0 leaves l1Nodes x0) :
    WP (buildHigherLevelsCode (α := α)) x0 fun y t =>
      t ≤ 60 * (l1Nodes.length - 1) + 4 ∧
      y.ptr rRoot = some h0.length ∧
      y.ptr rNull = none ∧
      ∃ (T : PMTreeRep y.heap leaves) (wtm : WeakTreeMeta y.heap leaves T),
        T.root = h0.length ∧
        y.ptr rNonSpineHead = wtm.nonSpine.head? ∧
        y.ptr rSpineTail = wtm.spine.head? ∧
        (∀ u ∈ wtm.nonSpine ++ wtm.spine, h0.length ≤ u) ∧
        (∀ a < h0.length, heapData y.heap a dVal = heapData h0 a dVal) ∧
        HeapExtendsOutside {a | a ∈ leaves} h0 y.heap := by
  have hl1_ne : l1Nodes ≠ [] := by
    intro h; have := res.l1_head; rw [h] at this; simp at this
  have hroot_lt : h0.length < x0.heap.length :=
    (res.l1_bounds h0.length (List.mem_of_head? res.l1_head)).2
  have hroot_lvlNext : heapPtr x0.heap h0.length fLvlNext = l1Nodes.tail.head? := by
    cases h : l1Nodes with
    | nil => exact absurd h hl1_ne
    | cons hd tl =>
      have hhd : hd = h0.length := by simpa [h] using res.l1_head
      have hch := res.l1_chain; rw [h, hhd] at hch
      obtain ⟨_, _, htl⟩ := hch.uncons
      exact htl.head?_eq
  refine wp_buildHigherLevelsCode_intro ?_
  refine WP_seq_movePtr_val (v := some h0.length) res.root_reg ?_
  refine WP_seq_loadPtr_val (v := l1Nodes.tail.head?) ptr_setPtr_self
    (by simp [State.heap_setPtr, hroot_lt]) (by simp [State.heap_setPtr, hroot_lvlNext]) ?_
  obtain ⟨F0, hinv0⟩ := phase2Inv_of_level1Result res
  refine (wp_buildHigherLevelsWhile (l1Nodes.length - 1) 1 l1Nodes l1Nodes.tail [h0.length] F0 _
    le_rfl hinv0).mono ?_
  rintro y t ⟨ht, K, curFin, nonSpineFin, spineFin, F', hfin_nil, invFin⟩
  obtain ⟨T, hmeta, hroot, hns_eq, hsp_eq⟩ := pmTreeRep_of_phase2Inv invFin hfin_nil
  exact ⟨by omega, invFin.root_reg, invFin.null_reg, T, hmeta, hroot,
    hns_eq ▸ invFin.nonSpine_tail.1.head?_eq, hsp_eq ▸ invFin.spineTail_reg,
    fun u hu => (invFin.internal_bounds u (hns_eq ▸ hsp_eq ▸ hu)).1, invFin.data_eq, invFin.ext⟩

/-- Full `WP` specification and `O(m)` worst-case instruction bound for Lemma 7
(`buildWeakTreeCode`): given `m` leaves linked along `fLeafNext` from `rLeafHead`, constructs a
weak index tree with `PMTreeRep` and `WeakTreeMeta` in `≤ 99 * m + 344` instructions. -/
theorem wp_buildWeakTreeCode {x0 : State (cmpModel α) pmLayout} {leaves : List ℕ}
    (hhead : x0.ptr rLeafHead = leaves.head?)
    (hchain : LinkedList x0.heap fLeafNext leaves.head? leaves)
    (hnodup : leaves.Nodup) :
    WP (buildWeakTreeCode (α := α)) x0 fun y t =>
      t ≤ 99 * leaves.length + 344 ∧
      y.ptr rRoot = some x0.heap.length ∧
      y.ptr rNull = none ∧
      ∃ (T : PMTreeRep y.heap leaves) (wtm : WeakTreeMeta y.heap leaves T),
        T.root = x0.heap.length ∧
        y.ptr rNonSpineHead = wtm.nonSpine.head? ∧
        y.ptr rSpineTail = wtm.spine.head? ∧
        (∀ u ∈ wtm.nonSpine ++ wtm.spine, x0.heap.length ≤ u) ∧
        (∀ a < x0.heap.length, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
        HeapExtendsOutside {a | a ∈ leaves} x0.heap y.heap := by
  refine wp_buildWeakTreeCode_intro ?_
  refine WP_seq_bind (wp_buildLevel1Code hhead hchain hnodup) ?_
  rintro x1 t1 ⟨ht1, l1Nodes, hres⟩
  refine (wp_buildHigherLevelsCode hres).mono ?_
  rintro y t2 ⟨ht2, hr, hn, T, hmeta, hroot, hns, hsp, hge, hdat, hext⟩
  have hcard := hres.l1_card_bound
  exact ⟨by omega, hr, hn, T, hmeta, hroot, hns, hsp, hge, hdat, hext⟩

/-- **Lemma 7 (`lemm:tree_weak`, `main.tex:439-445`)**: on a comparison-only pointer machine, given
a singly-linked list of `m` leaf records along `fLeafNext` starting at `rLeafHead`, the flat
assembled program `(buildWeakTreeCode (α := α)).program` halts in `≤ 99 * m + 345 = O(m)`
instructions and constructs a rooted tree `T` with those `m` leaves (rooted at `rRoot`) such that:

1. For every `1`-indexed leaf `i + 1` (`0 ≤ i < m`), its depth is
   `≤ 2 * Nat.inverseAckermann (i + 1) + 8 = O(α(i + 1))`.
2. Every node `u` on the root-to-leaf path of leaf `i + 1` has `≤ 27 * (i + 1) = O(i + 1)` children.
3. All pre-existing non-leaf records and all leaf data keys are preserved. -/
theorem lemma_tree_weak {x0 : State (cmpModel α) pmLayout} {leaves : List ℕ}
    (hpc : x0.pc = 0)
    (hhead : x0.ptr rLeafHead = leaves.head?)
    (hchain : LinkedList x0.heap fLeafNext leaves.head? leaves)
    (hnodup : leaves.Nodup) :
    ∃ (y : State (cmpModel α) pmLayout) (time : ℕ) (T : PMTreeRep y.heap leaves),
      time ≤ 99 * leaves.length + 345 ∧
      Executes (buildWeakTreeCode (α := α)).program x0
        { y with pc := (buildWeakTreeCode (α := α)).size } time ∧
      y.ptr rRoot = some T.root ∧
      (∀ i (hi : i < leaves.length),
        T.depth leaves[i] ≤ 2 * Nat.inverseAckermann (i + 1) + 8) ∧
      (∀ i (hi : i < leaves.length), ∀ u, T.Anc u leaves[i] →
        (T.childrenOf u).length ≤ 27 * (i + 1)) ∧
      (∀ a < x0.heap.length, heapData y.heap a dVal = heapData x0.heap a dVal) ∧
      HeapExtendsOutside {a | a ∈ leaves} x0.heap y.heap := by
  have hwp := wp_buildWeakTreeCode hhead hchain hnodup
  obtain ⟨y, hexec, hr, _, T, hmeta, hroot, _, _, _, hdat, hext⟩ :=
    Cslib.Program.WP.exists_execWithin hwp
  obtain ⟨time, htime, hrun⟩ := ExecWithin.executes hexec hpc
  refine ⟨y, time, T, htime, hrun, hroot ▸ hr, ?_, hmeta.degree_bound, hdat, hext⟩
  intro i hi
  have hd := hmeta.depth_bound i hi
  have hinv := upArrowInv_le_inverseAckermann_add (i + 1)
  omega

end Phase2Final

end Papers.arxiv_2604_24134

