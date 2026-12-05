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

public import Papers.arxiv_2604_24134.BufferedFibInsert
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Buffered Fibonacci Heap Slot Collection Verification

Weakest-precondition verification of lockstep rank-slot collection (`wp_fibCollectSlotsCode`),
restoring `SlotsEmpty` and reconstructing `FibForest.Rep` with an empty `newTrees` buffer.

## Main results

* `Papers.arxiv_2604_24134.wp_fibCollectSlotsCode`
-/

public section

namespace Papers.arxiv_2604_24134

open Cslib.PointerMachine FibPM

section FibCollect

variable {α : Type} [LinearOrder α]

/-- Collect all surviving roots from global rank slots `G_0..G_D` (using `rFibHdr[fHdrLimHead]` as
unary bound of length `D + 1`), clear every slot back to `none`, rebuild `fHdrCons`/`fHdrMin`,
and reset `fHdrNew := none`, `fHdrLimCur := fHdrLimHead`. -/
@[expose] def fibCollectSlotsCode : Code (cmpModel α) pmLayout := pm[
  rFibCons ← null;
  rFibMin ← null;
  rFibRk ← rFibG0;
  rFibLim ← rFibHdr[fHdrLimHead];
  while rFibLim ≠ rFibNull do [
    rFibSlot ← rFibRk[fGRankSlot];
    if rFibSlot ≠ rFibNull then [
      rFibRk[fGRankSlot] ← rFibNull;
      rFibSlot[fFibNext] ← rFibCons;
      rFibCons ← rFibSlot;
      if rFibMin = rFibNull then [
        rFibMin ← rFibSlot ]
      else [
        dFibTmp0 := rFibSlot[fFibVal];
        dFibTmp1 := rFibMin[fFibVal];
        if cmpLt dFibTmp0 dFibTmp1 then [
          rFibMin ← rFibSlot ] ] ];
    rFibRk ← rFibRk[fGRankNext];
    rFibLim ← rFibLim[fLimNext] ];
  rFibHdr[fHdrCons] ← rFibCons;
  rFibHdr[fHdrNew] ← rFibNull;
  rFibHdr[fHdrMin] ← rFibMin;
  rFibLim ← rFibHdr[fHdrLimHead];
  rFibHdr[fHdrLimCur] ← rFibLim ]

/-! ### `wp_fibCollectSlotsCode` -/

/-- `fibCollectSlotsCode` scans slots `0..D` in lockstep with the unary limit list
`hdr[fHdrLimHead]`, clears all slots back to `SlotsEmpty`, links the surviving roots into
`hdr[fHdrCons]` while finding `hdr[fHdrMin]`, resets `hdr[fHdrNew] := none` and
`hdr[fHdrLimCur] := hdr[fHdrLimHead]`, and produces a valid `FibForest.Rep` with `newTrees = []`
in `≤ 18 * (D + 1) + 12` instructions. -/
theorem wp_fibCollectSlotsCode {D hdr : ℕ} {limNodes rankNodes : List ℕ}
    {slots : Fin (D + 1) → Option (FibTree α)} {x0 : State (cmpModel α) pmLayout}
    (hs : SlotState D rankNodes slots x0.heap)
    (hhdr_lt : hdr < x0.heap.length)
    (hlim_len : limNodes.length = D + 1) (hlim_nd : limNodes.Nodup)
    (hlim_ll : LinkedList x0.heap fLimNext (heapPtr x0.heap hdr fHdrLimHead) limNodes)
    (hhdr_ndata : hdr ∉ slotAddrs slots)
    (hhdr_nlim : hdr ∉ limNodes)
    (hhdr_nrk : hdr ∉ rankNodes)
    (hlim_disj_data : ∀ l ∈ limNodes, l ∉ slotAddrs slots)
    (hlim_disj_rk : ∀ l ∈ limNodes, l ∉ rankNodes)
    (hnull : x0.ptr rFibNull = none)
    (hhdr : x0.ptr rFibHdr = some hdr)
    (hg0 : x0.ptr rFibG0 = rankNodes.head?) :
    WP (fibCollectSlotsCode (α := α)) x0 fun y n =>
      ∃ F' : FibForest α,
        n ≤ 18 * (D + 1) + 12 ∧
        y.heap.length = x0.heap.length ∧
        (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 9 ∨ 18 ≤ r.1) → y.ptr r = x0.ptr r) ∧
        F'.maxDeg = D ∧
        F'.newTrees = [] ∧
        F'.consTrees.Perm (slotTrees slots) ∧
        F'.allAddrs.Perm (slotAddrs slots) ∧
        F'.allEntries.Perm (slotEntries slots) ∧
        F'.size = slotSize slots ∧
        F'.totalMarked = slotMarked slots ∧
        F'.Rep hdr limNodes rankNodes y.heap ∧
        RankChain y.heap rankNodes ∧
        SlotsEmpty y.heap rankNodes ∧
        (∀ b, b ≠ hdr → b ∉ slotAddrs slots → b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
        (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
          f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
        (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
  have hrc_cap := hs.rank_cap
  have hlim_sub (i : ℕ) (hi : i ≤ D + 1) (rem : List ℕ) (hrem : rem = limNodes.drop i) :
      ∀ l ∈ rem, l ∈ limNodes := fun l hl => by
    rw [hrem] at hl; exact List.mem_of_mem_drop hl
  -- Helper: `remSlots i` keeps slots `d ≥ i` and clears `d < i`.
  let remSlots : ℕ → Fin (D + 1) → Option (FibTree α) :=
    fun i d => if i ≤ d.1 then slots d else none
  have hrem_zero : remSlots 0 = slots := by
    funext d; simp [remSlots]
  have hrem_top : remSlots (D + 1) = fun _ => none := by
    funext d; simp [remSlots, show ¬ D + 1 ≤ d.1 by omega]
  have hrem_step (i : ℕ) (hi : i < D + 1) :
      remSlots i = Function.update (remSlots (i + 1)) ⟨i, hi⟩ (slots ⟨i, hi⟩) := by
    funext d
    by_cases hdi : d = ⟨i, hi⟩
    · subst hdi; simp [remSlots]
    · have hne : d.1 ≠ i := fun h => hdi (Fin.ext h)
      rw [Function.update_of_ne hdi]
      dsimp only [remSlots]
      have hiff : (i ≤ d.1) ↔ (i + 1 ≤ d.1) := by omega
      by_cases h : i ≤ d.1
      · simp [h, hiff.mp h]
      · simp [h, show ¬ i + 1 ≤ d.1 by omega]
  have hrem_none (i : ℕ) (hi : i < D + 1) : remSlots (i + 1) ⟨i, hi⟩ = none := by
    simp [remSlots]
  have hloop : ∀ (k i : ℕ) (acc : List (FibTree α)) (minOpt : Option ℕ)
      (x : State (cmpModel α) pmLayout),
      (hik : i + k = D + 1) →
      x.heap.length = x0.heap.length →
      x.ptr rFibNull = none →
      x.ptr rFibRk = some (rankNodes[i]'(by omega)) →
      x.ptr rFibLim = (limNodes.drop i).head? →
      x.ptr rFibCons = (acc.map FibTree.rootAddr).head? →
      x.ptr rFibMin = minOpt →
      LinkedList x.heap fLimNext (limNodes.drop i).head? (limNodes.drop i) →
      LinkedList x.heap fFibNext (acc.map FibTree.rootAddr).head? (acc.map FibTree.rootAddr) →
      SlotState D rankNodes (remSlots i) x.heap →
      (acc ++ slotTrees (remSlots i)).Perm (slotTrees slots) →
      (∀ t ∈ acc, t.Rep x.heap rankNodes none) →
      (match minOpt with
        | none => acc = []
        | some m => ∃ tm ∈ acc, tm.rootAddr = m ∧ ∀ t ∈ acc, tm.rootKey ≤ t.rootKey) →
      (∀ b, b ∉ slotAddrs slots → b ∉ rankNodes → x.heap[b]? = x0.heap[b]?) →
      (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
        f ≠ fFibRank → f ≠ fFibMark → heapPtr x.heap b f = heapPtr x0.heap b f) →
      (∀ b df, heapData x.heap b df = heapData x0.heap b df) →
      WP (.loopUntil (.ptrEq rFibLim rFibNull)
          (pm[ rFibSlot ← rFibRk[fGRankSlot];
               if rFibSlot ≠ rFibNull then [
                 rFibRk[fGRankSlot] ← rFibNull;
                 rFibSlot[fFibNext] ← rFibCons;
                 rFibCons ← rFibSlot;
                 if rFibMin = rFibNull then [
                   rFibMin ← rFibSlot ]
                 else [
                   dFibTmp0 := rFibSlot[fFibVal];
                   dFibTmp1 := rFibMin[fFibVal];
                   if cmpLt dFibTmp0 dFibTmp1 then [
                     rFibMin ← rFibSlot ] ] ];
               rFibRk ← rFibRk[fGRankNext];
               rFibLim ← rFibLim[fLimNext] ])) x fun y n =>
        ∃ (acc' : List (FibTree α)) (minOpt' : Option ℕ),
          n ≤ 18 * k + 1 ∧
          y.heap.length = x0.heap.length ∧
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 9 ∨ 18 ≤ r.1) → y.ptr r = x.ptr r) ∧
          y.ptr rFibCons = (acc'.map FibTree.rootAddr).head? ∧
          y.ptr rFibMin = minOpt' ∧
          LinkedList y.heap fFibNext (acc'.map FibTree.rootAddr).head?
            (acc'.map FibTree.rootAddr) ∧
          acc'.Perm (slotTrees slots) ∧
          (∀ t ∈ acc', t.Rep y.heap rankNodes none) ∧
          (match minOpt' with
            | none => acc' = []
            | some m => ∃ tm ∈ acc', tm.rootAddr = m ∧ ∀ t ∈ acc', tm.rootKey ≤ t.rootKey) ∧
          RankChain y.heap rankNodes ∧
          SlotsEmpty y.heap rankNodes ∧
          (∀ b, b ∉ slotAddrs slots → b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
          (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
            f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
          (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
    intro k
    induction k with
    | zero =>
      intro i acc minOpt x hik hxlen hnu _ hlim hcons hmin _ hcons_ll hs_i hperm hacc_rep hmin_sp
        hoth hfld hdat
      have hi_eq : i = D + 1 := by omega
      subst hi_eq
      have hdrop_nil : limNodes.drop (D + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hlim_none : x.ptr rFibLim = none := by rw [hlim, hdrop_nil]; rfl
      refine Cslib.Program.WP.loopUntil_exit (by simp [pm_simps, hlim_none, hnu]) ?_
      have hacc_perm : acc.Perm (slotTrees slots) := by
        simpa [hrem_top, slotTrees_eq_filterMap_finRange] using hperm
      have hse : SlotsEmpty x.heap rankNodes := by
        intro g hg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
        by_cases hjd : j < D + 1
        · have hsp := hs_i.slot_spec ⟨j, hjd⟩
          dsimp only [remSlots] at hsp
          simp only [show ¬ D + 1 ≤ j by omega, ↓reduceIte] at hsp
          exact hsp
        · exact hs_i.high_empty j hj (by omega)
      exact ⟨acc, minOpt, by omega, hxlen, fun _ _ => rfl, hcons, hmin, hcons_ll, hacc_perm,
        hacc_rep, hmin_sp, hs_i.rc, hse, hoth, hfld, hdat⟩
    | succ k ih =>
      intro i acc minOpt x hik hxlen hnu hrk hlim hcons hmin hlim_i hcons_ll hs_i hperm hacc_rep
        hmin_sp hoth hfld hdat
      cases x with
      | mk pcx ptrx datax heapx =>
      dsimp only at *
      have hi_lt : i < D + 1 := by omega
      have hlim_drop_cons : limNodes.drop i =
          (limNodes[i]'(by omega)) :: limNodes.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hlim_drop_cons] at hlim hlim_i
      simp only [List.head?_cons] at hlim hlim_i
      obtain ⟨_, hli_lt, hlim_tl⟩ := hlim_i.uncons
      have hli_next : heapPtr heapx (limNodes[i]'(by omega)) fLimNext =
          (limNodes.drop (i + 1)).head? := hlim_tl.head?_eq
      set gi := rankNodes[i]'(by omega)
      have hgi_mem : gi ∈ rankNodes := List.getElem_mem (by omega)
      have hgi_lt : gi < heapx.length := hs_i.rc.dll.mem_lt gi hgi_mem
      have hgi_next : heapPtr heapx gi fGRankNext = some (rankNodes[i + 1]'(by omega)) := by
        rw [hs_i.rc.dll.getElem_next i (by omega), List.getElem?_eq_getElem (by omega)]
      refine Cslib.Program.WP.loopUntil_iter (by simp [pm_simps, hlim, hnu]) ?_
      refine WP_seq_loadPtr_flat (a := gi) (v := heapPtr heapx gi fGRankSlot) hrk hgi_lt rfl ?_
      -- Shared tail: `rFibRk ← rFibRk[fGRankNext]; rFibLim ← rFibLim[fLimNext]; ih`
      have hstep_tail : ∀ (acc1 : List (FibTree α)) (min1 : Option ℕ)
          (ptr1 : Fin pmLayout.ptrRegs → Pointer)
          (data1 : Fin pmLayout.dataRegs → (cmpModel α).Value)
          (h1 : List (Record (cmpModel α) pmLayout)),
          h1.length = x0.heap.length →
          (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 9 ∨ 18 ≤ r.1) → ptr1 r = ptrx r) →
          ptr1 rFibRk = some gi →
          ptr1 rFibLim = some (limNodes[i]'(by omega)) →
          ptr1 rFibCons = (acc1.map FibTree.rootAddr).head? →
          ptr1 rFibMin = min1 →
          LinkedList h1 fFibNext (acc1.map FibTree.rootAddr).head? (acc1.map FibTree.rootAddr) →
          SlotState D rankNodes (remSlots (i + 1)) h1 →
          (acc1 ++ slotTrees (remSlots (i + 1))).Perm (slotTrees slots) →
          (∀ t ∈ acc1, t.Rep h1 rankNodes none) →
          (match min1 with
            | none => acc1 = []
            | some m => ∃ tm ∈ acc1, tm.rootAddr = m ∧ ∀ t ∈ acc1, tm.rootKey ≤ t.rootKey) →
          (∀ b, b ∉ slotAddrs slots → b ∉ rankNodes → h1[b]? = x0.heap[b]?) →
          (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
            f ≠ fFibRank → f ≠ fFibMark → heapPtr h1 b f = heapPtr x0.heap b f) →
          (∀ b df, heapData h1 b df = heapData x0.heap b df) →
          WP (pm[ rFibRk ← rFibRk[fGRankNext]; rFibLim ← rFibLim[fLimNext] ])
              ⟨pcx, ptr1, data1, h1⟩ fun y1 n1 =>
            WP (.loopUntil (.ptrEq rFibLim rFibNull)
              (pm[ rFibSlot ← rFibRk[fGRankSlot];
                   if rFibSlot ≠ rFibNull then [
                     rFibRk[fGRankSlot] ← rFibNull;
                     rFibSlot[fFibNext] ← rFibCons;
                     rFibCons ← rFibSlot;
                     if rFibMin = rFibNull then [
                       rFibMin ← rFibSlot ]
                     else [
                       dFibTmp0 := rFibSlot[fFibVal];
                       dFibTmp1 := rFibMin[fFibVal];
                       if cmpLt dFibTmp0 dFibTmp1 then [
                         rFibMin ← rFibSlot ] ] ];
                   rFibRk ← rFibRk[fGRankNext];
                   rFibLim ← rFibLim[fLimNext] ])) y1 fun y n2 =>
              ∃ (acc' : List (FibTree α)) (minOpt' : Option ℕ),
                (n1 + n2) ≤ 18 * k + 3 ∧
                y.heap.length = x0.heap.length ∧
                (∀ r : Fin pmLayout.ptrRegs, (r.1 ≤ 9 ∨ 18 ≤ r.1) → y.ptr r = ptrx r) ∧
                y.ptr rFibCons = (acc'.map FibTree.rootAddr).head? ∧
                y.ptr rFibMin = minOpt' ∧
                LinkedList y.heap fFibNext (acc'.map FibTree.rootAddr).head?
                  (acc'.map FibTree.rootAddr) ∧
                acc'.Perm (slotTrees slots) ∧
                (∀ t ∈ acc', t.Rep y.heap rankNodes none) ∧
                (match minOpt' with
                  | none => acc' = []
                  | some m => ∃ tm ∈ acc', tm.rootAddr = m ∧
                      ∀ t ∈ acc', tm.rootKey ≤ t.rootKey) ∧
                RankChain y.heap rankNodes ∧
                SlotsEmpty y.heap rankNodes ∧
                (∀ b, b ∉ slotAddrs slots → b ∉ rankNodes → y.heap[b]? = x0.heap[b]?) ∧
                (∀ b f, f ≠ fFibPar → f ≠ fFibChild → f ≠ fFibNext → f ≠ fFibPrev →
                  f ≠ fFibRank → f ≠ fFibMark → heapPtr y.heap b f = heapPtr x0.heap b f) ∧
                (∀ b df, heapData y.heap b df = heapData x0.heap b df) := by
        intro acc1 min1 ptr1 data1 h1 hlen1 hreg1 hrk1 hlim1 hcons1 hmin1 hcons1_ll hs1
          hperm1 hacc1_rep hmin1_sp h1oth h1fld h1dat
        have hgi_next1 : heapPtr h1 gi fGRankNext = some (rankNodes[i + 1]'(by omega)) := by
          rw [hs1.rc.dll.getElem_next i (by omega), List.getElem?_eq_getElem (by omega)]
        have hli_mem : limNodes[i]'(by omega) ∈ limNodes := List.getElem_mem (by omega)
        have hli_eq : h1[limNodes[i]'(by omega)]? = heapx[limNodes[i]'(by omega)]? :=
          (h1oth _ (hlim_disj_data _ hli_mem) (hlim_disj_rk _ hli_mem)).trans
            (hoth _ (hlim_disj_data _ hli_mem) (hlim_disj_rk _ hli_mem)).symm
        have hli_next1 : heapPtr h1 (limNodes[i]'(by omega)) fLimNext =
            (limNodes.drop (i + 1)).head? := by
          rw [heapPtr_congr (hli_eq)]; exact hli_next
        refine WP_seq_loadPtr_flat (a := gi) (v := some (rankNodes[i + 1]'(by omega)))
          hrk1 (by omega) hgi_next1 ?_
        refine WP_loadPtr_flat (a := limNodes[i]'(by omega)) (v := (limNodes.drop (i + 1)).head?)
          ((Function.update_of_ne (by decide) _ _).trans hlim1) (by omega) hli_next1 ?_
        let x2 : State (cmpModel α) pmLayout :=
          ⟨pcx, Function.update (Function.update ptr1 rFibRk (some (rankNodes[i + 1]'(by omega))))
            rFibLim (limNodes.drop (i + 1)).head?, data1, h1⟩
        have hlim_tl1 : LinkedList h1 fLimNext (limNodes.drop (i + 1)).head?
            (limNodes.drop (i + 1)) := by
          refine (by rwa [← hli_next] : LinkedList heapx fLimNext (limNodes.drop (i + 1)).head?
            (limNodes.drop (i + 1))).transport (fun b hb => ?_) (by omega)
          have hbl : b ∈ limNodes := List.mem_of_mem_drop hb
          exact (h1oth b (hlim_disj_data b hbl) (hlim_disj_rk b hbl)).trans
            (hoth b (hlim_disj_data b hbl) (hlim_disj_rk b hbl)).symm
        refine (ih (i + 1) acc1 min1 x2 (by omega) hlen1
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), hreg1 rFibNull (by decide)]; exact hnu)
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide), Function.update_self])
          (by dsimp only [x2]; rw [Function.update_self])
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hcons1)
          (by dsimp only [x2]; rw [Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hmin1)
          hlim_tl1 hcons1_ll hs1 hperm1 hacc1_rep hmin1_sp h1oth h1fld h1dat).mono ?_
        rintro y n2 ⟨acc', minOpt', hn2, hylen, hyreg, hyrest⟩
        refine ⟨acc', minOpt', by omega, hylen,
          fun r hr => by
            rw [hyreg r hr]; dsimp only [x2]
            have h1' : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
            have h2' : r ≠ rFibRk := by intro h; subst h; rcases hr with h | h <;> simp at h
            rw [Function.update_of_ne h1', Function.update_of_ne h2', hreg1 r hr],
          hyrest⟩
      let di : Fin (D + 1) := ⟨i, hi_lt⟩
      have hsp_i := hs_i.slot_spec di
      have hrem_i_di : remSlots i di = slots di := by simp [remSlots, di]
      rw [hrem_i_di] at hsp_i
      cases hsi : slots di with
      | none =>
        rw [hsi] at hsp_i
        have hgi_slot_none : heapPtr heapx gi fGRankSlot = none := hsp_i
        have hrem_eq : remSlots (i + 1) = remSlots i := by
          funext d
          rw [hrem_step i hi_lt, show slots ⟨i, hi_lt⟩ = none from hsi]
          by_cases hdi : d = ⟨i, hi_lt⟩
          · subst hdi; simp [hrem_none i hi_lt]
          · simp [Function.update_of_ne hdi]
        rw [hgi_slot_none]
        refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_pos (by
          simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rFibNull ≠
            rFibSlot), hnu]) (Cslib.Program.WP.skip ?_))
        refine (hstep_tail acc minOpt
          (Function.update ptrx rFibSlot none) datax heapx hxlen
          (fun r hr => Function.update_of_ne
            (by intro h; subst h; rcases hr with h | h <;> simp at h) _ _)
          ((Function.update_of_ne (by decide) _ _).trans hrk)
          ((Function.update_of_ne (by decide) _ _).trans hlim)
          ((Function.update_of_ne (by decide) _ _).trans hcons)
          ((Function.update_of_ne (by decide) _ _).trans hmin)
          hcons_ll (hrem_eq ▸ hs_i) (hrem_eq ▸ hperm) hacc_rep hmin_sp hoth hfld hdat).mono
            fun y1 n1 hwp2 => hwp2.mono ?_
        rintro y n2 ⟨acc', minOpt', hn2, hrest⟩
        exact ⟨acc', minOpt', by omega, hrest⟩
      | some t =>
        rw [hsi] at hsp_i
        obtain ⟨ht_slot, ht_unm, ht_ho, ht_val, ht_deg, ht_rep⟩ := hsp_i
        have hgi_slot_some : heapPtr heapx gi fGRankSlot = some t.rootAddr := ht_slot
        have hstep_perm : (slotTrees (remSlots i)).Perm (t :: slotTrees (remSlots (i + 1))) := by
          rw [hrem_step i hi_lt, hsi]
          exact slotTrees_update_of_none (remSlots (i + 1)) di t (hrem_none i hi_lt)
        have hacc_t_perm : ((t :: acc) ++ slotTrees (remSlots (i + 1))).Perm (slotTrees slots) := by
          refine List.Perm.trans ?_ ((hstep_perm.symm.append_left _).trans hperm)
          simp only [List.cons_append]
          exact List.perm_middle.symm
        have hnd_all : ((t :: acc) ++ slotTrees (remSlots (i +
          1))).flatMap FibTree.addrs |>.Nodup :=
          (perm_flatMap FibTree.addrs hacc_t_perm).nodup_iff.mpr hs.addrs_nodup
        simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
          List.nodup_append] at hnd_all
        obtain ⟨ht_nd, ⟨hacc_nd, hsl1_nd, _⟩, ht_disj_rest⟩ := hnd_all
        have ht_disj_acc : ∀ a ∈ t.addrs, a ∉ acc.flatMap FibTree.addrs := fun a ha hm =>
          ht_disj_rest a ha a (List.mem_append_left _ hm) rfl
        have ht_disj_sl1 : ∀ a ∈ t.addrs, a ∉ slotAddrs (remSlots (i + 1)) := fun a ha hm =>
          ht_disj_rest a ha a (List.mem_append_right _ hm) rfl
        have ht_in_slots : ∀ a ∈ t.addrs, a ∈ slotAddrs slots := fun a ha =>
          (perm_flatMap FibTree.addrs hacc_t_perm).mem_iff.mp (by
            simp only [List.cons_append, List.flatMap_cons, List.mem_append]; exact Or.inl ha)
        have ht_disj_rk : ∀ g ∈ rankNodes, g ∉ t.addrs := fun g hg ha =>
          hs.rank_disj g hg (ht_in_slots g ha)
        have ht_lt : t.rootAddr < heapx.length := by
          cases t with | node a k m cs => rw [FibTree.rep_node_iff] at ht_rep; exact ht_rep.1
        have ht_val_eq : heapData heapx t.rootAddr fFibVal = (t.rootKey : WithTop α) := by
          cases t with | node a k m cs => rw [FibTree.rep_node_iff] at ht_rep; exact ht_rep.2.1
        rw [hgi_slot_some]
        refine Cslib.Program.WP.seq (Cslib.Program.WP.branch_neg (by
          simp [pm_simps, Function.update_self, Function.update_of_ne (by decide : rFibNull ≠
            rFibSlot), hnu]) ?_)
        let ptr1 := Function.update ptrx rFibSlot (some t.rootAddr)
        refine WP_seq_storePtr_flat (a := gi) (v := none)
          ((Function.update_of_ne (by decide) _ _).trans hrk)
          ((Function.update_of_ne (by decide) _ _).trans hnu) ?_
        refine WP_seq_storePtr_flat (a := t.rootAddr) (v := (acc.map FibTree.rootAddr).head?)
          (Function.update_self ..)
          ((Function.update_of_ne (by decide) _ _).trans hcons) ?_
        refine WP_seq_movePtr_flat (v := some t.rootAddr) (Function.update_self ..) ?_
        set h1 := setHeapPtr (setHeapPtr heapx gi fGRankSlot none) t.rootAddr fFibNext
          (acc.map FibTree.rootAddr).head?
        have hlen1 : h1.length = x0.heap.length := by simp [h1, hxlen]
        have hget1_ne (b : ℕ) (hbt : b ≠ t.rootAddr) (hbg : b ≠ gi) : h1[b]? = heapx[b]? := by
          rw [getElem?_setHeapPtr_ne _ hbt.symm, getElem?_setHeapPtr_ne _ hbg.symm]
        have h1_oth (b : ℕ) (hbs : b ∉ slotAddrs slots) (hbrk : b ∉ rankNodes) :
            h1[b]? = x0.heap[b]? :=
          (hget1_ne b (fun h => hbs (ht_in_slots _ (h ▸ t.rootAddr_mem_addrs)))
            (fun h => hbrk (h ▸ hgi_mem))).trans (hoth b hbs hbrk)
        have h1_fld (b : ℕ) (f : Fin pmLayout.ptrFields) (hf0 : f ≠ fFibPar) (hf1 : f ≠ fFibChild)
            (hf2 : f ≠ fFibNext) (hf3 : f ≠ fFibPrev) (hf4 : f ≠ fFibRank) (hf5 : f ≠ fFibMark) :
            heapPtr h1 b f = heapPtr x0.heap b f := by
          simp only [h1]
          rw [heapPtr_setHeapPtr_ne_field _ _ _ hf2, heapPtr_setHeapPtr_ne_field _ _ _ hf2]
          exact hfld b f hf0 hf1 hf2 hf3 hf4 hf5
        have h1_dat (b : ℕ) (df : Fin pmLayout.dataFields) : heapData h1 b df =
          heapData x0.heap b df := by
          simp only [h1, heapData_setHeapPtr]; exact hdat b df
        have hcons1_ll : LinkedList h1 fFibNext (some t.rootAddr)
            (t.rootAddr :: acc.map FibTree.rootAddr) := by
          refine LinkedList.cons (by omega) ?_
          rw [heapPtr_setHeapPtr_self _ (by simp [ht_lt])]
          refine hcons_ll.transport (fun b hb => ?_) (by omega)
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
          have hba : q.rootAddr ∈ acc.flatMap FibTree.addrs :=
            List.mem_flatMap.mpr ⟨q, hq, q.rootAddr_mem_addrs⟩
          have hne_t : q.rootAddr ≠ t.rootAddr := fun h =>
            ht_disj_acc t.rootAddr t.rootAddr_mem_addrs (h ▸ hba)
          have hne_g : q.rootAddr ≠ gi := fun h => by
            have hqs : q.rootAddr ∈ slotAddrs slots :=
              (perm_flatMap FibTree.addrs hacc_t_perm).mem_iff.mp (by
                simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
                  List.mem_append]; exact Or.inr (Or.inl hba))
            exact hs.rank_disj gi hgi_mem (h ▸ hqs)
          exact hget1_ne _ hne_t hne_g
        have hrc1 : RankChain h1 rankNodes := by
          refine ⟨hs_i.rc.ne_nil, hs_i.rc.nodup, hs_i.rc.dll.transport (by omega) ?_ ?_⟩
          · intro b hb
            have hne_t : b ≠ t.rootAddr := fun h => ht_disj_rk b hb (h ▸ t.rootAddr_mem_addrs)
            simp only [h1]
            rw [heapPtr_setHeapPtr_ne_addr _ hne_t, heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
          · intro b hb
            have hne_t : b ≠ t.rootAddr := fun h => ht_disj_rk b hb (h ▸ t.rootAddr_mem_addrs)
            simp only [h1]
            rw [heapPtr_setHeapPtr_ne_addr _ hne_t, heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        have hs1 : SlotState D rankNodes (remSlots (i + 1)) h1 := by
          refine ⟨hrc_cap, hrc1, hsl1_nd, fun g hg hm => hs.rank_disj g hg (by
            exact (perm_flatMap FibTree.addrs hacc_t_perm).mem_iff.mp (by
              simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
                List.mem_append]; exact Or.inr (Or.inr hm))), ?_, ?_⟩
          · intro d'
            have hgd'_mem : rankNodes[d'.1]'(by omega) ∈ rankNodes := List.getElem_mem (by omega)
            have hgd'_nt : rankNodes[d'.1]'(by omega) ≠ t.rootAddr :=
              fun h => ht_disj_rk _ hgd'_mem (h ▸ t.rootAddr_mem_addrs)
            by_cases hdi' : d' = di
            · subst hdi'
              rw [hrem_none i hi_lt]
              simp only [h1]
              rw [heapPtr_setHeapPtr_ne_addr _ hgd'_nt]
              exact heapPtr_setHeapPtr_self heapx hgi_lt fGRankSlot none
            · have hgd'_ng : rankNodes[d'.1]'(by omega) ≠ gi := fun heq =>
                hdi' (Fin.ext (hs_i.rc.nodup.getElem_inj_iff.mp heq))
              have hrem_eq' : remSlots (i + 1) d' = remSlots i d' := by
                rw [hrem_step i hi_lt, Function.update_of_ne hdi']
              rw [hrem_eq']
              have hsp' := hs_i.slot_spec d'
              cases hsd' : remSlots i d' with
              | none =>
                rw [hsd'] at hsp'
                simpa [heapPtr_congr (hget1_ne _ hgd'_nt hgd'_ng)] using hsp'
              | some q =>
                rw [hsd'] at hsp'
                obtain ⟨hqa, hqu, hqh, hqv, hqd, hqr⟩ := hsp'
                refine ⟨by simpa [heapPtr_congr (hget1_ne _ hgd'_nt hgd'_ng)] using hqa,
                  hqu, hqh, hqv, hqd, ?_⟩
                refine hqr.transport (by omega) (fun _ h => ⟨h, rfl⟩) (fun _ _ => by simp [h1])
                  (fun b hb _ _ => by
                    have hbq : b ∈ slotAddrs (remSlots (i + 1)) :=
                      List.mem_flatMap.mpr ⟨q, mem_slotTrees_iff.mpr ⟨d', hrem_eq'.trans hsd'⟩, hb⟩
                    have hne_t : b ≠ t.rootAddr := fun h =>
                      ht_disj_sl1 t.rootAddr t.rootAddr_mem_addrs (h ▸ hbq)
                    have hne_g : b ≠ gi := fun h =>
                      hs_i.rank_disj gi hgi_mem (h ▸ (perm_flatMap FibTree.addrs
                        hstep_perm).mem_iff.mpr (by
                          simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hbq))
                    simp [heapPtr_congr (hget1_ne b hne_t hne_g)])
          · intro j hj hge
            have hgj_mem : rankNodes[j]'hj ∈ rankNodes := List.getElem_mem hj
            have hnt : rankNodes[j]'hj ≠ t.rootAddr :=
              fun h => ht_disj_rk _ hgj_mem (h ▸ t.rootAddr_mem_addrs)
            have hng : rankNodes[j]'hj ≠ gi := fun heq => by
              have := hs_i.rc.nodup.getElem_inj_iff.mp heq; omega
            rw [heapPtr_congr (hget1_ne _ hnt hng)]
            exact hs_i.high_empty j hj hge
        have hacc1_rep : ∀ q ∈ t :: acc, q.Rep h1 rankNodes none := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ht_rep.transport_root ht_nd (by omega) (fun _ _ => by simp [h1])
              (fun f hf => by
                have hfne : f ≠ fFibNext := by rcases hf with rfl | rfl | rfl | rfl <;> decide
                simp only [h1]
                rw [heapPtr_setHeapPtr_ne_field _ _ _ hfne,
                  heapPtr_setHeapPtr_ne_field _ _ _ hfne])
              (fun b hb hne _ _ => by
                have hbg : b ≠ gi := fun h => ht_disj_rk gi hgi_mem (h ▸ hb)
                simp [heapPtr_congr (hget1_ne b hne hbg)])
          · refine (hacc_rep q hq').transport (by omega) (fun _ h => ⟨h, rfl⟩)
              (fun _ _ => by simp [h1])
              (fun b hb _ _ => by
                have hba : b ∈ acc.flatMap FibTree.addrs := List.mem_flatMap.mpr ⟨q, hq', hb⟩
                have hbt : b ≠ t.rootAddr := fun h =>
                  ht_disj_acc t.rootAddr t.rootAddr_mem_addrs (h ▸ hba)
                have hbg : b ≠ gi := fun h => by
                  have hbs : b ∈ slotAddrs slots :=
                    (perm_flatMap FibTree.addrs hacc_t_perm).mem_iff.mp (by
                      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append,
                        List.mem_append]; exact Or.inr (Or.inl hba))
                  exact hs.rank_disj gi hgi_mem (h ▸ hbs)
                simp [heapPtr_congr (hget1_ne b hbt hbg)])
        let ptr2 := Function.update ptr1 rFibCons (some t.rootAddr)
        -- Inner `if rFibMin = rFibNull` update of `rFibMin`:
        cases minOpt with
        | none =>
          have hacc_nil : acc = [] := hmin_sp
          refine Cslib.Program.WP.branch_pos (by
            simp [pm_simps, Function.update_of_ne (by decide : rFibMin ≠ rFibCons),
              Function.update_of_ne (by decide : rFibMin ≠ rFibSlot),
              Function.update_of_ne (by decide : rFibNull ≠ rFibCons),
              Function.update_of_ne (by decide : rFibNull ≠ rFibSlot), hmin, hnu]) ?_
          refine WP_movePtr_flat (v := some t.rootAddr) (by
            rw [Function.update_of_ne (by decide), Function.update_self]) ?_
          refine (hstep_tail (t :: acc) (some t.rootAddr)
            (Function.update ptr2 rFibMin (some t.rootAddr)) datax h1 hlen1
            (fun r hr => by
              have h1' : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
              have h2' : r ≠ rFibCons := by intro h; subst h; rcases hr with h | h <;> simp at h
              have h3' : r ≠ rFibSlot := by intro h; subst h; rcases hr with h | h <;> simp at h
              simp only [ptr2, ptr1]
              rw [Function.update_of_ne h1', Function.update_of_ne h2', Function.update_of_ne h3'])
            (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hrk)
            (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hlim)
            (by simp only [ptr2, List.map_cons, List.head?_cons]
                rw [Function.update_of_ne (by decide), Function.update_self])
            (Function.update_self ..)
            hcons1_ll hs1 hacc_t_perm hacc1_rep
            ⟨t, List.mem_cons_self .., rfl, fun q hq => by
              subst hacc_nil; rcases List.mem_singleton.mp hq with rfl; exact le_rfl⟩
            h1_oth h1_fld h1_dat).mono fun y1 n1 hwp2 => hwp2.mono ?_
          rintro y n2 ⟨acc', minOpt', hn2, hrest⟩
          exact ⟨acc', minOpt', by omega, hrest⟩
        | some m =>
          obtain ⟨tm, htm_mem, htm_addr, htm_le⟩ := hmin_sp
          have htm_rep1 : tm.Rep h1 rankNodes none :=
            hacc1_rep tm (List.mem_cons_of_mem t htm_mem)
          have hm_lt : m < h1.length := by
            cases tm with | node a k mk cs =>
              rw [FibTree.rootAddr_node] at htm_addr; subst a
              rw [FibTree.rep_node_iff] at htm_rep1; exact htm_rep1.1
          have hm_val : heapData h1 m fFibVal = (tm.rootKey : WithTop α) := by
            cases tm with | node a k mk cs =>
              rw [FibTree.rootAddr_node] at htm_addr; subst a
              rw [FibTree.rep_node_iff] at htm_rep1; exact htm_rep1.2.1
          have hmin2 : ptr2 rFibMin = some m := by
            simp only [ptr2, ptr1]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hmin
          refine Cslib.Program.WP.branch_neg (by
            simp [pm_simps, Function.update_of_ne (by decide : rFibMin ≠ rFibCons),
              Function.update_of_ne (by decide : rFibMin ≠ rFibSlot),
              Function.update_of_ne (by decide : rFibNull ≠ rFibCons),
              Function.update_of_ne (by decide : rFibNull ≠ rFibSlot), hmin, hnu]) ?_
          refine WP_seq_loadData_flat (a := t.rootAddr) (v := (t.rootKey : WithTop α))
            (by rw [Function.update_of_ne (by decide), Function.update_self])
            (by omega) (by simp [h1, ht_val_eq]) ?_
          refine WP_seq_loadData_flat (a := m) (v := (tm.rootKey : WithTop α))
            hmin2 hm_lt hm_val ?_
          let data2 := Function.update (Function.update datax dFibTmp0 (t.rootKey : WithTop α))
            dFibTmp1 (tm.rootKey : WithTop α)
          by_cases hlt : t.rootKey < tm.rootKey
          · refine Cslib.Program.WP.branch_pos (by
              simp [pm_simps, Function.update_self,
                Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1),
                WithTop.coe_lt_coe, hlt]) ?_
            refine WP_movePtr_flat (v := some t.rootAddr) (by
              rw [Function.update_of_ne (by decide), Function.update_self]) ?_
            refine (hstep_tail (t :: acc) (some t.rootAddr)
              (Function.update ptr2 rFibMin (some t.rootAddr)) data2 h1 hlen1
              (fun r hr => by
                have h1' : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
                have h2' : r ≠ rFibCons := by intro h; subst h; rcases hr with h | h <;> simp at h
                have h3' : r ≠ rFibSlot := by intro h; subst h; rcases hr with h | h <;> simp at h
                simp only [ptr2, ptr1]
                rw [Function.update_of_ne h1', Function.update_of_ne h2',
                  Function.update_of_ne h3'])
              (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hrk)
              (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hlim)
              (by simp only [ptr2, List.map_cons, List.head?_cons]
                  rw [Function.update_of_ne (by decide), Function.update_self])
              (Function.update_self ..)
              hcons1_ll hs1 hacc_t_perm hacc1_rep
              ⟨t, List.mem_cons_self .., rfl, fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact le_rfl
                · exact le_trans (le_of_lt hlt) (htm_le q hq')⟩
              h1_oth h1_fld h1_dat).mono fun y1 n1 hwp2 => hwp2.mono ?_
            rintro y n2 ⟨acc', minOpt', hn2, hrest⟩
            exact ⟨acc', minOpt', by omega, hrest⟩
          · have hge : tm.rootKey ≤ t.rootKey := le_of_not_gt hlt
            refine Cslib.Program.WP.branch_neg (by
              simp [pm_simps, Function.update_self,
                Function.update_of_ne (by decide : dFibTmp0 ≠ dFibTmp1),
                WithTop.coe_lt_coe, hlt]) (Cslib.Program.WP.skip ?_)
            refine (hstep_tail (t :: acc) (some m)
              ptr2 data2 h1 hlen1
              (fun r hr => by
                have h2' : r ≠ rFibCons := by intro h; subst h; rcases hr with h | h <;> simp at h
                have h3' : r ≠ rFibSlot := by intro h; subst h; rcases hr with h | h <;> simp at h
                simp only [ptr2, ptr1]
                rw [Function.update_of_ne h2', Function.update_of_ne h3'])
              (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hrk)
              (by simp only [ptr2, ptr1]; rw [Function.update_of_ne (by decide),
                Function.update_of_ne (by decide)]; exact hlim)
              (by simp only [ptr2, List.map_cons, List.head?_cons]; rw [Function.update_self])
              hmin2
              hcons1_ll hs1 hacc_t_perm hacc1_rep
              ⟨tm, List.mem_cons_of_mem t htm_mem, htm_addr, fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hge
                · exact htm_le q hq'⟩
              h1_oth h1_fld h1_dat).mono fun y1 n1 hwp2 => hwp2.mono ?_
            rintro y n2 ⟨acc', minOpt', hn2, hrest⟩
            exact ⟨acc', minOpt', by omega, hrest⟩
  cases x0 with
  | mk pc0 ptr0 data0 heap0 =>
  dsimp only at *
  have hg0_eq : rankNodes.head? = some (rankNodes[0]'(by omega)) := by
    cases rankNodes with
    | nil => exact absurd rfl hs.rc.ne_nil
    | cons _ _ => rfl
  unfold fibCollectSlotsCode
  refine WP_seq_null_flat ?_
  refine WP_seq_null_flat ?_
  refine WP_seq_movePtr_flat (v := some (rankNodes[0]'(by omega)))
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans (hg0.trans hg0_eq))) ?_
  refine WP_seq_loadPtr_flat (a := hdr) (v := limNodes.head?)
    ((Function.update_of_ne (by decide) _ _).trans
      ((Function.update_of_ne (by decide) _ _).trans
        ((Function.update_of_ne (by decide) _ _).trans hhdr)))
    hhdr_lt hlim_ll.head?_eq ?_
  let ptr_s := Function.update (Function.update (Function.update (Function.update ptr0
    rFibCons none) rFibMin none) rFibRk (some (rankNodes[0]'(by omega))))
    rFibLim limNodes.head?
  refine Cslib.Program.WP.seq ((hloop (D + 1) 0 [] none ⟨pc0, ptr_s, data0, heap0⟩ (by omega) rfl
    (by simp only [ptr_s]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull)
    (by simp only [ptr_s]; rw [Function.update_of_ne (by decide), Function.update_self])
    (by simp only [ptr_s, List.drop_zero, Function.update_self])
    (by simp only [ptr_s, List.map_nil, List.head?_nil]; rw [Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self])
    (by simp only [ptr_s]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_self])
    (by simp only [List.drop_zero]; rwa [← hlim_ll.head?_eq])
    (LinkedList.nil_none _ _)
    (hrem_zero.symm ▸ hs)
    (by simp [hrem_zero])
    (fun _ h => by cases h)
    rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl)).mono ?_)
  rintro y1 n1 ⟨acc', minOpt', hn1, hy1len, hy1reg, hy1cons, hy1min, hcons_ll1, hacc_perm,
    hacc_rep1, hmin_sp1, hrc1, hse1, hy1oth, hy1fld, hy1dat⟩
  cases y1 with
  | mk pc1 ptr1 data1 h1 =>
  dsimp only at *
  have hhdr1 : ptr1 rFibHdr = some hdr := by
    rw [hy1reg rFibHdr (by decide)]; simp only [ptr_s]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hhdr
  have hnull1 : ptr1 rFibNull = none := by
    rw [hy1reg rFibNull (by decide)]; simp only [ptr_s]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hnull
  have hhdr_eq1 : h1[hdr]? = heap0[hdr]? := hy1oth hdr hhdr_ndata hhdr_nrk
  have hlim_hd1 : heapPtr h1 hdr fHdrLimHead = limNodes.head? := by
    rw [heapPtr_congr (hhdr_eq1)]; exact hlim_ll.head?_eq
  refine WP_seq_storePtr_flat (a := hdr) (v := (acc'.map FibTree.rootAddr).head?)
    hhdr1 hy1cons ?_
  refine WP_seq_storePtr_flat (a := hdr) (v := none) hhdr1 hnull1 ?_
  refine WP_seq_storePtr_flat (a := hdr) (v := minOpt') hhdr1 hy1min ?_
  set h2 := setHeapPtr (setHeapPtr (setHeapPtr h1 hdr fHdrCons (acc'.map FibTree.rootAddr).head?)
    hdr fHdrNew none) hdr fHdrMin minOpt'
  have hlen2 : h2.length = heap0.length := by simp [h2, hy1len]
  have hlim_hd2 : heapPtr h2 hdr fHdrLimHead = limNodes.head? := by
    simp only [h2]
    rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
      heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
    exact hlim_hd1
  refine WP_seq_loadPtr_flat (a := hdr) (v := limNodes.head?) hhdr1 (by omega) hlim_hd2 ?_
  refine WP_storePtr_flat (a := hdr) (v := limNodes.head?)
    ((Function.update_of_ne (by decide) _ _).trans hhdr1) (Function.update_self ..) ?_
  dsimp only
  set hF := setHeapPtr h2 hdr fHdrLimCur limNodes.head?
  have hlenF : hF.length = heap0.length := by simp [hF, hlen2]
  have hF_ne_hdr (b : ℕ) (hb : b ≠ hdr) : hF[b]? = h1[b]? := by
    rw [getElem?_setHeapPtr_ne _ hb.symm, getElem?_setHeapPtr_ne _ hb.symm,
      getElem?_setHeapPtr_ne _ hb.symm, getElem?_setHeapPtr_ne _ hb.symm]
  let F' : FibForest α := ⟨D, acc', [], minOpt'⟩
  have hF'_addrs : F'.allAddrs.Perm (slotAddrs slots) :=
    by simpa [F'] using (slotAddrs_perm_of_perm hacc_perm.symm).symm
  have hF'_entries : F'.allEntries.Perm (slotEntries slots) :=
    by simpa [F'] using (slotEntries_perm_of_perm hacc_perm.symm).symm
  have hF'_size : F'.size = slotSize slots :=
    by simpa [F'] using (slotSize_eq_of_perm hacc_perm.symm).symm
  have hF'_mk : F'.totalMarked = slotMarked slots :=
    by simpa [F'] using (slotMarked_eq_of_perm hacc_perm.symm).symm
  have hrcF : RankChain hF rankNodes := by
    refine ⟨hrc1.ne_nil, hrc1.nodup, hrc1.dll.transport (by omega) ?_ ?_⟩
    · intro b hb; simp only [heapPtr_congr (hF_ne_hdr b (fun h => hhdr_nrk (h ▸ hb)))]
    · intro b hb; simp only [heapPtr_congr (hF_ne_hdr b (fun h => hhdr_nrk (h ▸ hb)))]
  have hseF : SlotsEmpty hF rankNodes := fun g hg => by
    rw [heapPtr_congr (hF_ne_hdr g (fun h => hhdr_nrk (h ▸ hg)))]; exact hse1 g hg
  refine ⟨F', by omega, hlenF,
    fun r hr => by
      have hne : r ≠ rFibLim := by intro h; subst h; rcases hr with h | h <;> simp at h
      rw [Function.update_of_ne hne, hy1reg r hr]
      simp only [ptr_s]
      have h1' : r ≠ rFibRk := by intro h; subst h; rcases hr with h | h <;> simp at h
      have h2' : r ≠ rFibMin := by intro h; subst h; rcases hr with h | h <;> simp at h
      have h3' : r ≠ rFibCons := by intro h; subst h; rcases hr with h | h <;> simp at h
      rw [Function.update_of_ne hne, Function.update_of_ne h1',
        Function.update_of_ne h2', Function.update_of_ne h3'],
    rfl, rfl, hacc_perm, hF'_addrs, hF'_entries, hF'_size, hF'_mk, ?_, hrcF, hseF,
    fun b hbh hbs hbrk => (hF_ne_hdr b hbh).trans (hy1oth b hbs hbrk),
    fun b f hf0 hf1 hf2 hf3 hf4 hf5 => by
      simp only [hF, h2]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ hf4, heapPtr_setHeapPtr_ne_field _ _ _ hf2,
        heapPtr_setHeapPtr_ne_field _ _ _ hf1, heapPtr_setHeapPtr_ne_field _ _ _ hf0]
      exact hy1fld b f hf0 hf1 hf2 hf3 hf4 hf5,
    fun b df => by simp only [hF, h2, heapData_setHeapPtr]; exact hy1dat b df⟩
  refine {
    inv := {
      nodup := hF'_addrs.nodup_iff.mpr hs.addrs_nodup
      cons_len := by
        calc acc'.length = (slotTrees slots).length := hacc_perm.length_eq
          _ ≤ D + 1 := slotCount_le slots
      new_len := by simp [F']
      trees_valid := fun t ht => by
        simp only [F', FibForest.allTrees_eq_cons_append_new, List.append_nil] at ht
        obtain ⟨d, hsd⟩ := mem_slotTrees_iff.mp (hacc_perm.mem_iff.mp ht)
        have hsp := hs.slot_spec d
        rw [hsd] at hsp
        obtain ⟨_, hu, hh, hv, hd, _⟩ := hsp
        exact ⟨hu, hh, hv, by dsimp only [F']; have := d.2; omega⟩
      min_spec := by
        dsimp only [F', FibForest.allTrees_eq_cons_append_new]
        rw [List.append_nil]
        exact hmin_sp1 }
    hdr_lt := by omega
    rank_cap := hrc_cap
    lim_len := hlim_len
    lim_nodup := hlim_nd
    lim_ll := by
      have hhd : heapPtr hF hdr fHdrLimHead = limNodes.head? := by
        simp only [hF]; rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]; exact hlim_hd2
      rw [hhd]
      refine (by rwa [← hlim_ll.head?_eq] : LinkedList heap0 fLimNext limNodes.head?
        limNodes).transport (fun b hb => ?_) (by omega)
      exact (hF_ne_hdr b (fun h => hhdr_nlim (h ▸ hb))).trans
        (hy1oth b (hlim_disj_data b hb) (hlim_disj_rk b hb))
    lim_cur := by
      simp only [F', List.length_nil, List.drop_zero, hF]
      exact heapPtr_setHeapPtr_self h2 (by omega) _ _
    cons_ll := by
      have hhd : heapPtr hF hdr fHdrCons = (acc'.map FibTree.rootAddr).head? := by
        simp only [hF, h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self h1 (by omega) _ _
      rw [hhd]
      refine hcons_ll1.transport (fun b hb => ?_) (by omega)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have hbq : q.rootAddr ∈ F'.allAddrs := by
        simp only [F', FibForest.allAddrs_mk, List.append_nil, List.mem_flatMap]
        exact ⟨q, hq, q.rootAddr_mem_addrs⟩
      exact hF_ne_hdr _ (fun h => hhdr_ndata (hF'_addrs.mem_iff.mp (h ▸ hbq)))
    new_ll := by
      have hhd : heapPtr hF hdr fHdrNew = none := by
        simp only [hF, h2]
        rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide),
          heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
        exact heapPtr_setHeapPtr_self _ (by simp [hy1len, hhdr_lt]) _ _
      simp only [F', List.map_nil]; rw [hhd]; exact LinkedList.nil_none _ _
    min_eq := by
      simp only [F', hF, h2]
      rw [heapPtr_setHeapPtr_ne_field _ _ _ (by decide)]
      exact heapPtr_setHeapPtr_self _ (by simp [hy1len, hhdr_lt]) _ _
    trees_rep := fun t ht => by
      simp only [F', FibForest.allTrees_eq_cons_append_new, List.append_nil] at ht
      refine (hacc_rep1 t ht).transport (by omega) (fun _ h => ⟨h, rfl⟩)
        (fun _ _ => by simp [hF, h2])
        (fun b hb _ _ => by
          have hbs : b ∈ slotAddrs slots := hF'_addrs.mem_iff.mp (by
            simp only [F', FibForest.allAddrs_mk, List.append_nil, List.mem_flatMap]
            exact ⟨t, ht, hb⟩)
          simp [heapPtr_congr (hF_ne_hdr b (fun h => hhdr_ndata (h ▸ hbs)))])
    hdr_not_data := fun hm => hhdr_ndata (hF'_addrs.mem_iff.mp hm)
    hdr_not_lim := hhdr_nlim
    hdr_not_rank := hhdr_nrk
    lim_disj_data := fun l hl hm => hlim_disj_data l hl (hF'_addrs.mem_iff.mp hm)
    lim_disj_rank := hlim_disj_rk
    rank_disj_data := fun g hg hm => hs.rank_disj g hg (hF'_addrs.mem_iff.mp hm) }


end FibCollect

end Papers.arxiv_2604_24134
