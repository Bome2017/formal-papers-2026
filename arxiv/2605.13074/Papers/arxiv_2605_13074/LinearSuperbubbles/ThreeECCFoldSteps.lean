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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.ThreeECCAbsorbSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Child and Incoming Back-Edge Fold Subprograms for Tsin's 3-ECC Pass

Implements and certifies `tsinChildProg` and `tsinInBackProg`, the two per-vertex fold subprograms
of Tsin's reverse-preorder absorb-eject loop (`ThreeECCProg.lean`), with exact amortized-cost
certificates parameterized by `absorbedCard`.

## Main definitions

* `Papers.«arxiv-2605.13074».tsinChildProg`, `Papers.«arxiv-2605.13074».tsinInBackProg`:
  per-vertex child and incoming back-edge fold subprograms.

## Main results

* `Papers.«arxiv-2605.13074».tsinChild_spec`, `Papers.«arxiv-2605.13074».tsinInBack_spec`:
  exact functional, framing, amortized-cost, and `ValidHistory` certificates.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Subprogram 4: `tsinChildProg` (`O(|children w| + Δ(absorbed))`) -/

/-- Single DFS-child step folding child paths and ejecting 3-ECCs in Tsin's algorithm. -/
def tsinChildStepProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ) →
      Memory.Prog (ℕ × ℕ × ℕ × ℕ × ℕ)
  | ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w, n)), (j, j1, deg, low, pHead)) =>
    Memory.read (chEdgeB + j) >>= fun c =>
    Memory.read (lowptB + c) >>= fun lc =>
    Memory.read (curDegB + c) >>= fun dc =>
    if dc = 2 then
      Memory.read (nextB + c) >>= fun cHead =>
      if lc < low then
        absorbListProg (((curDegB, dsuParB), (nextB, w, n)), (pHead, deg)) >>= fun r =>
        pure (j + 1, j1, r.2, lc, cHead)
      else
        absorbListProg (((curDegB, dsuParB), (nextB, w, n)), (cHead, deg)) >>= fun r =>
        pure (j + 1, j1, r.2, low, pHead)
    else
      if lc < low then
        absorbListProg (((curDegB, dsuParB), (nextB, w, n)), (pHead, deg)) >>= fun r =>
        pure (j + 1, j1, r.2, lc, c)
      else
        absorbListProg (((curDegB, dsuParB), (nextB, w, n)), (c, deg)) >>= fun r =>
        pure (j + 1, j1, r.2, low, pHead)

/-- Realization precondition for `tsinChildStepProg`. -/
@[expose] def tsinChildStepSafe (wBit : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w, n)), (j, _j1, deg, low, pHead)) := d
  let c := s.mem (chEdgeB + j)
  let lc := s.mem (lowptB + c)
  let dc := s.mem (curDegB + c)
  let cHead := if dc = 2 then s.mem (nextB + c) else c
  Fits wBit (chEdgeB + j) ∧ Fits wBit (lowptB + c) ∧ Fits wBit (curDegB + c) ∧
  Fits wBit 2 ∧ (dc = 2 → Fits wBit (nextB + c)) ∧ Fits wBit (j + 1) ∧
  (if lc < low then
    whileSafe (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep absorbListSafe
      wBit ((curDegB, dsuParB), (nextB, w, n)) n (pHead, deg) s
  else
    whileSafe (fun e (p : ℕ × ℕ) => p.1 < e.2.2.2) absorbListStep absorbListSafe
      wBit ((curDegB, dsuParB), (nextB, w, n)) n (cHead, deg) s)

theorem tsinChildStepProg_realizes :
    Realizes .exact tsinChildStepProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ × ℕ)) tsinChildStepSafe (fun _ _ => 0) := by
  unfold tsinChildStepProg
  realize [absorbListProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨ceB, lpB⟩, ⟨cdB, dpB⟩⟩, ⟨nxB, wv, n⟩⟩, ⟨j, j1, deg, low, pHead⟩⟩
    dsimp only [tsinChildStepSafe] at h ⊢
    first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.2.1
    | (dsimp only at *; exact h.2.2.2.2.1 (by omega))
    | (dsimp only at *
       have h6 := h.2.2.2.2.2.2
       first
       | (rw [ite_eq_left (by omega)] at h6; exact h6)
       | (rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h6; exact h6)
       | (rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h6; exact h6)))

theorem memoryCost_tsinChildStepProg_pos
    (x : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (tsinChildStepProg x) s := by
  rcases x with ⟨⟨⟨⟨ceB, lpB⟩, ⟨cdB, dpB⟩⟩, ⟨nxB, wv, n⟩⟩, ⟨j, j1, deg, low, pHead⟩⟩
  unfold tsinChildStepProg
  rw [memoryCost_bind', memoryCost_read]; omega

/-- Iterated pass processing all DFS tree children of a vertex in Tsin's algorithm. -/
@[expose] def tsinChildProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ) →
      Memory.Prog (ℕ × ℕ × ℕ × ℕ × ℕ)
  | (env, (j0, j1, deg0, low0, pHead0)) =>
    boundedWhile (fun _ (p : ℕ × ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinChildStepProg env (j1 - j0)
      (j0, j1, deg0, low0, pHead0)

/-- Realization precondition for `tsinChildProg`. -/
@[expose] def tsinChildProgSafe (wBit : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  d.2.1 ≤ d.2.2.1 ∧
  whileSafe (fun _ (p : ℕ × ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinChildStepProg tsinChildStepSafe
    wBit d.1 (d.2.2.1 - d.2.1) d.2 s

theorem tsinChildProg_realizes :
    Realizes .exact tsinChildProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ × ℕ)) tsinChildProgSafe (fun _ _ => 0) := by
  unfold tsinChildProg
  realize [tsinChildStepProg_realizes, memoryCost_tsinChildStepProg_pos]
  rcases d with ⟨env, ⟨j0, j1, deg0, low0, pHead0⟩⟩
  dsimp only [tsinChildProgSafe] at h ⊢
  exact fun _ => whileSafe_mono (s₁ := tsinChildStepSafe)
    (fun _ _ hs => by dsimp only at hs ⊢; exact hs) h.2

theorem tsinChild_spec {U : MultiGraph} {hn : 0 < U.n} {T : DFSTree U}
    (hroot : T.root = ⟨0, hn⟩) {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {st : TsinState U} {k : ℕ} (hinv : TsinInv T st (k + 1)) (hua : UnabsorbedActive T st (k + 1))
    {w : Fin U.n} (hw : T.tin w = k)
    {wBit chOffB chEdgeB lowptB curDegB dsuParB nextB : ℕ}
    (hdch : chEdgeB + (U.n - 1) ≤ dsuParB ∨ dsuParB + U.n ≤ chEdgeB)
    (hdlp : lowptB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ lowptB)
    (hdcd : curDegB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ curDegB)
    (hdnx : nextB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ nextB)
    (hfit_arr : Fits wBit (max (max (max (chEdgeB + U.n) (lowptB + U.n))
      (max (curDegB + U.n) (dsuParB + U.n))) (nextB + U.n) + 1))
    {s : Memory.State}
    (hfr_ch : chEdgeB + (U.n - 1) ≤ s.frontier) (hfr_lp : lowptB + U.n ≤ s.frontier)
    (hfr_cd : curDegB + U.n ≤ s.frontier) (hfr_dp : dsuParB + U.n ≤ s.frontier)
    (hfr_nx : nextB + U.n ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs U.n (childPairsOf T)) chOffB chEdgeB s.mem)
    (hlp : ∀ u : Fin U.n, k + 1 ≤ T.tin u → s.mem (lowptB + u.val) = st.lowpt u)
    (hcd : ∀ u : Fin U.n, k + 1 ≤ T.tin u → s.mem (curDegB + u.val) = st.curDeg u)
    (hnext : ∀ u : Fin U.n, k + 1 ≤ T.tin u →
      s.mem (nextB + u.val) = match st.tail u with | [] => U.n | v :: _ => v.val)
    (hdsu : ∀ x : Fin U.n, s.mem (dsuParB + x.val) = (st.dsuParent x).val)
    {deg0 low1 : ℕ}
    (hfit_pot : Fits wBit (deg0 +
      (((tsinListsOfTree T hroot order hlen htin_ord).children w).map fun c =>
        ((tsinActive st c).map st.curDeg).sum).sum + 2)) :
    let L := tsinListsOfTree T hroot order hlen htin_ord
    let adjCh := adjFromPairs U.n (childPairsOf T)
    let j0 := csrOffset adjCh w.val
    let j1 := csrOffset adjCh (w.val + 1)
    let env := (((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w.val, U.n))
    let prog := tsinChildProg (env, (j0, j1, deg0, low1, U.n))
    let res := (L.children w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
    let pHead2 := match res.2.2.1 with | [] => U.n | v :: _ => v.val
    let tEnd := (Memory.spec 0).clientState s prog
    tsinChildProgSafe wBit (env, (j0, j1, deg0, low1, U.n)) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * (L.children w).length +
      3 * (absorbedCard res.2.2.2 - absorbedCard st.dsuParent) ∧
    absorbedCard st.dsuParent ≤ absorbedCard res.2.2.2 ∧
    (Memory.spec 0).clientResult s prog = (j1, j1, res.1, res.2.1, pHead2) ∧
    tEnd.frontier = s.frontier ∧
    ListAt tEnd.mem nextB U.n pHead2 res.2.2.1 ∧
    (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2.2.2 x).val) ∧
    (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let L := tsinListsOfTree T hroot order hlen htin_ord
  let adjCh : Fin U.n → List (Fin U.n) := adjFromPairs U.n (childPairsOf T)
  let env := (((chEdgeB, lowptB), (curDegB, dsuParB)), (nextB, w.val, U.n))
  have hm_eq : csrOffset adjCh U.n = U.n - 1 := by
    rw [csrOffset_adjFromPairs_full (childPairsOf T), length_childPairsOf]
  have hoff : csrOffset adjCh (w.val + 1) = csrOffset adjCh w.val + (adjCh w).length :=
    csrOffset_succ_fin' adjCh w
  have hj1_le : csrOffset adjCh (w.val + 1) ≤ U.n - 1 :=
    hm_eq ▸ csrOffset_mono adjCh (Nat.succ_le_of_lt w.isLt)
  have hch_eq : L.children w = adjCh w := rfl
  have hcs_nd : (adjCh w).Nodup := L.children_nodup w
  have hcs_sub : ∀ c ∈ adjCh w, c ∈ T.childrenSet w := fun c hc => (L.mem_children_iff w c).mp hc
  have hchild_props : ∀ c ∈ adjCh w,
      k + 1 ≤ T.tin c ∧ SubChainOK T st c (tsinActive st c) ∧
      (∀ v ∈ tsinActive st c, k + 1 ≤ T.tin v ∧ 2 ≤ st.curDeg v ∧ v ≠ w) := by
    intro c hc
    have hcp := (T.mem_childrenSet w c).mp (hcs_sub c hc)
    have htc : k + 1 ≤ T.tin c := by
      have := (T.parent_props c hcp.1).1; rw [hcp.2] at this; omega
    have hsub := subChainOK_of_active (hinv.curDeg_ge_two c htc hcp.1) (hinv.tail_ok c htc)
    refine ⟨htc, hsub, fun v hv => ?_⟩
    have hm := subChainOK_mem hsub v hv
    have htv := (T.mem_subtree_iff c v).mp hm.1
    rw [DFSTree.inSubtree_iff] at htv
    exact ⟨by omega, by omega, fun heq => by subst heq; omega⟩
  have hgo : ∀ (rem idx : ℕ) (t : Memory.State),
      (hsum : idx + rem = (adjCh w).length) → t.frontier = s.frontier →
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t.mem a = s.mem a) →
      (∀ x : Fin U.n, t.mem (dsuParB + x.val) =
        ((((adjCh w).take idx).foldl (tsinChildStep st w)
          (deg0, low1, [], st.dsuParent)).2.2.2 x).val) →
      (((adjCh w).take idx).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)).1 +
        ((((adjCh w).take idx).foldl (tsinChildStep st w)
          (deg0, low1, [], st.dsuParent)).2.2.1.map st.curDeg).sum +
        (((adjCh w).drop idx).map fun c => ((tsinActive st c).map st.curDeg).sum).sum ≤
        deg0 + ((adjCh w).map fun c => ((tsinActive st c).map st.curDeg).sum).sum →
      let acc := ((adjCh w).take idx).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
      let pHead := match acc.2.2.1 with | [] => U.n | v :: _ => v.val
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1)
        tsinChildStepProg env rem
        (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), acc.1, acc.2.1, pHead)
      let res := (adjCh w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
      let pHead2 := match res.2.2.1 with | [] => U.n | v :: _ => v.val
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinChildStepProg
        tsinChildStepSafe wBit env rem
        (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), acc.1, acc.2.1, pHead) t ∧
      (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem + 3 * (absorbedCard res.2.2.2 - absorbedCard acc.2.2.2) ∧
      absorbedCard acc.2.2.2 ≤ absorbedCard res.2.2.2 ∧
      (Memory.spec 0).clientResult t prog =
        (csrOffset adjCh (w.val + 1), csrOffset adjCh (w.val + 1), res.1, res.2.1, pHead2) ∧
      tEnd.frontier = s.frontier ∧
      ListAt tEnd.mem nextB U.n pHead2 res.2.2.1 ∧
      (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2.2.2 x).val) ∧
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro idx t hsum hfr_t hout_t hdsu_t _
      have hidx : idx = (adjCh w).length := by omega
      subst hidx
      have htake : (adjCh w).take (adjCh w).length = adjCh w := List.take_length
      have hlist_fin : ListAt t.mem nextB U.n
          (match ((adjCh w).foldl (tsinChildStep st w)
            (deg0, low1, [], st.dsuParent)).2.2.1 with | [] => U.n | v :: _ => v.val)
          ((adjCh w).foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)).2.2.1 := by
        have hstep3 := step3_unabsorbed_and_card hinv hua hw hcs_sub hcs_nd low1 deg0
        rcases hstep3.2.2 with hnil | ⟨c, hc, hsub, _⟩
        · rw [hnil]; rfl
        · cases hP : ((adjCh w).foldl (tsinChildStep st w)
              (deg0, low1, [], st.dsuParent)).2.2.1 with
          | nil => rfl
          | cons v restP =>
            rw [hP] at hsub
            obtain ⟨hv_c, _, _, hv_tail, hch_v⟩ := hsub
            have htc := (hchild_props c hc).1
            have htv : k + 1 ≤ T.tin v := le_trans htc ((T.mem_subtree_iff c v).mp hv_c).1
            refine ⟨rfl, listAt_of_chainOK (fun u hu => ?_) htv hv_tail hch_v⟩
            rw [hout_t _ (by have := u.isLt; rcases hdnx with h | h <;> omega)]
            exact hnext u hu
      refine ⟨by unfold whileSafe; dsimp only; omega,
        by unfold boundedWhile; exact validHistory_pure _ _ _,
        by unfold boundedWhile; simp [memoryCost_pure],
        by simp [htake],
        by unfold boundedWhile; rw [clientResult_pure, hoff, htake],
        by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
        by unfold boundedWhile; rw [clientState_pure]; exact hlist_fin,
        fun x => by unfold boundedWhile; rw [clientState_pure]; simpa [htake] using hdsu_t x,
        fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout_t a ha⟩
    | succ rem ih =>
      intro idx t hsum hfr_t hout_t hdsu_t hpot
      have hidx_lt : idx < (adjCh w).length := by omega
      have hlt_j : csrOffset adjCh w.val + idx < csrOffset adjCh (w.val + 1) := by omega
      set done := (adjCh w).take idx
      set rest := (adjCh w).drop idx
      set c : Fin U.n := (adjCh w)[idx]'hidx_lt
      have hc_mem : c ∈ adjCh w := List.getElem_mem hidx_lt
      have htake_s : (adjCh w).take (idx + 1) = done ++ [c] :=
        List.take_succ_eq_append_getElem hidx_lt
      have hdrop_s : rest = c :: (adjCh w).drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
      have hdone_nd : done.Nodup := hcs_nd.sublist (List.take_sublist idx (adjCh w))
      have hdone_sub : ∀ c' ∈ done, c' ∈ T.childrenSet w := fun c' hc' =>
        hcs_sub c' (List.mem_of_mem_take hc')
      have hc_not_done : c ∉ done := by
        have hnd1 := hcs_nd.sublist (List.take_sublist (idx + 1) (adjCh w))
        rw [htake_s, List.nodup_append] at hnd1
        exact fun hm => hnd1.2.2 c hm c List.mem_cons_self rfl
      set acc := done.foldl (tsinChildStep st w) (deg0, low1, [], st.dsuParent)
      set deg := acc.1; set low := acc.2.1; set P := acc.2.2.1; set par := acc.2.2.2
      set pHead := match P with | [] => U.n | v :: _ => v.val
      have hacc_eq : acc = (deg, low, P, par) := rfl
      have hstep3 := step3_unabsorbed_and_card hinv hua hw hdone_sub hdone_nd low1 deg0
      have hP_ua : ∀ v ∈ P, par v = v := hstep3.1
      have hPc_ua : ∀ v ∈ tsinActive st c, par v = v :=
        hstep3.2.1 c (hcs_sub c hc_mem) hc_not_done
      have hP_nd : P.Nodup := by
        rcases hstep3.2.2 with hnil | ⟨_, _, hsub, _⟩
        · dsimp only [P, acc]; rw [hnil]; exact List.nodup_nil
        · exact subChainOK_nodup hsub
      have hP_props : ∀ v ∈ P, k + 1 ≤ T.tin v ∧ 2 ≤ st.curDeg v ∧ v ≠ w := by
        intro v hv
        rcases hstep3.2.2 with hnil | ⟨c', hc', hsub, _⟩
        · dsimp only [P, acc] at hv; rw [hnil] at hv; simp at hv
        · have htc' := (hchild_props c' (List.mem_of_mem_take hc')).1
          have hm := subChainOK_mem hsub v hv
          have htv := (T.mem_subtree_iff c' v).mp hm.1
          rw [DFSTree.inSubtree_iff] at htv
          exact ⟨by omega, by omega, fun heq => by subst heq; omega⟩
      obtain ⟨htc, hsub_c, hPc_props⟩ := hchild_props c hc_mem
      have hPc_nd : (tsinActive st c).Nodup := subChainOK_nodup hsub_c
      have hnx_t : ∀ u : Fin U.n, k + 1 ≤ T.tin u →
          t.mem (nextB + u.val) = match st.tail u with | [] => U.n | v :: _ => v.val :=
        fun u hu => by
          rw [hout_t _ (by have := u.isLt; rcases hdnx with h | h <;> omega)]; exact hnext u hu
      have hcd_t : ∀ u : Fin U.n, k + 1 ≤ T.tin u → t.mem (curDegB + u.val) = st.curDeg u :=
        fun u hu => by
          rw [hout_t _ (by have := u.isLt; rcases hdcd with h | h <;> omega)]; exact hcd u hu
      have hP_list : ListAt t.mem nextB U.n pHead P := by
        rcases hstep3.2.2 with hnil | ⟨c', hc', hsub, _⟩
        · dsimp only [pHead, P, acc]; rw [hnil]; rfl
        · cases hPc : P with
          | nil => dsimp only [pHead]; rw [hPc]; rfl
          | cons v restP =>
            dsimp only [pHead]; change acc.2.2.1 = v :: restP at hPc
            rw [hPc] at hsub; dsimp only [P]; rw [hPc]
            obtain ⟨hv_c', _, _, hv_tail, hch_v⟩ := hsub
            have htc' := (hchild_props c' (List.mem_of_mem_take hc')).1
            have htv : k + 1 ≤ T.tin v := le_trans htc' ((T.mem_subtree_iff c' v).mp hv_c').1
            exact ⟨rfl, listAt_of_chainOK hnx_t htv hv_tail hch_v⟩
      have hPc_list : ListAt t.mem nextB U.n
          (if st.curDeg c = 2 then t.mem (nextB + c.val) else c.val) (tsinActive st c) :=
        listAt_of_active hnx_t htc (hinv.tail_ok c htc)
      set cHead := if st.curDeg c = 2 then t.mem (nextB + c.val) else c.val
      have hcHead_eq : cHead = match tsinActive st c with | [] => U.n | v :: _ => v.val := by
        cases hq : tsinActive st c with
        | nil => rw [hq] at hPc_list; exact hPc_list
        | cons v _ => rw [hq] at hPc_list; exact hPc_list.1
      have hc_mem_t : t.mem (chEdgeB + (csrOffset adjCh w.val + idx)) = c.val := by
        rw [hout_t _ (by rcases hdch with h | h <;> omega)]
        have := hcsr.2 w idx hidx_lt; simpa [Nat.add_assoc] using this
      have hlc_mem : t.mem (lowptB + c.val) = st.lowpt c := by
        rw [hout_t _ (by have := c.isLt; rcases hdlp with h | h <;> omega)]; exact hlp c htc
      have hdc_mem : t.mem (curDegB + c.val) = st.curDeg c := hcd_t c htc
      have hfold_s : ((adjCh w).take (idx + 1)).foldl (tsinChildStep st w)
          (deg0, low1, [], st.dsuParent) = tsinChildStep st w acc c := by
        rw [htake_s, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpot_s : deg + (P.map st.curDeg).sum + ((tsinActive st c).map st.curDeg).sum +
          (((adjCh w).drop (idx + 1)).map fun c' => ((tsinActive st c').map st.curDeg).sum).sum ≤
          deg0 + ((adjCh w).map fun c' => ((tsinActive st c').map st.curDeg).sum).sum := by
        rw [hdrop_s, List.map_cons, List.sum_cons] at hpot; omega
      have hsum_le : ∀ Q : List (Fin U.n), (Q.map fun v => st.curDeg v - 2).sum ≤
          (Q.map st.curDeg).sum := by
        intro Q; induction Q with
        | nil => simp
        | cons u qs ihq => simp; omega
      have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1)
        (body := tsinChildStepProg) (g := env) (n := rem)
        (a := (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), deg, low, pHead)) hlt_j
      by_cases hlt_low : st.lowpt c < low
      · have habs_spec := absorbList_spec hdcd hdnx
          (hfit_arr.of_le (by omega)) (hfr_t ▸ hfr_cd) (hfr_t ▸ hfr_dp) (hfr_t ▸ hfr_nx)
          (w := w) (curDeg := st.curDeg) (deg := deg) (par := par) (head := pHead) (Q := P)
          hP_nd (fun v hv => (hP_props v hv).2.1) (hfit_pot.of_le (by rw [hch_eq]; omega))
          (fun v hv => hcd_t v (hP_props v hv).1) hP_list hdsu_t
        set aProg := absorbListProg (((curDegB, dsuParB), (nextB, w.val, U.n)), (pHead, deg))
        set t1 := (Memory.spec 0).clientState t aProg
        have hstep_r : (Memory.spec 0).clientResult t (tsinChildStepProg
            (env, (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), deg, low, pHead))) =
            (csrOffset adjCh w.val + (idx + 1), csrOffset adjCh (w.val + 1),
              (tsinAbsorbList w st.curDeg (deg, par) P).1, st.lowpt c, cHead) := by
          unfold tsinChildStepProg
          rw [clientResult_bind_read, hc_mem_t, clientResult_bind_read, hlc_mem,
            clientResult_bind_read, hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, clientResult_bind_read, ite_eq_left hlt_low,
              clientResult_bind, habs_spec.2.2.2.1, clientResult_pure, Nat.add_assoc]
            simp [cHead, h2c]
          · rw [ite_eq_right h2c, ite_eq_left hlt_low,
              clientResult_bind, habs_spec.2.2.2.1, clientResult_pure, Nat.add_assoc]
            simp [cHead, h2c]
        have hstep_s : (Memory.spec 0).clientState t (tsinChildStepProg
            (env, (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), deg, low, pHead))) =
            t1 := by
          unfold tsinChildStepProg
          rw [clientState_bind_read, hc_mem_t, clientState_bind_read, hlc_mem,
            clientState_bind_read, hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, clientState_bind_read, ite_eq_left hlt_low,
              clientState_bind, clientState_pure]
          · rw [ite_eq_right h2c, ite_eq_left hlt_low, clientState_bind, clientState_pure]
        have hstep_v : (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
            (tsinChildStepProg (env, (csrOffset adjCh w.val + idx,
              csrOffset adjCh (w.val + 1), deg, low, pHead)))) := by
          unfold tsinChildStepProg
          refine validHistory_read_bind (by omega) ?_; rw [hc_mem_t]
          refine validHistory_read_bind (by have := c.isLt; omega) ?_; rw [hlc_mem]
          refine validHistory_read_bind (by have := c.isLt; omega) ?_; rw [hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c]
            refine validHistory_read_bind (by have := c.isLt; omega) ?_
            rw [ite_eq_left hlt_low]
            exact validHistory_bind_step habs_spec.2.1 (validHistory_pure _ _ _)
          · rw [ite_eq_right h2c, ite_eq_left hlt_low]
            exact validHistory_bind_step habs_spec.2.1 (validHistory_pure _ _ _)
        have hstep_m : memoryCost (tsinChildStepProg (env, (csrOffset adjCh w.val + idx,
            csrOffset adjCh (w.val + 1), deg, low, pHead))) t ≤ 4 + 3 * P.length := by
          unfold tsinChildStepProg
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hc_mem_t,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlc_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdc_mem]
          have hm_a : memoryCost aProg t ≤ 3 * P.length := habs_spec.2.2.1
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, ite_eq_left hlt_low, memoryCost_bind', memoryCost_pure]
            change 1 + (1 + (1 + (1 + (memoryCost aProg t + 0)))) ≤ _; omega
          · rw [ite_eq_right h2c, ite_eq_left hlt_low, memoryCost_bind', memoryCost_pure]
            change 1 + (1 + (1 + (memoryCost aProg t + 0))) ≤ _; omega
        have hsafe1 : tsinChildStepSafe wBit (env, (csrOffset adjCh w.val + idx,
            csrOffset adjCh (w.val + 1), deg, low, pHead)) t := by
          dsimp only [tsinChildStepSafe, env]; rw [hc_mem_t, hlc_mem, hdc_mem, ite_eq_left hlt_low]
          exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by have := c.isLt; omega),
            hfit_arr.of_le (by have := c.isLt; omega), hfit_pot.of_le (by omega),
            fun _ => hfit_arr.of_le (by have := c.isLt; omega),
            hfit_arr.of_le (by omega), habs_spec.1⟩
        have hcard_eq : absorbedCard (tsinAbsorbList w st.curDeg (deg, par) P).2 =
            absorbedCard par + P.length :=
          absorbedCard_tsinAbsorbList hP_nd hP_ua (fun v hv => (hP_props v hv).2.2)
        have hdeg_le : (tsinAbsorbList w st.curDeg (deg, par) P).1 ≤
            deg + (P.map st.curDeg).sum := by
          rw [(tsinAbsorbList_props w st.curDeg deg par P (fun v hv => (hP_props v hv).2.1)).1]
          have := hsum_le P; omega
        have hstep_eq : tsinChildStep st w acc c =
            ((tsinAbsorbList w st.curDeg (deg, par) P).1, st.lowpt c, tsinActive st c,
              (tsinAbsorbList w st.curDeg (deg, par) P).2) := by
          simp only [tsinChildStep_eq]; rw [ite_eq_left hlt_low]
        have hih := ih (idx + 1) t1 (by omega) (habs_spec.2.2.2.2.1.trans hfr_t)
          (fun a ha => (habs_spec.2.2.2.2.2.2 a ha).trans (hout_t a ha))
          (by intro x; rw [hfold_s, hstep_eq]; exact habs_spec.2.2.2.2.2.1 x)
          (by rw [hfold_s, hstep_eq]; dsimp only; omega)
        rw [hfold_s, hstep_eq] at hih
        dsimp only at hih
        refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left hlt_j]
                   exact ⟨hsafe1, by rw [hstep_r, hstep_s, hcHead_eq]; exact hih.1⟩,
          by rw [hbw]; exact validHistory_bind_step hstep_v
               (by rw [hstep_r, hstep_s, hcHead_eq]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hstep_r, hstep_s, hcHead_eq]
             have := hih.2.2.1; have := hih.2.2.2.1; dsimp only [par, acc] at *; omega,
          by have := hih.2.2.2.1; dsimp only [par, acc] at *; omega,
          by rw [hbw, clientResult_bind, hstep_r, hstep_s, hcHead_eq]; exact hih.2.2.2.2.1,
          by rw [hbw, clientState_bind, hstep_r, hstep_s, hcHead_eq]; exact hih.2.2.2.2.2.1,
          by rw [hbw, clientState_bind, hstep_r, hstep_s, hcHead_eq]; exact hih.2.2.2.2.2.2.1,
          fun x => by rw [hbw, clientState_bind, hstep_r, hstep_s, hcHead_eq]
                      exact hih.2.2.2.2.2.2.2.1 x,
          fun a ha => by rw [hbw, clientState_bind, hstep_r, hstep_s, hcHead_eq]
                         exact hih.2.2.2.2.2.2.2.2 a ha⟩
      · have habs_spec := absorbList_spec hdcd hdnx
          (hfit_arr.of_le (by omega)) (hfr_t ▸ hfr_cd) (hfr_t ▸ hfr_dp) (hfr_t ▸ hfr_nx)
          (w := w) (curDeg := st.curDeg) (deg := deg) (par := par) (head := cHead)
          (Q := tsinActive st c)
          hPc_nd (fun v hv => (hPc_props v hv).2.1) (hfit_pot.of_le (by rw [hch_eq]; omega))
          (fun v hv => hcd_t v (hPc_props v hv).1) hPc_list hdsu_t
        set aProg := absorbListProg (((curDegB, dsuParB), (nextB, w.val, U.n)), (cHead, deg))
        set t1 := (Memory.spec 0).clientState t aProg
        have hstep_r : (Memory.spec 0).clientResult t (tsinChildStepProg
            (env, (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), deg, low, pHead))) =
            (csrOffset adjCh w.val + (idx + 1), csrOffset adjCh (w.val + 1),
              (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1, low, pHead) := by
          unfold tsinChildStepProg
          rw [clientResult_bind_read, hc_mem_t, clientResult_bind_read, hlc_mem,
            clientResult_bind_read, hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, clientResult_bind_read, ite_eq_right hlt_low,
              clientResult_bind]
            have hcr : (Memory.spec 0).clientResult t (absorbListProg
                (((curDegB, dsuParB), (nextB, w.val, U.n)), (t.mem (nextB + c.val), deg))) =
                (U.n, (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1) := by
              simpa [cHead, h2c] using habs_spec.2.2.2.1
            rw [hcr, clientResult_pure, Nat.add_assoc]
          · rw [ite_eq_right h2c, ite_eq_right hlt_low, clientResult_bind]
            have hcr : (Memory.spec 0).clientResult t (absorbListProg
                (((curDegB, dsuParB), (nextB, w.val, U.n)), (c.val, deg))) =
                (U.n, (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1) := by
              simpa [cHead, h2c] using habs_spec.2.2.2.1
            rw [hcr, clientResult_pure, Nat.add_assoc]
        have hstep_s : (Memory.spec 0).clientState t (tsinChildStepProg
            (env, (csrOffset adjCh w.val + idx, csrOffset adjCh (w.val + 1), deg, low, pHead))) =
            t1 := by
          unfold tsinChildStepProg
          rw [clientState_bind_read, hc_mem_t, clientState_bind_read, hlc_mem,
            clientState_bind_read, hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, clientState_bind_read, ite_eq_right hlt_low,
              clientState_bind, clientState_pure]; simp [t1, aProg, cHead, h2c]
          · rw [ite_eq_right h2c, ite_eq_right hlt_low, clientState_bind, clientState_pure]
            simp [t1, aProg, cHead, h2c]
        have hstep_v : (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
            (tsinChildStepProg (env, (csrOffset adjCh w.val + idx,
              csrOffset adjCh (w.val + 1), deg, low, pHead)))) := by
          unfold tsinChildStepProg
          refine validHistory_read_bind (by omega) ?_; rw [hc_mem_t]
          refine validHistory_read_bind (by have := c.isLt; omega) ?_; rw [hlc_mem]
          refine validHistory_read_bind (by have := c.isLt; omega) ?_; rw [hdc_mem]
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c]
            refine validHistory_read_bind (by have := c.isLt; omega) ?_
            rw [ite_eq_right hlt_low]
            exact validHistory_bind_step (by simpa [cHead, h2c] using habs_spec.2.1)
              (validHistory_pure _ _ _)
          · rw [ite_eq_right h2c, ite_eq_right hlt_low]
            exact validHistory_bind_step (by simpa [cHead, h2c] using habs_spec.2.1)
              (validHistory_pure _ _ _)
        have hstep_m : memoryCost (tsinChildStepProg (env, (csrOffset adjCh w.val + idx,
            csrOffset adjCh (w.val + 1), deg, low, pHead))) t ≤
            4 + 3 * (tsinActive st c).length := by
          unfold tsinChildStepProg
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hc_mem_t,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hlc_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdc_mem]
          have hm_a := habs_spec.2.2.1
          by_cases h2c : st.curDeg c = 2
          · rw [ite_eq_left h2c, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, ite_eq_right hlt_low, memoryCost_bind', memoryCost_pure]
            have hm_a' : memoryCost (absorbListProg (((curDegB, dsuParB), (nextB, w.val, U.n)),
                (t.mem (nextB + c.val), deg))) t ≤ 3 * (tsinActive st c).length := by
              simpa [cHead, h2c] using hm_a
            omega
          · rw [ite_eq_right h2c, ite_eq_right hlt_low, memoryCost_bind', memoryCost_pure]
            have hm_a' : memoryCost (absorbListProg (((curDegB, dsuParB), (nextB, w.val, U.n)),
                (c.val, deg))) t ≤ 3 * (tsinActive st c).length := by
              simpa [cHead, h2c] using hm_a
            omega
        have hsafe1 : tsinChildStepSafe wBit (env, (csrOffset adjCh w.val + idx,
            csrOffset adjCh (w.val + 1), deg, low, pHead)) t := by
          dsimp only [tsinChildStepSafe, env]; rw [hc_mem_t, hlc_mem, hdc_mem, ite_eq_right hlt_low]
          exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by have := c.isLt; omega),
            hfit_arr.of_le (by have := c.isLt; omega), hfit_pot.of_le (by omega),
            fun _ => hfit_arr.of_le (by have := c.isLt; omega),
            hfit_arr.of_le (by omega), habs_spec.1⟩
        have hcard_eq : absorbedCard (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).2 =
            absorbedCard par + (tsinActive st c).length :=
          absorbedCard_tsinAbsorbList hPc_nd hPc_ua (fun v hv => (hPc_props v hv).2.2)
        have hdeg_le : (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1 ≤
            deg + ((tsinActive st c).map st.curDeg).sum := by
          rw [(tsinAbsorbList_props w st.curDeg deg par (tsinActive st c)
            (fun v hv => (hPc_props v hv).2.1)).1]
          have := hsum_le (tsinActive st c); omega
        have hstep_eq : tsinChildStep st w acc c =
            ((tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).1, low, P,
              (tsinAbsorbList w st.curDeg (deg, par) (tsinActive st c)).2) := by
          simp only [tsinChildStep_eq]; rw [ite_eq_right hlt_low]
        have hih := ih (idx + 1) t1 (by omega) (habs_spec.2.2.2.2.1.trans hfr_t)
          (fun a ha => (habs_spec.2.2.2.2.2.2 a ha).trans (hout_t a ha))
          (by intro x; rw [hfold_s, hstep_eq]; exact habs_spec.2.2.2.2.2.1 x)
          (by rw [hfold_s, hstep_eq]; dsimp only; omega)
        rw [hfold_s, hstep_eq] at hih
        dsimp only at hih
        refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left hlt_j]
                   exact ⟨hsafe1, by rw [hstep_r, hstep_s]; exact hih.1⟩,
          by rw [hbw]
             exact validHistory_bind_step hstep_v (by rw [hstep_r, hstep_s]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hstep_r, hstep_s]
             have := hih.2.2.1; have := hih.2.2.2.1
             dsimp only [par, acc, pHead] at *; omega,
          by have := hih.2.2.2.1; dsimp only [par, acc] at *; omega,
          by rw [hbw, clientResult_bind, hstep_r, hstep_s]; exact hih.2.2.2.2.1,
          by rw [hbw, clientState_bind, hstep_r, hstep_s]; exact hih.2.2.2.2.2.1,
          by rw [hbw, clientState_bind, hstep_r, hstep_s]; exact hih.2.2.2.2.2.2.1,
          fun x => by rw [hbw, clientState_bind, hstep_r, hstep_s]
                      exact hih.2.2.2.2.2.2.2.1 x,
          fun a ha => by rw [hbw, clientState_bind, hstep_r, hstep_s]
                         exact hih.2.2.2.2.2.2.2.2 a ha⟩
  have h0 := hgo (adjCh w).length 0 s (Nat.zero_add _) rfl (fun _ _ => rfl) hdsu
    (by simp)
  have hdiff : csrOffset adjCh (w.val + 1) - csrOffset adjCh w.val = (adjCh w).length := by omega
  simp only [tsinChildProgSafe, tsinChildProg, adjCh,
    tsinListsOfTree_children] at hdiff hoff h0 ⊢
  rw [hdiff]
  refine ⟨⟨by omega, by simpa using h0.1⟩,
    by simpa using h0.2.1,
    by simpa using h0.2.2.1,
    by simpa using h0.2.2.2.1,
    by simpa using h0.2.2.2.2.1,
    by simpa using h0.2.2.2.2.2.1,
    by simpa using h0.2.2.2.2.2.2.1,
    fun x => by simpa using h0.2.2.2.2.2.2.2.1 x,
    fun a ha => by simpa using h0.2.2.2.2.2.2.2.2 a ha⟩

/-! ### Subprogram 5: `tsinInBackProg` (`O(|inBack w| + Δ(absorbed))`) -/

/-- Single incoming back-edge step pruning Tsin's active path below a vertex. -/
def tsinInBackStepProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)) →
      Memory.Prog (ℕ × ℕ × ℕ × ℕ)
  | ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w, n))),
      (j, j1, deg, pHead)) => do
    let x ← Memory.read (inEdgeB + j)
    let tx ← Memory.read (tinB + x)
    let r ← absorbPrefixProg
      ((((tinB, toutB), (curDegB, dsuParB)), ((nextB, w), (tx, n))), (pHead, deg))
    if 2 ≤ r.2 then
      pure (j + 1, j1, r.2 - 2, r.1)
    else
      pure (j + 1, j1, 0, r.1)

/-- Realization precondition for `tsinInBackStepProg`. -/
@[expose] def tsinInBackStepSafe (wBit : ℕ)
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)))
    (s : Memory.State) : Prop :=
  let ((((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w, n))),
    (j, _j1, deg, pHead)) := d
  let x := s.mem (inEdgeB + j)
  let tx := s.mem (tinB + x)
  Fits wBit (inEdgeB + j) ∧ Fits wBit (tinB + x) ∧ Fits wBit (j + 1) ∧ Fits wBit 2 ∧
  absorbPrefixProgSafe wBit
    ((((tinB, toutB), (curDegB, dsuParB)), ((nextB, w), (tx, n))), (pHead, deg)) s

theorem tsinInBackStepProg_realizes :
    Realizes .exact tsinInBackStepProg
      (WordEncoding.encode
        (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ)) tsinInBackStepSafe (fun _ _ => 0) := by
  unfold tsinInBackStepProg
  realize [absorbPrefixProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨ieB, tiB⟩, ⟨toB, cdB⟩⟩, ⟨⟨dpB, nxB⟩, ⟨wv, n⟩⟩⟩, ⟨j, j1, deg, pHead⟩⟩
    dsimp only [tsinInBackStepSafe] at h ⊢
    first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2
    | (rename_i hc; dsimp only at hc; omega))

theorem memoryCost_tsinInBackStepProg_pos
    (x : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (tsinInBackStepProg x) s := by
  rcases x with ⟨⟨⟨⟨ieB, tiB⟩, ⟨toB, cdB⟩⟩, ⟨⟨dpB, nxB⟩, ⟨wv, n⟩⟩⟩, ⟨j, j1, deg, pHead⟩⟩
  unfold tsinInBackStepProg
  rw [memoryCost_bind', memoryCost_read]; omega

/-- Iterated pass processing all incoming back-edges of a vertex in Tsin's algorithm. -/
@[expose] def tsinInBackProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)) →
      Memory.Prog (ℕ × ℕ × ℕ × ℕ)
  | (env, (j0, j1, deg0, pHead0)) =>
    boundedWhile (fun _ (p : ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinInBackStepProg env (j1 - j0)
      (j0, j1, deg0, pHead0)

/-- Realization precondition for `tsinInBackProg`. -/
@[expose] def tsinInBackProgSafe (wBit : ℕ)
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)))
    (s : Memory.State) : Prop :=
  d.2.1 ≤ d.2.2.1 ∧
  whileSafe (fun _ (p : ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinInBackStepProg tsinInBackStepSafe
    wBit d.1 (d.2.2.1 - d.2.1) d.2 s

theorem tsinInBackProg_realizes :
    Realizes .exact tsinInBackProg
      (WordEncoding.encode
        (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ × ℕ)) tsinInBackProgSafe (fun _ _ => 0) := by
  unfold tsinInBackProg
  realize [tsinInBackStepProg_realizes, memoryCost_tsinInBackStepProg_pos]
  rcases d with ⟨env, ⟨j0, j1, deg0, pHead0⟩⟩
  dsimp only [tsinInBackProgSafe] at h ⊢
  exact fun _ => whileSafe_mono (s₁ := tsinInBackStepSafe)
    (fun _ _ hs => by dsimp only at hs ⊢; exact hs) h.2

theorem tsinInBack_spec {U : MultiGraph} {hn : 0 < U.n} {T : DFSTree U}
    (hroot : T.root = ⟨0, hn⟩) {order : List (Fin U.n)} (hlen : order.length = U.n)
    (htin_ord : ∀ (t : ℕ) (ht : t < order.length), T.tin (order[t]'ht) = t)
    {st : TsinState U} {w : Fin U.n}
    {wBit inOffB inEdgeB tinB toutB curDegB dsuParB nextB : ℕ}
    (hdie : inEdgeB + (inBackPairsOf T).length ≤ dsuParB ∨ dsuParB + U.n ≤ inEdgeB)
    (hdti : tinB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ tinB)
    (hdto : toutB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ toutB)
    (hdcd : curDegB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ curDegB)
    (hdnx : nextB + U.n ≤ dsuParB ∨ dsuParB + U.n ≤ nextB)
    (hfit_arr : Fits wBit (max (max (max (inEdgeB + (inBackPairsOf T).length) (tinB + U.n))
      (max (toutB + U.n) (curDegB + U.n))) (max (dsuParB + U.n) (nextB + U.n)) + 1))
    {s : Memory.State}
    (hfr_ie : inEdgeB + (inBackPairsOf T).length ≤ s.frontier)
    (hfr_ti : tinB + U.n ≤ s.frontier) (hfr_to : toutB + U.n ≤ s.frontier)
    (hfr_cd : curDegB + U.n ≤ s.frontier) (hfr_dp : dsuParB + U.n ≤ s.frontier)
    (hfr_nx : nextB + U.n ≤ s.frontier)
    (hcsr : CSRAt (adjFromPairs U.n (inBackPairsOf T)) inOffB inEdgeB s.mem)
    (htin : ∀ v : Fin U.n, s.mem (tinB + v.val) = T.tin v)
    (htout : ∀ v : Fin U.n, s.mem (toutB + v.val) = T.tout v)
    {deg2 : ℕ} {P2 : List (Fin U.n)} {par2 : Fin U.n → Fin U.n} {pHead2 : ℕ}
    (hP2_nd : P2.Nodup) (hP2_ge : ∀ v ∈ P2, 2 ≤ st.curDeg v)
    (hP2_ua : ∀ v ∈ P2, par2 v = v) (hP2_ne : ∀ v ∈ P2, v ≠ w)
    (hcd : ∀ v ∈ P2, s.mem (curDegB + v.val) = st.curDeg v)
    (hlist : ListAt s.mem nextB U.n pHead2 P2)
    (hdsu : ∀ x : Fin U.n, s.mem (dsuParB + x.val) = (par2 x).val)
    (hfit_deg : Fits wBit (deg2 + (P2.map st.curDeg).sum + 2)) :
    let L := tsinListsOfTree T hroot order hlen htin_ord
    let adjIn := adjFromPairs U.n (inBackPairsOf T)
    let j0 := csrOffset adjIn w.val
    let j1 := csrOffset adjIn (w.val + 1)
    let env := (((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w.val, U.n)))
    let prog := tsinInBackProg (env, (j0, j1, deg2, pHead2))
    let res := (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2)
    let pHead3 := match res.2.1 with | [] => U.n | v :: _ => v.val
    let tEnd := (Memory.spec 0).clientState s prog
    tsinInBackProgSafe wBit (env, (j0, j1, deg2, pHead2)) s ∧
    (Memory.spec wBit).ValidHistory s ((Memory.spec wBit).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * (L.inBack w).length +
      5 * (absorbedCard res.2.2 - absorbedCard par2) ∧
    absorbedCard par2 ≤ absorbedCard res.2.2 ∧
    (Memory.spec 0).clientResult s prog = (j1, j1, res.1, pHead3) ∧
    tEnd.frontier = s.frontier ∧
    ListAt tEnd.mem nextB U.n pHead3 res.2.1 ∧
    (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2.2 x).val) ∧
    (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
  let L := tsinListsOfTree T hroot order hlen htin_ord
  let adjIn : Fin U.n → List (Fin U.n) := adjFromPairs U.n (inBackPairsOf T)
  let env := (((inEdgeB, tinB), (toutB, curDegB)), ((dsuParB, nextB), (w.val, U.n)))
  let stepX : (ℕ × List (Fin U.n) × (Fin U.n → Fin U.n)) → Fin U.n →
      ℕ × List (Fin U.n) × (Fin U.n → Fin U.n) := fun (dg, P, pr) x =>
    let r := tsinAbsorbPrefix T w x st.curDeg dg P pr
    (r.1 - 2, r.2.1, r.2.2)
  have hmap : (L.inBack w).map T.loEp = adjIn w :=
    map_loEp_inBack_eq T hroot order hlen htin_ord w
  have hfold_eq : (L.inBack w).foldl (tsinInBackStep T st w) (deg2, P2, par2) =
      (adjIn w).foldl stepX (deg2, P2, par2) := by
    rw [← hmap, List.foldl_map]; rfl
  have hm_eq : csrOffset adjIn U.n = (inBackPairsOf T).length :=
    csrOffset_adjFromPairs_full (inBackPairsOf T)
  have hoff : csrOffset adjIn (w.val + 1) = csrOffset adjIn w.val + (adjIn w).length :=
    csrOffset_succ_fin' adjIn w
  have hj1_le : csrOffset adjIn (w.val + 1) ≤ (inBackPairsOf T).length :=
    hm_eq ▸ csrOffset_mono adjIn (Nat.succ_le_of_lt w.isLt)
  have hsum_le : ∀ Q : List (Fin U.n), (Q.map fun v => st.curDeg v - 2).sum ≤
      (Q.map st.curDeg).sum := by
    intro Q; induction Q with
    | nil => simp
    | cons u qs ihq => simp; omega
  have hgo : ∀ (rem idx : ℕ) (dg : ℕ) (P : List (Fin U.n)) (pr : Fin U.n → Fin U.n)
      (pHead : ℕ) (t : Memory.State),
      (hsum : idx + rem = (adjIn w).length) → t.frontier = s.frontier →
      P.Nodup → (∀ v ∈ P, 2 ≤ st.curDeg v) → (∀ v ∈ P, pr v = v) → (∀ v ∈ P, v ≠ w) →
      (∀ v ∈ P, t.mem (curDegB + v.val) = st.curDeg v) →
      ListAt t.mem nextB U.n pHead P →
      (∀ x : Fin U.n, t.mem (dsuParB + x.val) = (pr x).val) →
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → t.mem a = s.mem a) →
      Fits wBit (dg + (P.map st.curDeg).sum + 2) →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinInBackStepProg
        env rem (csrOffset adjIn w.val + idx, csrOffset adjIn (w.val + 1), dg, pHead)
      let res := ((adjIn w).drop idx).foldl stepX (dg, P, pr)
      let pHead' := match res.2.1 with | [] => U.n | v :: _ => v.val
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1) tsinInBackStepProg tsinInBackStepSafe
        wBit env rem (csrOffset adjIn w.val + idx, csrOffset adjIn (w.val + 1), dg, pHead) t ∧
      (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem + 5 * (absorbedCard res.2.2 - absorbedCard pr) ∧
      absorbedCard pr ≤ absorbedCard res.2.2 ∧
      (Memory.spec 0).clientResult t prog =
        (csrOffset adjIn (w.val + 1), csrOffset adjIn (w.val + 1), res.1, pHead') ∧
      tEnd.frontier = s.frontier ∧
      ListAt tEnd.mem nextB U.n pHead' res.2.1 ∧
      (∀ x : Fin U.n, tEnd.mem (dsuParB + x.val) = (res.2.2 x).val) ∧
      (∀ a, a < dsuParB ∨ dsuParB + U.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro idx dg P pr pHead t hsum hfr_t _ _ _ _ _ hls hdsu_t hout_t _
      have hidx : idx = (adjIn w).length := by omega
      subst hidx
      cases P with
      | nil =>
        have hhd : pHead = U.n := hls
        refine ⟨by unfold whileSafe; dsimp only; omega,
          by unfold boundedWhile; exact validHistory_pure _ _ _,
          by unfold boundedWhile; simp [memoryCost_pure],
          by simp,
          by unfold boundedWhile
             rw [clientResult_pure, List.drop_length, List.foldl_nil, hoff, hhd],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
          by unfold boundedWhile; rw [clientState_pure, List.drop_length, List.foldl_nil]; rfl,
          fun x => by
            unfold boundedWhile; rw [clientState_pure, List.drop_length, List.foldl_nil]
            exact hdsu_t x,
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout_t a ha⟩
      | cons v restP =>
        obtain ⟨hhd, hls_rest⟩ := hls
        refine ⟨by unfold whileSafe; dsimp only; omega,
          by unfold boundedWhile; exact validHistory_pure _ _ _,
          by unfold boundedWhile; simp [memoryCost_pure],
          by simp,
          by unfold boundedWhile
             rw [clientResult_pure, List.drop_length, List.foldl_nil, hoff, hhd],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
          by unfold boundedWhile
             rw [clientState_pure, List.drop_length, List.foldl_nil]; exact ⟨rfl, hls_rest⟩,
          fun x => by
            unfold boundedWhile; rw [clientState_pure, List.drop_length, List.foldl_nil]
            exact hdsu_t x,
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout_t a ha⟩
    | succ rem ih =>
      intro idx dg P pr pHead t hsum hfr_t hnd hge hua hne hcd_t hls hdsu_t hout_t hfd
      have hidx_lt : idx < (adjIn w).length := by omega
      have hlt_j : csrOffset adjIn w.val + idx < csrOffset adjIn (w.val + 1) := by omega
      set xF : Fin U.n := (adjIn w)[idx]'hidx_lt
      have hx_mem : t.mem (inEdgeB + (csrOffset adjIn w.val + idx)) = xF.val := by
        rw [hout_t _ (by rcases hdie with h | h <;> omega)]
        have := hcsr.2 w idx hidx_lt; simpa [Nat.add_assoc] using this
      have hti_t : ∀ v : Fin U.n, t.mem (tinB + v.val) = T.tin v := fun v => by
        rw [hout_t _ (by have := v.isLt; rcases hdti with h | h <;> omega)]; exact htin v
      have hto_t : ∀ v : Fin U.n, t.mem (toutB + v.val) = T.tout v := fun v => by
        rw [hout_t _ (by have := v.isLt; rcases hdto with h | h <;> omega)]; exact htout v
      have htx_mem : t.mem (tinB + xF.val) = T.tin xF := hti_t xF
      have hap := absorbPrefix_spec hdti hdto hdcd hdnx (hfit_arr.of_le (by omega))
        (hfr_t ▸ hfr_ti) (hfr_t ▸ hfr_to) (hfr_t ▸ hfr_cd) (hfr_t ▸ hfr_dp) (hfr_t ▸ hfr_nx)
        (T := T) (w := w) (x := xF) (curDeg := st.curDeg) (deg := dg) (par := pr)
        (head := pHead) (P := P) hnd hge hfd hti_t hto_t hcd_t hls hdsu_t
      obtain ⟨pref, remP, hP_eq, _, _, habs_eq⟩ :=
        tsinAbsorbPrefix_props T w xF st.curDeg dg P pr hge
      have hnd_app := List.nodup_append.mp (hP_eq ▸ hnd)
      have hpref_ge : ∀ v ∈ pref, 2 ≤ st.curDeg v := fun v hv =>
        hge v (hP_eq ▸ List.mem_append_left _ hv)
      have hpref_ua : ∀ v ∈ pref, pr v = v := fun v hv =>
        hua v (hP_eq ▸ List.mem_append_left _ hv)
      have hpref_ne : ∀ v ∈ pref, v ≠ w := fun v hv =>
        hne v (hP_eq ▸ List.mem_append_left _ hv)
      have habs_p := tsinAbsorbList_props w st.curDeg dg pr pref hpref_ge
      have hcard_eq : absorbedCard (tsinAbsorbPrefix T w xF st.curDeg dg P pr).2.2 =
          absorbedCard pr + pref.length := by
        rw [habs_eq]; exact absorbedCard_tsinAbsorbList hnd_app.1 hpref_ua hpref_ne
      have hlen_diff : P.length - (tsinAbsorbPrefix T w xF st.curDeg dg P pr).2.1.length =
          pref.length := by
        rw [habs_eq, hP_eq, List.length_append]; dsimp only; omega
      set envP := (((tinB, toutB), (curDegB, dsuParB)), ((nextB, w.val), (T.tin xF, U.n)))
      set aProg := absorbPrefixProg (envP, (pHead, dg))
      set t1 := (Memory.spec 0).clientState t aProg
      set r1 := tsinAbsorbPrefix T w xF st.curDeg dg P pr
      set pHead1 := match r1.2.1 with | [] => U.n | v :: _ => v.val
      have hstep_r : (Memory.spec 0).clientResult t (tsinInBackStepProg
          (env, (csrOffset adjIn w.val + idx, csrOffset adjIn (w.val + 1), dg, pHead))) =
          (csrOffset adjIn w.val + (idx + 1), csrOffset adjIn (w.val + 1), r1.1 - 2, pHead1) := by
        unfold tsinInBackStepProg
        rw [clientResult_bind_read, hx_mem, clientResult_bind_read, htx_mem,
          clientResult_bind, hap.2.2.2.1]
        dsimp only; split_ifs with h2
        · rw [clientResult_pure]; exact Prod.ext (by omega) (Prod.ext rfl (Prod.ext rfl rfl))
        · rw [clientResult_pure]
          exact Prod.ext (by dsimp only; omega)
            (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      have hstep_s : (Memory.spec 0).clientState t (tsinInBackStepProg
          (env, (csrOffset adjIn w.val + idx, csrOffset adjIn (w.val + 1), dg, pHead))) = t1 := by
        unfold tsinInBackStepProg
        rw [clientState_bind_read, hx_mem, clientState_bind_read, htx_mem, clientState_bind]
        split_ifs <;> exact clientState_pure _ _
      have hstep_v : (Memory.spec wBit).ValidHistory t ((Memory.spec wBit).clientHistory t
          (tsinInBackStepProg (env, (csrOffset adjIn w.val + idx,
            csrOffset adjIn (w.val + 1), dg, pHead)))) := by
        unfold tsinInBackStepProg
        refine validHistory_read_bind (by omega) ?_; rw [hx_mem]
        refine validHistory_read_bind (by have := xF.isLt; omega) ?_; rw [htx_mem]
        refine validHistory_bind_step hap.2.1 ?_
        split_ifs <;> exact validHistory_pure _ _ _
      have hstep_m : memoryCost (tsinInBackStepProg (env, (csrOffset adjIn w.val + idx,
          csrOffset adjIn (w.val + 1), dg, pHead))) t ≤ 4 + 5 * pref.length := by
        unfold tsinInBackStepProg
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hx_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htx_mem,
          memoryCost_bind']
        have hmc_a : memoryCost aProg t ≤ 5 * pref.length + 2 := by
          rw [← hlen_diff]; exact hap.2.2.1
        split_ifs <;> (rw [memoryCost_pure]; change 1 + (1 + (memoryCost aProg t + 0)) ≤ _; omega)
      have hsafe1 : tsinInBackStepSafe wBit (env, (csrOffset adjIn w.val + idx,
          csrOffset adjIn (w.val + 1), dg, pHead)) t := by
        dsimp only [tsinInBackStepSafe, env]; rw [hx_mem, htx_mem]
        exact ⟨hfit_arr.of_le (by omega), hfit_arr.of_le (by have := xF.isLt; omega),
          hfit_arr.of_le (by omega), hfd.of_le (by omega), hap.1⟩
      have hrem_ua : ∀ v ∈ r1.2.1, r1.2.2 v = v := by
        intro v hv
        rw [habs_eq] at hv ⊢
        have hnp : v ∉ pref := fun hp => hnd_app.2.2 v hp v hv rfl
        rw [habs_p.2.2 v hnp]; exact hua v (hP_eq ▸ List.mem_append_right _ hv)
      have hrem_sub : ∀ v ∈ r1.2.1, v ∈ P := fun v hv => by
        rw [habs_eq] at hv; exact hP_eq ▸ List.mem_append_right _ hv
      have hfd1 : Fits wBit (r1.1 - 2 + (r1.2.1.map st.curDeg).sum + 2) := by
        have hle_deg : r1.1 + (r1.2.1.map st.curDeg).sum ≤ dg + (P.map st.curDeg).sum := by
          rw [habs_eq]; dsimp only; rw [habs_p.1, hP_eq, List.map_append, List.sum_append]
          have := hsum_le pref; omega
        exact hfd.of_le (by omega)
      have hcd1 : ∀ v ∈ r1.2.1, t1.mem (curDegB + v.val) = st.curDeg v := fun v hv => by
        rw [hap.2.2.2.2.2.2.2 _ (by have := v.isLt; rcases hdcd with h | h <;> omega)]
        exact hcd_t v (hrem_sub v hv)
      have hih := ih (idx + 1) (r1.1 - 2) r1.2.1 r1.2.2 pHead1 t1 (by omega)
        (hap.2.2.2.2.1.trans hfr_t) (by rw [habs_eq]; exact hnd_app.2.1)
        (fun v hv => hge v (hrem_sub v hv)) hrem_ua (fun v hv => hne v (hrem_sub v hv))
        hcd1 hap.2.2.2.2.2.1 hap.2.2.2.2.2.2.1
        (fun a ha => (hap.2.2.2.2.2.2.2 a ha).trans (hout_t a ha)) hfd1
      have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ × ℕ) => p.1 < p.2.1)
        (body := tsinInBackStepProg) (g := env) (n := rem)
        (a := (csrOffset adjIn w.val + idx, csrOffset adjIn (w.val + 1), dg, pHead)) hlt_j
      have hdrop : (adjIn w).drop idx = xF :: (adjIn w).drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx_lt
      refine ⟨by unfold whileSafe; dsimp only [env]; rw [ite_eq_left hlt_j]
                 exact ⟨hsafe1, by rw [hstep_r, hstep_s]; exact hih.1⟩,
        by rw [hbw]; exact validHistory_bind_step hstep_v (by rw [hstep_r, hstep_s]; exact hih.2.1),
        by rw [hbw, memoryCost_bind', hstep_r, hstep_s, hdrop, List.foldl_cons]
           have := hih.2.2.1; have := hih.2.2.2.1; dsimp only [stepX, r1] at *; omega,
        by rw [hdrop, List.foldl_cons]
           have := hih.2.2.2.1; dsimp only [stepX, r1] at *; omega,
        by rw [hbw, clientResult_bind, hstep_r, hstep_s, hdrop, List.foldl_cons]
           exact hih.2.2.2.2.1,
        by rw [hbw, clientState_bind, hstep_r, hstep_s]; exact hih.2.2.2.2.2.1,
        by rw [hbw, clientState_bind, hstep_r, hstep_s, hdrop, List.foldl_cons]
           exact hih.2.2.2.2.2.2.1,
        fun x => by rw [hbw, clientState_bind, hstep_r, hstep_s, hdrop, List.foldl_cons]
                    exact hih.2.2.2.2.2.2.2.1 x,
        fun a ha => by rw [hbw, clientState_bind, hstep_r, hstep_s]
                       exact hih.2.2.2.2.2.2.2.2 a ha⟩
  have h0 := hgo (adjIn w).length 0 deg2 P2 par2 pHead2 s (Nat.zero_add _) rfl
    hP2_nd hP2_ge hP2_ua hP2_ne hcd hlist hdsu (fun _ _ => rfl) hfit_deg
  have hdiff : csrOffset adjIn (w.val + 1) - csrOffset adjIn w.val = (adjIn w).length := by omega
  have hlen_in : (adjIn w).length = (L.inBack w).length := by rw [← hmap, List.length_map]
  dsimp only [tsinInBackProgSafe, tsinInBackProg, adjIn] at hdiff hoff h0 ⊢
  rw [hdiff]
  refine ⟨⟨by omega, by simpa using h0.1⟩,
    by simpa using h0.2.1,
    by rw [← hlen_in, hfold_eq]; simpa using h0.2.2.1,
    by rw [hfold_eq]; simpa using h0.2.2.2.1,
    by rw [hfold_eq]; simpa using h0.2.2.2.2.1,
    by simpa using h0.2.2.2.2.2.1,
    by rw [hfold_eq]; simpa using h0.2.2.2.2.2.2.1,
    fun x => by rw [hfold_eq]; simpa using h0.2.2.2.2.2.2.2.1 x,
    fun a ha => by simpa using h0.2.2.2.2.2.2.2.2 a ha⟩

end Papers.arxiv_2605_13074
