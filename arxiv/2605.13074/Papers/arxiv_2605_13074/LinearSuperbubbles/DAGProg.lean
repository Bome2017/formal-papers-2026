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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGOrderProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGBoundsProg
import CslibFrontier.Tactic.Realize

/-!
# Engine 1 (Word-RAM): Linear-Time Weak Superbubbles in a DAG

Implements Pass 5 (monotone stack) and composes Passes 1–5 into `dagSuperbubblesProg`, certifying
exact linear-time enumeration of `dagSuperbubbles G` on any acyclic CSR graph `G` in `O(n + m)`
memory operations with zero absorbed local work.

## Main definitions

* `dagSuperbubblesProg`: 5-pass Word-RAM program writing `dagSuperbubbles G` into `outB`.

## Main results

* `dagSuperbubblesProg_realizes`: exact-basis `Realizes .exact` certificate with zero local work.
* `dagSuperbubblesProg_spec`: exactness (`PairsAt (dagSuperbubbles G) outB`), `ValidHistory`,
  memory framing, and `O(n + m)` memory cost bound.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 5: Monotone stack (`dagPopStep`, `dagStackIterStep`) -/

private def dagPopStep : (ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((mStkB, thresh), (sp, acc, _active)) => do
    let top := sp - 1
    let base := mStkB + top + top
    let l ← Memory.read base
    let seg ← Memory.read (base + 1)
    if thresh ≤ l then
      let acc' := if acc < seg then seg else acc
      if top = 0 then
        pure (0, acc', 0)
      else
        pure (top, acc', 1)
    else
      pure (sp, acc, 0)

private def dagPopSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let ((mStkB, _thresh), (sp, _acc, _active)) := d
  1 ≤ sp ∧ Fits w 1 ∧ Fits w (mStkB + (sp - 1) + (sp - 1) + 1)

private theorem dagPopStep_realizes :
    Realizes .exact dagPopStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) dagPopSafe (fun _ _ => 0) := by
  unfold dagPopStep
  realize
  all_goals (
    rcases d with ⟨⟨mStkB, thresh⟩, ⟨sp, acc, act⟩⟩
    dsimp only [dagPopSafe] at *
    first | exact h.1 | exact h.2.1 | exact h.2.2.of_le (by omega))

private theorem memoryCost_dagPopStep (x : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    memoryCost (dagPopStep x) s = 2 := by
  rcases x with ⟨⟨mStkB, thresh⟩, ⟨sp, acc, act⟩⟩
  unfold dagPopStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs <;> simp [memoryCost_pure]

private theorem memoryCost_dagPopStep_pos (x : (ℕ × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (dagPopStep x) s := by
  rw [memoryCost_dagPopStep]; omega

/-- Stack contents stored bottom-to-top in `mStkB[0 .. 2*stk.length - 1]`. -/
private def MStkAt (stk : List (ℕ × ℕ)) (mStkB : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < stk.length),
    let p := stk.reverse[k]'(by rw [List.length_reverse]; exact hk)
    mem (mStkB + k + k) = p.1 ∧ mem (mStkB + k + k + 1) = p.2

private theorem mStkAt_cons {p : ℕ × ℕ} {rest : List (ℕ × ℕ)} {mStkB : ℕ} {mem : ℕ → ℕ}
    (h : MStkAt (p :: rest) mStkB mem) :
    MStkAt rest mStkB mem ∧
    mem (mStkB + rest.length + rest.length) = p.1 ∧
    mem (mStkB + rest.length + rest.length + 1) = p.2 := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have h1 := h k (by simp; omega)
    dsimp only at h1 ⊢
    simp only [List.reverse_cons, List.getElem_append_left, List.length_reverse, hk] at h1
    exact h1
  · have h1 := (h rest.length (by simp)).1
    simp only [List.reverse_cons, List.getElem_append_right, List.length_reverse, le_rfl,
      Nat.sub_self, List.getElem_cons_zero] at h1
    exact h1
  · have h1 := (h rest.length (by simp)).2
    simp only [List.reverse_cons, List.getElem_append_right, List.length_reverse, le_rfl,
      Nat.sub_self, List.getElem_cons_zero] at h1
    exact h1

private theorem dagPop_spec {w : ℕ} {mStkB thresh : ℕ}
    (hfit : Fits w 1) {s : Memory.State} :
    ∀ (stk : List (ℕ × ℕ)) (acc : ℕ),
      0 < stk.length →
      Fits w (mStkB + stk.length + stk.length) →
      mStkB + 2 * stk.length ≤ s.frontier →
      MStkAt stk mStkB s.mem →
      let (stk1, acc1) := dagPopWhile thresh stk acc
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
        (mStkB, thresh) (stk.length + 1) (stk.length, acc, 1)
      whileSafe (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep dagPopSafe w
        (mStkB, thresh) (stk.length + 1) (stk.length, acc, 1) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 * (stk.length - stk1.length) + 2 ∧
      (Memory.spec 0).clientResult s prog = (stk1.length, acc1, 0) ∧
      (Memory.spec 0).clientState s prog = s := by
  intro stk
  induction stk with
  | nil => intro _ hlen; simp at hlen
  | cons p rest ih =>
    intro acc _ hfits hfr hmstk
    rcases p with ⟨l, seg⟩
    obtain ⟨hrest_stk, hl_mem, hseg_mem⟩ := mStkAt_cons hmstk
    have hgt1 : (fun (_ : ℕ × ℕ) (q : ℕ × ℕ × ℕ) => 0 < q.2.2)
        (mStkB, thresh) (rest.length + 1, acc, 1) := Nat.zero_lt_one
    have hsafe : dagPopSafe w ((mStkB, thresh), (rest.length + 1, acc, 1)) s :=
      ⟨Nat.succ_le_succ (Nat.zero_le _), hfit, hfits.of_le (by simp; omega)⟩
    have hstep_vh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (dagPopStep ((mStkB, thresh), (rest.length + 1, acc, 1)))) := by
      unfold dagPopStep
      refine validHistory_read_bind (by simp at hfr; omega)
        (validHistory_read_bind (by simp at hfr; omega) ?_)
      split_ifs <;> exact validHistory_pure _ _ _
    have hstep_st : (Memory.spec 0).clientState s
        (dagPopStep ((mStkB, thresh), (rest.length + 1, acc, 1))) = s := by
      unfold dagPopStep
      rw [clientState_bind_read, clientState_bind_read]
      split_ifs <;> exact clientState_pure _ _
    rw [dagPopWhile_cons]
    by_cases hpop : thresh ≤ l
    · rw [ite_eq_left hpop]
      set acc' := max acc seg
      have hacc'_eq : (if acc < seg then seg else acc) = acc' := by
        dsimp only [acc']; split_ifs <;> omega
      cases rest with
      | nil =>
        simp only [List.length_nil, Nat.zero_add] at hgt1 hsafe hstep_vh hstep_st
        have hstep_res : (Memory.spec 0).clientResult s
            (dagPopStep ((mStkB, thresh), (1, acc, 1))) = (0, acc', 0) := by
          unfold dagPopStep
          rw [clientResult_bind_read, clientResult_bind_read]
          dsimp only
          rw [Nat.sub_self]
          simp only [List.length_nil] at hl_mem hseg_mem
          rw [hl_mem, hseg_mem, ite_eq_left hpop, hacc'_eq, ite_eq_left rfl, clientResult_pure]
        have hstop0 : ¬(fun (_ : ℕ × ℕ) (q : ℕ × ℕ × ℕ) => 0 < q.2.2)
            (mStkB, thresh) (0, acc', 0) := by dsimp only; omega
        have hrem_pure : boundedWhile (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep
            (mStkB, thresh) 1 (0, acc', 0) = pure (0, acc', 0) :=
          boundedWhile_of_not (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep _ _ _ hstop0
        simp only [dagPopWhile_nil, List.length_singleton]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · unfold whileSafe
          rw [ite_eq_left hgt1, hstep_res, hstep_st]
          exact ⟨hsafe, by unfold whileSafe; rw [ite_eq_right hstop0]; trivial⟩
        · have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
              (dagPopStep ((mStkB, thresh), (1, acc, 1)) >>= fun a' =>
                boundedWhile (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep
                  (mStkB, thresh) 1 a')) :=
            validHistory_bind_step hstep_vh (by
              rw [hstep_res, hstep_st, hrem_pure]; exact validHistory_pure _ _ _)
          simpa only [boundedWhile, hgt1, ↓reduceIte] using hvh1
        · conv_lhs => unfold boundedWhile
          rw [ite_eq_left hgt1, memoryCost_bind', memoryCost_dagPopStep, hstep_res, hstep_st,
            hrem_pure, memoryCost_pure]
          omega
        · conv_lhs => unfold boundedWhile
          rw [ite_eq_left hgt1, clientResult_bind, hstep_res, hstep_st, hrem_pure,
            clientResult_pure]; rfl
        · conv_lhs => unfold boundedWhile
          rw [ite_eq_left hgt1, clientState_bind, hstep_res, hstep_st, hrem_pure,
            clientState_pure]
      | cons p2 rest2 =>
        have hstep_res : (Memory.spec 0).clientResult s
            (dagPopStep ((mStkB, thresh), ((p2 :: rest2).length + 1, acc, 1))) =
            ((p2 :: rest2).length, acc', 1) := by
          unfold dagPopStep
          rw [clientResult_bind_read, clientResult_bind_read]
          dsimp only
          rw [Nat.add_sub_cancel, hl_mem, hseg_mem, ite_eq_left hpop, hacc'_eq,
            ite_eq_right (by simp), clientResult_pure]
        have hrec := ih acc' (by simp) (hfits.of_le (by simp; omega)) (by simp at hfr ⊢; omega)
          hrest_stk
        cases hpw : dagPopWhile thresh (p2 :: rest2) acc' with
        | mk stk1 acc1 =>
          rw [hpw] at hrec
          dsimp only at hrec ⊢
          have hlen_le : stk1.length ≤ (p2 :: rest2).length := by
            have hle_pop : ∀ (l : List (ℕ × ℕ)) (a : ℕ),
                (dagPopWhile thresh l a).1.length ≤ l.length := by
              intro l; induction l with
              | nil => intro _; simp [dagPopWhile_nil]
              | cons hd tl ihp =>
                intro a; rw [dagPopWhile_cons]; split_ifs
                · exact le_trans (ihp _) (Nat.le_succ _)
                · exact le_rfl
            have := hle_pop (p2 :: rest2) acc'; rwa [hpw] at this
          rw [show ((l, seg) :: p2 :: rest2).length = (p2 :: rest2).length + 1 from rfl]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold whileSafe
            rw [ite_eq_left hgt1, hstep_res, hstep_st]
            exact ⟨hsafe, hrec.1⟩
          · have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
                (dagPopStep ((mStkB, thresh), ((p2 :: rest2).length + 1, acc, 1)) >>= fun a' =>
                  boundedWhile (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep
                    (mStkB, thresh) ((p2 :: rest2).length + 1) a')) :=
              validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
            simpa only [boundedWhile, hgt1, ↓reduceIte] using hvh1
          · conv_lhs => unfold boundedWhile
            rw [ite_eq_left hgt1, memoryCost_bind', memoryCost_dagPopStep, hstep_res, hstep_st]
            have := hrec.2.2.1
            omega
          · conv_lhs => unfold boundedWhile
            rw [ite_eq_left hgt1, clientResult_bind, hstep_res, hstep_st]
            exact hrec.2.2.2.1
          · conv_lhs => unfold boundedWhile
            rw [ite_eq_left hgt1, clientState_bind, hstep_res, hstep_st]
            exact hrec.2.2.2.2
    · rw [ite_eq_right hpop]
      dsimp only
      have hstep_res : (Memory.spec 0).clientResult s
          (dagPopStep ((mStkB, thresh), (rest.length + 1, acc, 1))) =
          (rest.length + 1, acc, 0) := by
        unfold dagPopStep
        rw [clientResult_bind_read, clientResult_bind_read]
        dsimp only
        rw [Nat.add_sub_cancel, hl_mem, hseg_mem, ite_eq_right hpop, clientResult_pure]
      have hstop0 : ¬(fun (_ : ℕ × ℕ) (q : ℕ × ℕ × ℕ) => 0 < q.2.2)
          (mStkB, thresh) (rest.length + 1, acc, 0) := by dsimp only; omega
      have hrem_pure : boundedWhile (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep
          (mStkB, thresh) (rest.length + 1) (rest.length + 1, acc, 0) =
          pure (rest.length + 1, acc, 0) :=
        boundedWhile_of_not (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep _ _ _ hstop0
      rw [show ((l, seg) :: rest).length = rest.length + 1 from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold whileSafe
        rw [ite_eq_left hgt1, hstep_res, hstep_st]
        exact ⟨hsafe, by unfold whileSafe; rw [ite_eq_right hstop0]; trivial⟩
      · have hvh1 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (dagPopStep ((mStkB, thresh), (rest.length + 1, acc, 1)) >>= fun a' =>
              boundedWhile (fun _ (q : ℕ × ℕ × ℕ) => 0 < q.2.2) dagPopStep
                (mStkB, thresh) (rest.length + 1) a')) :=
          validHistory_bind_step hstep_vh (by
            rw [hstep_res, hstep_st, hrem_pure]; exact validHistory_pure _ _ _)
        simpa only [boundedWhile, hgt1, ↓reduceIte] using hvh1
      · conv_lhs => unfold boundedWhile
        rw [ite_eq_left hgt1, memoryCost_bind', memoryCost_dagPopStep, hstep_res, hstep_st,
          hrem_pure, memoryCost_pure]
        omega
      · conv_lhs => unfold boundedWhile
        rw [ite_eq_left hgt1, clientResult_bind, hstep_res, hstep_st, hrem_pure, clientResult_pure]
      · conv_lhs => unfold boundedWhile
        rw [ite_eq_left hgt1, clientState_bind, hstep_res, hstep_st, hrem_pure, clientState_pure]

private def dagStackIterStep :
    ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | (((((inMinB, outMaxB), ordB), (mStkB, outB)), _n), (r, sp, outCnt)) => do
    let im ← Memory.read (inMinB + r)
    let om ← Memory.read (outMaxB + r)
    let vr ← Memory.read (ordB + r)
    if sp = 0 then
      Memory.write mStkB r
      Memory.write (mStkB + 1) om
      pure (r + 1, 1, outCnt)
    else
      let popRes ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
        (mStkB, im) (sp + 1) (sp, 0, 1)
      let sp1 := popRes.1
      let acc := popRes.2.1
      if sp1 = 0 then
        Memory.write mStkB r
        Memory.write (mStkB + 1) om
        pure (r + 1, 1, outCnt)
      else
        let top := sp1 - 1
        let base := mStkB + top + top
        let l ← Memory.read base
        let seg ← Memory.read (base + 1)
        let vl ← Memory.read (ordB + l)
        let newSeg := if seg < acc then acc else seg
        Memory.write (base + 1) newSeg
        Memory.write (mStkB + sp1 + sp1) r
        Memory.write (mStkB + sp1 + sp1 + 1) om
        if newSeg ≤ r then
          Memory.write (outB + outCnt + outCnt) vl
          Memory.write (outB + outCnt + outCnt + 1) vr
          pure (r + 1, sp1 + 1, outCnt + 1)
        else
          pure (r + 1, sp1 + 1, outCnt)

private def dagStackIterSafe (w : ℕ)
    (d : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((((inMinB, outMaxB), ordB), (mStkB, outB)), n), (r, sp, outCnt)) := d
  r < n ∧ sp ≤ r ∧ outCnt ≤ r ∧
  Fits w 1 ∧ Fits w (inMinB + n) ∧ Fits w (outMaxB + n) ∧ Fits w (ordB + n) ∧
  Fits w (mStkB + 2 * n + 2) ∧ Fits w (outB + 2 * n + 2) ∧
  mStkB + 2 * n ≤ s.frontier ∧
  (sp ≠ 0 → ∃ stk : List (ℕ × ℕ), stk.length = sp ∧ MStkAt stk mStkB s.mem ∧
    ∀ p ∈ stk, p.1 < n)

private theorem dagStackIterStep_realizes :
    Realizes .exact dagStackIterStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) dagStackIterSafe (fun _ _ => 0) := by
  unfold dagStackIterStep
  have hq : ∀ x s, 1 ≤ memoryCost (dagPopStep x) s := memoryCost_dagPopStep_pos
  realize [dagPopStep_realizes, hq]
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨imB, omB⟩, ordB⟩, ⟨mStkB, outB⟩⟩, n⟩, ⟨r, sp, outCnt⟩⟩
    dsimp only [dagStackIterSafe] at *
    obtain ⟨hrn, hspr, houtr, hf1, hfim, hfom, hford, hfmstk, hfout, hfrmstk, hstk_ex⟩ := h
    try exact hf1
    try exact hfim.of_le (by omega)
    try exact hfom.of_le (by omega)
    try exact hford.of_le (by omega)
    try exact hfmstk.of_le (by omega)
    try exact hfout.of_le (by omega))
  all_goals (
    have hsp_ne : sp ≠ 0 := ‹¬(sp = 0)›
    obtain ⟨stk, hstkl, hmstk, hlt_n⟩ := hstk_ex hsp_ne
    have hpop := dagPop_spec (thresh := s.mem (imB + r)) hf1 stk 0 (by omega)
      (hfmstk.of_le (by omega)) (by omega) hmstk
    cases hpw : dagPopWhile (s.mem (imB + r)) stk 0 with
    | mk stk1 acc1 =>
      rw [hpw] at hpop
      dsimp only at hpop
      have hsub_len : stk1.length ≤ stk.length ∧ ∀ p ∈ stk1, p ∈ stk := by
        have hlem : ∀ (th : ℕ) (l : List (ℕ × ℕ)) (a : ℕ),
            (dagPopWhile th l a).1.length ≤ l.length ∧
            ∀ p ∈ (dagPopWhile th l a).1, p ∈ l := by
          intro th l; induction l with
          | nil => intro _; simp [dagPopWhile_nil]
          | cons hd tl ihp =>
            intro a; rw [dagPopWhile_cons]; split_ifs
            · exact ⟨le_trans (ihp _).1 (Nat.le_succ _),
                fun p hp => List.mem_cons_of_mem _ ((ihp _).2 p hp)⟩
            · exact ⟨le_rfl, fun _ hp => hp⟩
        have := hlem (s.mem (imB + r)) stk 0; rwa [hpw] at this
      have hres_eq : (Memory.spec 0).clientResult s
          (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
            (mStkB, s.mem (imB + r)) (sp + 1) (sp, 0, 1)) = (stk1.length, acc1, 0) := by
        simpa [hstkl] using hpop.2.2.2.1
      have hst_eq : (Memory.spec 0).clientState s
          (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
            (mStkB, s.mem (imB + r)) (sp + 1) (sp, 0, 1)) = s := by
        simpa [hstkl] using hpop.2.2.2.2
      first
      | (intro _
         have hws := hpop.1
         rw [hstkl] at hws
         exact whileSafe_mono (s₁ := dagPopSafe)
           (s₂ := fun w x s₁ => dagPopSafe w ((mStkB, s.mem (imB + r)), x.2.1, x.2.2.1, x.2.2.2) s₁)
           (fun _ _ hs => hs) hws)
      | (rw [hres_eq]; dsimp only
         have hsp1_ne : ¬((Memory.spec 0).clientResult s
             (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
               (mStkB, s.mem (imB + r)) (sp + 1) (sp, 0, 1))).1 = 0 := ‹_›
         rw [hres_eq] at hsp1_ne; dsimp only at hsp1_ne; omega)
      | (rw [hres_eq]; dsimp only; exact hfmstk.of_le (by omega))
      | (rw [hres_eq, hst_eq]
         dsimp only
         have hpos_len : 0 < stk1.length := by
           have hsp1_ne : ¬((Memory.spec 0).clientResult s
               (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2) dagPopStep
                 (mStkB, s.mem (imB + r)) (sp + 1) (sp, 0, 1))).1 = 0 := ‹_›
           rw [hres_eq] at hsp1_ne; dsimp only at hsp1_ne; omega
         have hdp_le : ∀ (th : ℕ) (l : List (ℕ × ℕ)) (a : ℕ),
             (dagPopWhile th l a).1.length ≤ l.length := by
           intro th l; induction l with
           | nil => intro _; simp [dagPopWhile_nil]
           | cons hd tl ihp =>
             intro a; rw [dagPopWhile_cons]; split_ifs
             · exact le_trans (ihp _) (Nat.le_succ _)
             · exact le_rfl
         have hl_eq : s.mem (mStkB + (stk1.length - 1) + (stk1.length - 1)) =
             (stk1.reverse[stk1.length - 1]'(by simp; omega)).1 := by
           have hpref : ∀ (th : ℕ) (l : List (ℕ × ℕ)) (a : ℕ) (k : ℕ)
               (hk : k < (dagPopWhile th l a).1.length),
               ((dagPopWhile th l a).1.reverse[k]'(by simp only [List.length_reverse]; exact hk)) =
               (l.reverse[k]'(by have := hdp_le th l a; simp; omega)) := by
             intro th l; induction l with
             | nil => intro _ _ hk; simp [dagPopWhile_nil] at hk
             | cons hd tl ihp =>
               intro a k hk
               simp only [dagPopWhile_cons] at hk ⊢
               split_ifs at hk ⊢
               · have h1 := hdp_le th tl (max a hd.2)
                 refine (ihp _ k hk).trans ?_
                 simp only [List.reverse_cons]
                 rw [List.getElem_append_left (by simp; omega)]
               · rfl
           have hrev_eq := hpref (s.mem (imB + r)) stk 0 (stk1.length - 1)
             (by rw [hpw]; dsimp only; omega)
           have hrev_eq' : stk1.reverse[stk1.length - 1]'(by simp; omega) =
               stk.reverse[stk1.length - 1]'(by simp; omega) := by
             simpa [hpw] using hrev_eq
           rw [hrev_eq']
           have hm := (hmstk (stk1.length - 1) (by omega)).1
           simpa [Nat.two_mul, Nat.add_assoc] using hm
         rw [hl_eq]
         have hmem_top : stk1.reverse[stk1.length - 1]'(by simp; omega) ∈ stk :=
           hsub_len.2 _ (List.mem_reverse.mp (List.getElem_mem _))
         have hlt := hlt_n _ hmem_top
         exact hford.of_le (by omega)))

private theorem memoryCost_dagStackIterStep_pos
    (x : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (dagStackIterStep x) s := by
  rcases x with ⟨⟨⟨⟨⟨imB, omB⟩, ordB⟩, ⟨mStkB, outB⟩⟩, n⟩, ⟨r, sp, outCnt⟩⟩
  unfold dagStackIterStep; rw [memoryCost_bind', memoryCost_read]; omega

private theorem dagStack_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {ordB outMaxB inMinB mStkB outB : ℕ}
    (ho_o : outB + 2 * G.n ≤ ordB) (hor_om : ordB + G.n ≤ outMaxB)
    (hom_im : outMaxB + G.n ≤ inMinB) (him_ms : inMinB + G.n ≤ mStkB)
    (hfit : Fits w (mStkB + 2 * G.n + 2)) {s : Memory.State} (hfrm : mStkB + 2 * G.n ≤ s.frontier)
    (hord : ∀ i (hi : i < G.n),
      s.mem (ordB + i) = ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)).val)
    (hom : ∀ i < G.n, s.mem (outMaxB + i) = dagOutMax G i)
    (him : ∀ i < G.n, s.mem (inMinB + i) = dagInMin G i) :
    let env := ((((inMinB, outMaxB), ordB), (mStkB, outB)), G.n)
    let prog := iterate dagStackIterStep env G.n (0, 0, 0)
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    iterationSafe dagStackIterStep dagStackIterSafe w env G.n (0, 0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 17 * G.n ∧
    res.2.2 = (dagSuperbubbles G).length ∧
    t.frontier = s.frontier ∧
    PairsAt (dagSuperbubbles G) outB t.mem ∧
    (∀ a, ¬((outB ≤ a ∧ a < outB + 2 * G.n) ∨ (mStkB ≤ a ∧ a < mStkB + 2 * G.n)) →
      t.mem a = s.mem a) := by
  have hlen := length_dagOrder hacyc
  set env := ((((inMinB, outMaxB), ordB), (mStkB, outB)), G.n)
  have hgo : ∀ (rem r : ℕ) (t : Memory.State),
      r + rem = G.n → t.frontier = s.frontier →
      ((List.range r).foldl (fun st k => dagStackStep G k st) ([], [])).1.length ≤ r →
      (∀ p ∈ ((List.range r).foldl (fun st k => dagStackStep G k st) ([], [])).1,
        p.1 < r ∧ p.2 ≤ G.n) →
      ((List.range r).foldl (fun st k => dagStackStep G k st) ([], [])).2.length ≤ r →
      MStkAt ((List.range r).foldl (fun st k => dagStackStep G k st) ([], [])).1 mStkB t.mem →
      PairsAt ((List.range r).foldl (fun st k => dagStackStep G k st) ([], [])).2 outB t.mem →
      (∀ a, ¬((outB ≤ a ∧ a < outB + 2 * G.n) ∨ (mStkB ≤ a ∧ a < mStkB + 2 * G.n)) →
        t.mem a = s.mem a) →
      let st_r := (List.range r).foldl (fun st k => dagStackStep G k st) ([], [])
      let p := iterate dagStackIterStep env rem (r, st_r.1.length, st_r.2.length)
      let res := (Memory.spec 0).clientResult t p
      let t' := (Memory.spec 0).clientState t p
      let st_end := (List.range G.n).foldl (fun st k => dagStackStep G k st) ([], [])
      iterationSafe dagStackIterStep dagStackIterSafe w env rem
        (r, st_r.1.length, st_r.2.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t ≤ 17 * rem + 2 * st_r.1.length ∧
      res.2.2 = st_end.2.length ∧
      t'.frontier = s.frontier ∧
      PairsAt st_end.2 outB t'.mem ∧
      (∀ a, ¬((outB ≤ a ∧ a < outB + 2 * G.n) ∨ (mStkB ≤ a ∧ a < mStkB + 2 * G.n)) →
        t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hsum hfr _ _ _ _ hpairs hout
      have hr_eq : r = G.n := by omega
      subst hr_eq
      refine ⟨trivial, validHistory_pure _ _ _,
        by unfold iterate; rw [memoryCost_pure]; exact Nat.zero_le _,
        by unfold iterate; rw [clientResult_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        by unfold iterate; rw [clientState_pure]; exact hpairs,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro r t hsum hfr hstk_le hstk_bnd hout_le hmstk hpairs hout
      have hr : r < G.n := by omega
      set st_r := (List.range r).foldl (fun st k => dagStackStep G k st) ([], [])
      set st_next := (List.range (r + 1)).foldl (fun st k => dagStackStep G k st) ([], [])
      have hst_next : st_next = dagStackStep G r st_r := by
        dsimp only [st_next, st_r]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have him_r : t.mem (inMinB + r) = dagInMin G r :=
        (hout _ (by omega)).trans (him r hr)
      have hom_r : t.mem (outMaxB + r) = dagOutMax G r :=
        (hout _ (by omega)).trans (hom r hr)
      have hord_r : t.mem (ordB + r) = ((dagOrder G)[r]'(by omega)).val :=
        (hout _ (by omega)).trans (hord r hr)
      have hom_le_n : dagOutMax G r ≤ G.n := dagOutMax_le_n hacyc r
      have hstep_safe : dagStackIterSafe w (env, (r, st_r.1.length, st_r.2.length)) t :=
        ⟨hr, hstk_le, hout_le, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit, hfit.of_le (by omega), by omega,
          fun _ => ⟨st_r.1, rfl, hmstk, fun p hp => by have := (hstk_bnd p hp).1; omega⟩⟩
      cases hstk : st_r.1 with
      | nil =>
        have hst_pair : st_r = ([], st_r.2) := Prod.ext hstk rfl
        have hnext_eq : st_next = ([(r, dagOutMax G r)], st_r.2) := by
          rw [hst_next, hst_pair]; exact dagStackStep_of_pop_nil (dagPopWhile_nil _ _)
        set t₁ : Memory.State :=
          ⟨Function.update (Function.update t.mem mStkB r) (mStkB + 1) (dagOutMax G r),
            t.frontier⟩
        have hstep_res : (Memory.spec 0).clientResult t
            (dagStackIterStep (env, (r, 0, st_r.2.length))) = (r + 1, 1, st_r.2.length) := by
          unfold dagStackIterStep
          rw [clientResult_bind_read, him_r, clientResult_bind_read, hom_r,
            clientResult_bind_read, hord_r, ite_eq_left rfl, clientResult_bind_write,
            clientResult_bind_write, clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t
            (dagStackIterStep (env, (r, 0, st_r.2.length))) = t₁ := by
          unfold dagStackIterStep
          rw [clientState_bind_read, him_r, clientState_bind_read, hom_r,
            clientState_bind_read, hord_r, ite_eq_left rfl, clientState_bind_write,
            clientState_bind_write, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (dagStackIterStep (env, (r, 0, st_r.2.length)))) := by
          unfold dagStackIterStep
          refine validHistory_read_bind (by omega) ?_
          rw [him_r]
          refine validHistory_read_bind (by omega) ?_
          rw [hom_r]
          refine validHistory_read_bind (by omega) ?_
          rw [hord_r, ite_eq_left rfl]
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _))
        have hstep_mc : memoryCost (dagStackIterStep (env, (r, 0, st_r.2.length))) t = 5 := by
          unfold dagStackIterStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            him_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hom_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hord_r, ite_eq_left rfl, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hrec := ih (r + 1) t₁ (by omega) hfr
          (by change st_next.1.length ≤ r + 1; rw [hnext_eq]; simp)
          (by
            change ∀ p ∈ st_next.1, p.1 < r + 1 ∧ p.2 ≤ G.n
            rw [hnext_eq]; intro p hp
            rw [List.mem_singleton.mp hp]; exact ⟨by omega, hom_le_n⟩)
          (by change st_next.2.length ≤ r + 1; rw [hnext_eq]; dsimp only; omega)
          (by
            change MStkAt st_next.1 mStkB t₁.mem
            rw [hnext_eq]; intro k hk
            have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
            subst hk0
            dsimp only [t₁]
            simp only [Nat.add_zero, List.reverse_singleton, List.getElem_singleton]
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
              by rw [Function.update_self]⟩)
          (by
            change PairsAt st_next.2 outB t₁.mem
            rw [hnext_eq]; intro k hk; dsimp only [t₁]
            have hk_lt : k < r := lt_of_lt_of_le hk hout_le
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpairs k hk)
          (fun a ha => by
            dsimp only [t₁]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hout a ha)
        have hst_len0 : st_r.1.length = 0 := by rw [hstk]; rfl
        have hnext_len1 : st_next.1.length = 1 := by rw [hnext_eq]; rfl
        have hnext_out : st_next.2.length = st_r.2.length := by rw [hnext_eq]
        change iterationSafe dagStackIterStep dagStackIterSafe w env (rem + 1)
            (r, st_r.1.length, st_r.2.length) t ∧ _
        rw [hst_len0] at hstep_safe ⊢
        change iterationSafe dagStackIterStep dagStackIterSafe w env rem
            (r + 1, st_next.1.length, st_next.2.length) t₁ ∧ _ at hrec
        rw [hnext_len1, hnext_out] at hrec
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
              fun a' => iterate dagStackIterStep env rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · change memoryCost (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
            fun a' => iterate dagStackIterStep env rem a') t ≤ _
          rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]; have := hrec.2.2.1; omega
        · change ((Memory.spec 0).clientResult t (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
            fun a' => iterate dagStackIterStep env rem a')).2.2 = _
          rw [clientResult_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · change ((Memory.spec 0).clientState t (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
            fun a' => iterate dagStackIterStep env rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1
        · change PairsAt _ outB ((Memory.spec 0).clientState t
            (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
              fun a' => iterate dagStackIterStep env rem a')).mem
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1
        · intro a ha
          change ((Memory.spec 0).clientState t (dagStackIterStep (env, (r, 0, st_r.2.length)) >>=
            fun a' => iterate dagStackIterStep env rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
      | cons hd tl =>
        set sp := (hd :: tl).length
        have hsp_pos : 0 < sp := by simp [sp]
        have hsp_ne : sp ≠ 0 := by omega
        have hstk_le' : sp ≤ r := by rwa [hstk] at hstk_le
        have hmstk' : MStkAt (hd :: tl) mStkB t.mem := by rwa [hstk] at hmstk
        have hpop := dagPop_spec (thresh := dagInMin G r) (hfit.of_le (by omega))
          (hd :: tl) 0 hsp_pos (hfit.of_le (by omega)) (by omega) hmstk'
        have hdp_le : ∀ (th : ℕ) (l : List (ℕ × ℕ)) (a : ℕ),
            (dagPopWhile th l a).1.length ≤ l.length := by
          intro th l; induction l with
          | nil => intro _; simp [dagPopWhile_nil]
          | cons x xs ihp =>
            intro a; rw [dagPopWhile_cons]; split_ifs
            · exact le_trans (ihp _) (Nat.le_succ _)
            · exact le_rfl
        have hpop_props : ∀ (th : ℕ) (l : List (ℕ × ℕ)) (a : ℕ),
            (∀ p ∈ l, p.1 < r ∧ p.2 ≤ G.n) → a ≤ G.n →
            (dagPopWhile th l a).1.length ≤ l.length ∧ (dagPopWhile th l a).2 ≤ G.n ∧
            (∀ p ∈ (dagPopWhile th l a).1, p.1 < r ∧ p.2 ≤ G.n) ∧
            (∀ k (hk : k < (dagPopWhile th l a).1.length),
              (dagPopWhile th l a).1.reverse[k]'(by simp only [List.length_reverse]; exact hk) =
              l.reverse[k]'(by have := hdp_le th l a; simp only [List.length_reverse]; omega)) := by
          intro th l; induction l with
          | nil => intro a _ ha; exact ⟨le_rfl, ha, fun _ hp => by simp [dagPopWhile_nil] at hp,
              fun _ hk => by simp [dagPopWhile_nil] at hk⟩
          | cons x xs ihp =>
            intro a hall ha
            simp only [dagPopWhile_cons]
            split_ifs
            · have hx := hall x List.mem_cons_self
              have hrec := ihp (max a x.2)
                (fun p hp => hall p (List.mem_cons_of_mem _ hp)) (by omega)
              refine ⟨le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2.1, fun k hk => ?_⟩
              refine (hrec.2.2.2 k hk).trans ?_
              simp only [List.reverse_cons]
              rw [List.getElem_append_left (by have := hdp_le th xs (max a x.2); simp; omega)]
            · exact ⟨le_rfl, ha, hall, fun _ _ => rfl⟩
        have hpp := hpop_props (dagInMin G r) (hd :: tl) 0
          (fun p hp => hstk_bnd p (by rw [hstk]; exact hp)) (Nat.zero_le _)
        cases hpw : dagPopWhile (dagInMin G r) (hd :: tl) 0 with
        | mk stk1 acc1 =>
          rw [hpw] at hpop
          dsimp only at hpop
          have hstk1_le : stk1.length ≤ (hd :: tl).length := by simpa [hpw] using hpp.1
          have hacc1_le : acc1 ≤ G.n := by simpa [hpw] using hpp.2.1
          have hstk1_bnd : ∀ p ∈ stk1, p.1 < r ∧ p.2 ≤ G.n := by simpa [hpw] using hpp.2.2.1
          have hstk1_pref : ∀ k (hk : k < stk1.length),
              stk1.reverse[k]'(by simp only [List.length_reverse]; exact hk) =
              (hd :: tl).reverse[k]'(by simp only [List.length_reverse]; omega) := fun k hk => by
            have h := hpp.2.2.2 k (by rw [hpw]; exact hk)
            simpa [hpw] using h
          have hmstk1 : MStkAt stk1 mStkB t.mem := fun k hk => by
            rw [hstk1_pref k hk]; exact hmstk' k (lt_of_lt_of_le hk hstk1_le)
          have hst_pair : st_r = (hd :: tl, st_r.2) := Prod.ext hstk rfl
          cases stk1 with
          | nil =>
            have hnext_eq : st_next = ([(r, dagOutMax G r)], st_r.2) := by
              rw [hst_next, hst_pair]; exact dagStackStep_of_pop_nil hpw
            set t₁ : Memory.State :=
              ⟨Function.update (Function.update t.mem mStkB r) (mStkB + 1) (dagOutMax G r),
                t.frontier⟩
            have hstep_res : (Memory.spec 0).clientResult t
                (dagStackIterStep (env, (r, sp, st_r.2.length))) = (r + 1, 1, st_r.2.length) := by
              unfold dagStackIterStep
              rw [clientResult_bind_read, him_r, clientResult_bind_read, hom_r,
                clientResult_bind_read, hord_r, ite_eq_right hsp_ne, clientResult_bind,
                hpop.2.2.2.1, hpop.2.2.2.2, List.length_nil]
              dsimp only
              rw [ite_eq_left rfl, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure]
            have hstep_st : (Memory.spec 0).clientState t
                (dagStackIterStep (env, (r, sp, st_r.2.length))) = t₁ := by
              unfold dagStackIterStep
              rw [clientState_bind_read, him_r, clientState_bind_read, hom_r,
                clientState_bind_read, hord_r, ite_eq_right hsp_ne, clientState_bind,
                hpop.2.2.2.1, hpop.2.2.2.2, List.length_nil]
              dsimp only
              rw [ite_eq_left rfl, clientState_bind_write, clientState_bind_write, clientState_pure]
            have hstep_vh : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t
                  (dagStackIterStep (env, (r, sp, st_r.2.length)))) := by
              unfold dagStackIterStep
              refine validHistory_read_bind (by omega) ?_
              rw [him_r]
              refine validHistory_read_bind (by omega) ?_
              rw [hom_r]
              refine validHistory_read_bind (by omega) ?_
              rw [hord_r, ite_eq_right hsp_ne]
              refine validHistory_bind_step hpop.2.1 ?_
              rw [hpop.2.2.2.1, hpop.2.2.2.2, List.length_nil]
              dsimp only
              rw [ite_eq_left rfl]
              exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                  (validHistory_pure _ _ _))
            have hstep_mc : memoryCost (dagStackIterStep (env, (r, sp, st_r.2.length))) t ≤
                5 + (2 * sp + 2) := by
              unfold dagStackIterStep
              rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                him_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                hom_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                hord_r, ite_eq_right hsp_ne, memoryCost_bind', hpop.2.2.2.1, hpop.2.2.2.2,
                List.length_nil]
              dsimp only
              rw [ite_eq_left rfl, memoryCost_bind', memoryCost_write, clientState_write,
                memoryCost_bind', memoryCost_write, memoryCost_pure]
              have hpm := hpop.2.2.1
              simp only [List.length_nil, Nat.sub_zero] at hpm
              dsimp only [sp]
              omega
            have hrec := ih (r + 1) t₁ (by omega) hfr
              (by change st_next.1.length ≤ r + 1; rw [hnext_eq]; simp)
              (by
                change ∀ p ∈ st_next.1, p.1 < r + 1 ∧ p.2 ≤ G.n
                rw [hnext_eq]; intro p hp
                rw [List.mem_singleton.mp hp]; exact ⟨by omega, hom_le_n⟩)
              (by change st_next.2.length ≤ r + 1; rw [hnext_eq]; dsimp only; omega)
              (by
                change MStkAt st_next.1 mStkB t₁.mem
                rw [hnext_eq]; intro k hk
                have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
                subst hk0
                dsimp only [t₁]
                simp only [Nat.add_zero, List.reverse_singleton, List.getElem_singleton]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_self]⟩)
              (by
                change PairsAt st_next.2 outB t₁.mem
                rw [hnext_eq]; intro k hk; dsimp only [t₁]
                have hk_lt : k < r := lt_of_lt_of_le hk hout_le
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hpairs k hk)
              (fun a ha => by
                dsimp only [t₁]
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hout a ha)
            dsimp only [st_next] at hnext_eq
            simp only [hstk] at hstep_safe ⊢
            simp only [hnext_eq, List.length_singleton] at hrec
            refine ⟨by unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩,
              by unfold iterate; exact validHistory_bind_step hstep_vh
                   (by rw [hstep_res, hstep_st]; exact hrec.2.1),
              by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
                 have := hrec.2.2.1; dsimp only [sp] at hstep_mc ⊢; omega,
              by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1,
              by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1,
              by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                 exact hrec.2.2.2.2.2.1,
              fun a ha => by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                             exact hrec.2.2.2.2.2.2 a ha⟩
          | cons top rest =>
            rcases top with ⟨l, seg⟩
            set sp1 := rest.length + 1
            have hsp1_ne : sp1 ≠ 0 := Nat.succ_ne_zero _
            have htop_bnd := hstk1_bnd (l, seg) List.mem_cons_self
            obtain ⟨hrest_stk, hl_mem, hseg_mem⟩ := mStkAt_cons hmstk1
            have hord_l : t.mem (ordB + l) = ((dagOrder G)[l]'(by omega)).val :=
              (hout _ (by omega)).trans (hord l (by omega))
            set newSeg := max seg acc1
            have hnewSeg_eq : (if seg < acc1 then acc1 else seg) = newSeg := by
              dsimp only [newSeg]; split_ifs <;> omega
            have hnewSeg_le : newSeg ≤ G.n := by omega
            set m1 := Function.update t.mem (mStkB + rest.length + rest.length + 1) newSeg
            set m2 := Function.update m1 (mStkB + sp1 + sp1) r
            set m3 := Function.update m2 (mStkB + sp1 + sp1 + 1) (dagOutMax G r)
            have hrest_le : rest.length + 1 ≤ r := by
              have hsp_eq : tl.length + 1 = sp := rfl
              simp only [List.length_cons] at hstk1_le; omega
            have hmstk_next : MStkAt ((r, dagOutMax G r) :: (l, newSeg) :: rest) mStkB m3 := by
              intro k hk
              simp only [List.length_cons] at hk
              simp only [List.reverse_cons]
              by_cases hk_r : k = rest.length + 1
              · subst hk_r
                rw [List.getElem_append_right (by simp)]
                simp only [List.length_append, List.length_reverse, List.length_singleton,
                  Nat.sub_self, List.getElem_cons_zero]
                dsimp only [m3, m2, sp1]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_self]⟩
              · by_cases hk_l : k = rest.length
                · subst hk_l
                  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
                  simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero]
                  dsimp only [m3, m2, m1, sp1]
                  exact ⟨by
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega)]; exact hl_mem,
                    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_self]⟩
                · have hk_lt : k < rest.length := by omega
                  rw [List.getElem_append_left (by simp only [List.length_append,
                      List.length_reverse, List.length_singleton]; omega),
                    List.getElem_append_left (by simp only [List.length_reverse]; exact hk_lt)]
                  dsimp only [m3, m2, m1, sp1]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact hrest_stk k hk_lt
            have hm3_out : ∀ a, a < mStkB ∨ mStkB + 2 * G.n ≤ a → m3 a = t.mem a := fun a ha => by
              dsimp only [m3, m2, m1, sp1]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            have hstk_next_bnd : ∀ p ∈ (r, dagOutMax G r) :: (l, newSeg) :: rest,
                p.1 < r + 1 ∧ p.2 ≤ G.n := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨Nat.lt_succ_self r, hom_le_n⟩
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · exact ⟨by omega, hnewSeg_le⟩
                · have := hstk1_bnd p (List.mem_cons_of_mem _ hp'')
                  exact ⟨by omega, this.2⟩
            have hpop_mc_le : memoryCost (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => 0 < p.2.2)
                dagPopStep (mStkB, dagInMin G r) (sp + 1) (sp, 0, 1)) t ≤ 2 * (sp - sp1) + 2 := by
              have hpm := hpop.2.2.1; dsimp only [sp, sp1] at *; exact hpm
            by_cases hemit : newSeg ≤ r
            · have hcond_spec : newSeg ≤ r ∧ l < (dagOrder G).length ∧ r < (dagOrder G).length :=
                ⟨hemit, by omega, by omega⟩
              have hnext_eq : st_next = ((r, dagOutMax G r) :: (l, newSeg) :: rest,
                  st_r.2 ++ [((dagOrder G)[l]'(by omega), (dagOrder G)[r]'(by omega))]) := by
                rw [hst_next, hst_pair, dagStackStep_of_pop_cons hpw, dite_eq_left hcond_spec]
              set m4 := Function.update m3 (outB + st_r.2.length + st_r.2.length)
                ((dagOrder G)[l]'(by omega)).val
              set m5 := Function.update m4 (outB + st_r.2.length + st_r.2.length + 1)
                ((dagOrder G)[r]'(by omega)).val
              set t₁ : Memory.State := ⟨m5, t.frontier⟩
              have hstep_res : (Memory.spec 0).clientResult t
                  (dagStackIterStep (env, (r, sp, st_r.2.length))) =
                  (r + 1, sp1 + 1, st_r.2.length + 1) := by
                unfold dagStackIterStep
                rw [clientResult_bind_read, him_r, clientResult_bind_read, hom_r,
                  clientResult_bind_read, hord_r, ite_eq_right hsp_ne, clientResult_bind,
                  hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, clientResult_bind_read, hl_mem, clientResult_bind_read,
                  hseg_mem, clientResult_bind_read, hord_l, hnewSeg_eq, clientResult_bind_write,
                  clientResult_bind_write, clientResult_bind_write, ite_eq_left hemit,
                  clientResult_bind_write, clientResult_bind_write, clientResult_pure]
              have hstep_st : (Memory.spec 0).clientState t
                  (dagStackIterStep (env, (r, sp, st_r.2.length))) = t₁ := by
                unfold dagStackIterStep
                rw [clientState_bind_read, him_r, clientState_bind_read, hom_r,
                  clientState_bind_read, hord_r, ite_eq_right hsp_ne, clientState_bind,
                  hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, clientState_bind_read, hl_mem, clientState_bind_read,
                  hseg_mem, clientState_bind_read, hord_l, hnewSeg_eq, clientState_bind_write,
                  clientState_bind_write, clientState_bind_write, ite_eq_left hemit,
                  clientState_bind_write, clientState_bind_write, clientState_pure]
              have hstep_vh : (Memory.spec w).ValidHistory t
                  ((Memory.spec w).clientHistory t
                    (dagStackIterStep (env, (r, sp, st_r.2.length)))) := by
                unfold dagStackIterStep
                refine validHistory_read_bind (by omega) ?_
                rw [him_r]
                refine validHistory_read_bind (by omega) ?_
                rw [hom_r]
                refine validHistory_read_bind (by omega) ?_
                rw [hord_r, ite_eq_right hsp_ne]
                refine validHistory_bind_step hpop.2.1 ?_
                rw [hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel]
                refine validHistory_read_bind (by omega) ?_
                rw [hl_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hseg_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hord_l, hnewSeg_eq]
                refine validHistory_write_bind (by omega) (hfit.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                    (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_))
                rw [ite_eq_left hemit]
                exact validHistory_write_bind (by dsimp only; omega)
                  (hfit.of_le (by have := ((dagOrder G)[l]'(by omega)).isLt; omega))
                  (validHistory_write_bind (by dsimp only; omega)
                    (hfit.of_le (by have := ((dagOrder G)[r]'(by omega)).isLt; omega))
                    (validHistory_pure _ _ _))
              have hstep_mc : memoryCost (dagStackIterStep (env, (r, sp, st_r.2.length))) t ≤
                  11 + (2 * (sp - sp1) + 2) := by
                unfold dagStackIterStep
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  him_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  hom_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  hord_r, ite_eq_right hsp_ne, memoryCost_bind', hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hl_mem, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hseg_mem, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hord_l, hnewSeg_eq, memoryCost_bind', memoryCost_write,
                  clientState_write, memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write, ite_eq_left hemit,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, memoryCost_pure]
                omega
              have hrec := ih (r + 1) t₁ (by omega) hfr
                (by
                  change st_next.1.length ≤ r + 1
                  rw [hnext_eq]; simp only [List.length_cons]; omega)
                (by
                  change ∀ p ∈ st_next.1, p.1 < r + 1 ∧ p.2 ≤ G.n
                  rw [hnext_eq]; exact hstk_next_bnd)
                (by
                  change st_next.2.length ≤ r + 1
                  rw [hnext_eq]; simp only [List.length_append, List.length_singleton]; omega)
                (by
                  change MStkAt st_next.1 mStkB t₁.mem
                  rw [hnext_eq]; intro k hk; dsimp only [t₁, m5, m4]
                  simp only [List.length_cons] at hk
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact hmstk_next k (by simp only [List.length_cons]; omega))
                (by
                  change PairsAt st_next.2 outB t₁.mem
                  rw [hnext_eq]; intro k hk; dsimp only [t₁, m5, m4]
                  simp only [List.length_append, List.length_singleton] at hk
                  by_cases hkeq : k = st_r.2.length
                  · subst hkeq
                    rw [List.getElem_append_right le_rfl]
                    simp only [Nat.sub_self, List.getElem_cons_zero]
                    exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                      by rw [Function.update_self]⟩
                  · have hklt : k < st_r.2.length := by omega
                    rw [List.getElem_append_left hklt, Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), hm3_out _ (Or.inl (by omega)),
                      hm3_out _ (Or.inl (by omega))]
                    exact hpairs k hklt)
                (fun a ha => by
                  dsimp only [t₁, m5, m4]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    hm3_out a (by omega)]
                  exact hout a ha)
              dsimp only [st_next] at hnext_eq
              simp only [hstk] at hstep_safe ⊢
              simp only [hnext_eq, List.length_cons, List.length_append, List.length_nil,
                Nat.zero_add] at hrec
              refine ⟨by unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩,
                by unfold iterate; exact validHistory_bind_step hstep_vh
                     (by rw [hstep_res, hstep_st]; exact hrec.2.1),
                by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
                   have := hrec.2.2.1
                   have hsp1_eq : ((l, seg) :: rest).length = rest.length + 1 := rfl
                   dsimp only [sp, sp1] at hstep_mc ⊢; rw [hsp1_eq] at hstk1_le; omega,
                by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                   exact hrec.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                   exact hrec.2.2.2.2.2.1,
                fun a ha => by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                               exact hrec.2.2.2.2.2.2 a ha⟩
            · have hnot_cond : ¬(newSeg ≤ r ∧ l < (dagOrder G).length ∧ r < (dagOrder G).length) :=
                fun h => hemit h.1
              have hnext_eq : st_next = ((r, dagOutMax G r) :: (l, newSeg) :: rest, st_r.2) := by
                rw [hst_next, hst_pair, dagStackStep_of_pop_cons hpw, dite_eq_right hnot_cond]
              set t₁ : Memory.State := ⟨m3, t.frontier⟩
              have hstep_res : (Memory.spec 0).clientResult t
                  (dagStackIterStep (env, (r, sp, st_r.2.length))) =
                  (r + 1, sp1 + 1, st_r.2.length) := by
                unfold dagStackIterStep
                rw [clientResult_bind_read, him_r, clientResult_bind_read, hom_r,
                  clientResult_bind_read, hord_r, ite_eq_right hsp_ne, clientResult_bind,
                  hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, clientResult_bind_read, hl_mem, clientResult_bind_read,
                  hseg_mem, clientResult_bind_read, hord_l, hnewSeg_eq, clientResult_bind_write,
                  clientResult_bind_write, clientResult_bind_write, ite_eq_right hemit,
                  clientResult_pure]
              have hstep_st : (Memory.spec 0).clientState t
                  (dagStackIterStep (env, (r, sp, st_r.2.length))) = t₁ := by
                unfold dagStackIterStep
                rw [clientState_bind_read, him_r, clientState_bind_read, hom_r,
                  clientState_bind_read, hord_r, ite_eq_right hsp_ne, clientState_bind,
                  hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, clientState_bind_read, hl_mem, clientState_bind_read,
                  hseg_mem, clientState_bind_read, hord_l, hnewSeg_eq, clientState_bind_write,
                  clientState_bind_write, clientState_bind_write, ite_eq_right hemit,
                  clientState_pure]
              have hstep_vh : (Memory.spec w).ValidHistory t
                  ((Memory.spec w).clientHistory t
                    (dagStackIterStep (env, (r, sp, st_r.2.length)))) := by
                unfold dagStackIterStep
                refine validHistory_read_bind (by omega) ?_
                rw [him_r]
                refine validHistory_read_bind (by omega) ?_
                rw [hom_r]
                refine validHistory_read_bind (by omega) ?_
                rw [hord_r, ite_eq_right hsp_ne]
                refine validHistory_bind_step hpop.2.1 ?_
                rw [hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel]
                refine validHistory_read_bind (by omega) ?_
                rw [hl_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hseg_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hord_l, hnewSeg_eq]
                refine validHistory_write_bind (by omega) (hfit.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                    (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_))
                rw [ite_eq_right hemit]; exact validHistory_pure _ _ _
              have hstep_mc : memoryCost (dagStackIterStep (env, (r, sp, st_r.2.length))) t ≤
                  9 + (2 * (sp - sp1) + 2) := by
                unfold dagStackIterStep
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  him_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  hom_r, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  hord_r, ite_eq_right hsp_ne, memoryCost_bind', hpop.2.2.2.1, hpop.2.2.2.2]
                dsimp only
                rw [show ((l, seg) :: rest).length = sp1 from rfl, ite_eq_right hsp1_ne]
                dsimp only [sp1]
                rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hl_mem, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hseg_mem, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hord_l, hnewSeg_eq, memoryCost_bind', memoryCost_write,
                  clientState_write, memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write, ite_eq_right hemit,
                  memoryCost_pure]
                omega
              have hrec := ih (r + 1) t₁ (by omega) hfr
                (by
                  change st_next.1.length ≤ r + 1
                  rw [hnext_eq]; simp only [List.length_cons]; omega)
                (by
                  change ∀ p ∈ st_next.1, p.1 < r + 1 ∧ p.2 ≤ G.n
                  rw [hnext_eq]; exact hstk_next_bnd)
                (by change st_next.2.length ≤ r + 1; rw [hnext_eq]; dsimp only; omega)
                (by change MStkAt st_next.1 mStkB t₁.mem; rw [hnext_eq]; exact hmstk_next)
                (by
                  change PairsAt st_next.2 outB t₁.mem
                  rw [hnext_eq]; intro k hk; dsimp only [t₁]
                  have hk_lt : k < r := lt_of_lt_of_le hk hout_le
                  rw [hm3_out _ (Or.inl (by omega)), hm3_out _ (Or.inl (by omega))]
                  exact hpairs k hk)
                (fun a ha => (hm3_out a (by omega)).trans (hout a ha))
              dsimp only [st_next] at hnext_eq
              simp only [hstk] at hstep_safe ⊢
              simp only [hnext_eq, List.length_cons] at hrec
              refine ⟨by unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩,
                by unfold iterate; exact validHistory_bind_step hstep_vh
                     (by rw [hstep_res, hstep_st]; exact hrec.2.1),
                by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
                   have := hrec.2.2.1
                   have hsp1_eq : ((l, seg) :: rest).length = rest.length + 1 := rfl
                   dsimp only [sp, sp1] at hstep_mc ⊢; rw [hsp1_eq] at hstk1_le; omega,
                by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                   exact hrec.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                   exact hrec.2.2.2.2.2.1,
                fun a ha => by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]
                               exact hrec.2.2.2.2.2.2 a ha⟩
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl (by simp) (by simp) (by simp)
    (fun _ hk => by simp at hk) (fun _ hk => by simp at hk) (fun _ _ => rfl)
  simp only [List.range_zero, List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero] at hres
  exact hres

/-! ### Top-level Engine 1: `dagSuperbubblesProg` -/

private def dagStackProg : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ × ℕ)
  | env => iterate dagStackIterStep env env.2 (0, 0, 0)

private theorem dagStackProg_realizes :
    Realizes .exact dagStackProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d s => iterationSafe dagStackIterStep dagStackIterSafe w d d.2 (0, 0, 0) s)
      (fun _ _ => 0) := by
  unfold dagStackProg
  have hq : ∀ x s, 1 ≤ memoryCost (dagStackIterStep x) s := memoryCost_dagStackIterStep_pos
  realize [dagStackIterStep_realizes, hq]
  exact h

/-- Engine 1 Word-RAM program: given CSR offsets/edges `(offB, edgeB)`, output buffer `outB`
(capacity `2 * n`), vertex count `n`, and arc count `m = csrOffset G.adj n`, enumerates all weak
superbubbles of an acyclic graph `G` into `outB` and returns their count in `O(n + m)` operations.
-/
def dagSuperbubblesProg : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) → Memory.Prog ℕ
  | ((offB, edgeB), (outB, n, m)) => do
    let n2 := n + n
    let n4 := n2 + n2
    let n12 := n4 + n4 + n4
    let base ← Memory.allocDirty n12
    let inDegB := base
    let visB := inDegB + n
    let finB := visB + n
    let stkB := finB + n
    let ordB := stkB + n + n + n
    let posB := ordB + n
    let outMaxB := posB + n
    let inMinB := outMaxB + n
    let mStkB := inMinB + n
    fillRange ((inDegB, 0), n)
    let _ ← incInDegProg ((edgeB, inDegB), m)
    fillRange ((visB, 0), n)
    let _ ← dagDfsProg (((offB, edgeB), (visB, finB, stkB)), (inDegB, n, m))
    let _ ← buildOrdPosProg (((finB, ordB), posB), n)
    fillRange ((outMaxB, 0), n)
    fillRange ((inMinB, n + 1), n)
    let _ ← scanOutProg ((((offB, edgeB), posB), (outMaxB, inMinB)), n)
    let _ ← fixInMinProg (inMinB, n)
    let res ← dagStackProg ((((inMinB, outMaxB), ordB), (mStkB, outB)), n)
    pure res.2.2

/-- Full specification of Engine 1 (`dagSuperbubblesProg`): exactness
(`PairsAt (dagSuperbubbles G)`), `ValidHistory`, framing, and `O(n + m)` memory cost. -/
theorem dagSuperbubblesProg_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {offB edgeB outB : ℕ} {s : Memory.State}
    (hfro : offB + G.n + 1 ≤ s.frontier) (hfre : edgeB + csrOffset G.adj G.n ≤ s.frontier)
    (hfrout : outB + 2 * G.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + 12 * G.n + csrOffset G.adj G.n + 4))
    (hcsr : CSRAt G.adj offB edgeB s.mem) :
    let m := csrOffset G.adj G.n
    let prog := dagSuperbubblesProg ((offB, edgeB), (outB, G.n, m))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 59 * G.n + 21 * m + 1 ∧
    res = (dagSuperbubbles G).length ∧
    t.frontier = s.frontier + 12 * G.n ∧
    PairsAt (dagSuperbubbles G) outB t.mem ∧
    (∀ a, a < s.frontier → (a < outB ∨ outB + 2 * G.n ≤ a) → t.mem a = s.mem a) := by
  set m := csrOffset G.adj G.n
  set base := s.frontier
  set inDegB := base
  set visB := inDegB + G.n
  set finB := visB + G.n
  set stkB := finB + G.n
  set ordB := stkB + G.n + G.n + G.n
  set posB := ordB + G.n
  set outMaxB := posB + G.n
  set inMinB := outMaxB + G.n
  set mStkB := inMinB + G.n
  have hn12 : G.n + G.n + (G.n + G.n) + (G.n + G.n + (G.n + G.n)) +
      (G.n + G.n + (G.n + G.n)) = 12 * G.n := by omega
  set s0 : Memory.State := ⟨s.mem, s.frontier + 12 * G.n⟩
  have hv_alloc : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty (12 * G.n))) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  -- Step 1: fill inDegB with 0
  have hv1 := validHistory_fillRange (w := w) (base := inDegB) (val := 0) (len := G.n) (s := s0)
    (by dsimp only [s0]; omega) (hfit.of_le (Nat.zero_le _))
  set s1 := (Memory.spec 0).clientState s0 (fillRange ((inDegB, 0), G.n))
  have hs1 := fillRange_mem (base := inDegB) (val := 0) (len := G.n) s0
  have hmc1 := memoryCost_fillRange inDegB 0 G.n s0
  have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr le_rfl
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
  -- Step 2: incInDeg
  have h2 := incInDeg_spec (w := w) (adj := G.adj) (offB := offB) (edgeB := edgeB)
    (inDegB := inDegB) (by omega) (hfit.of_le (by omega)) (by rw [hs1.1]; dsimp only [s0]; omega)
    (by rw [hs1.1]; dsimp only [s0]; omega) hcsr1 (fun v => hs1.2.1 v.val v.isLt)
  set s2 := (Memory.spec 0).clientState s1 (iterate incInDegStep (edgeB, inDegB) m 0)
  have hcsr2 : CSRAt G.adj offB edgeB s2.mem := csrAt_of_eqOn hcsr1 le_rfl
    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
  -- Step 3: fill visB with 0
  have hv3 := validHistory_fillRange (w := w) (base := visB) (val := 0) (len := G.n) (s := s2)
    (by rw [h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega) (hfit.of_le (Nat.zero_le _))
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((visB, 0), G.n))
  have hs3 := fillRange_mem (base := visB) (val := 0) (len := G.n) s2
  have hmc3 := memoryCost_fillRange visB 0 G.n s2
  have hcsr3 : CSRAt G.adj offB edgeB s3.mem := csrAt_of_eqOn hcsr2 le_rfl
    (fun a _ ha2 => hs3.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => hs3.2.2 a (Or.inl (by omega)))
  have hind3 : ∀ v : Fin G.n,
      s3.mem (inDegB + v.val) = 0 ↔ ∀ u : Fin G.n, v ∉ G.adj u := fun v => by
    rw [hs3.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact h2.2.2.2.2.1 v
  -- Step 4: dagDfs
  have h4 := dagDfs_spec G hacyc (w := w) (offB := offB) (edgeB := edgeB) (inDegB := inDegB)
    (visB := visB) (finB := finB) (stkB := stkB) (by omega) (by omega) (by omega) (by omega)
    (by omega) (hfit.of_le (by omega)) (by rw [hs3.1, h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega)
    hcsr3 hind3 (fun v => hs3.2.1 v.val v.isLt)
  set s4 := (Memory.spec 0).clientState s3
    (iterate dagDfsStep (((offB, edgeB), (visB, finB, stkB)), (inDegB, G.n, m)) G.n (0, 0))
  -- Step 5: buildOrdPos
  have h5 := buildOrdPos_spec G hacyc (w := w) (finB := finB) (ordB := ordB) (posB := posB)
    (by omega) (by omega) (hfit.of_le (by omega))
    (by rw [h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega) h4.2.2.2.2.2.1
  set s5 := (Memory.spec 0).clientState s4
    (iterate buildOrdPosStep (((finB, ordB), posB), G.n) G.n 0)
  -- Step 6: fill outMaxB with 0 and inMinB with n + 1
  have hv6 := validHistory_fillRange (w := w) (base := outMaxB) (val := 0) (len := G.n) (s := s5)
    (by rw [h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega)
    (hfit.of_le (Nat.zero_le _))
  set s6 := (Memory.spec 0).clientState s5 (fillRange ((outMaxB, 0), G.n))
  have hs6 := fillRange_mem (base := outMaxB) (val := 0) (len := G.n) s5
  have hmc6 := memoryCost_fillRange outMaxB 0 G.n s5
  have hv7 := validHistory_fillRange (w := w) (base := inMinB) (val := G.n + 1) (len := G.n)
    (s := s6) (by
      rw [hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega)
    (hfit.of_le (by omega))
  set s7 := (Memory.spec 0).clientState s6 (fillRange ((inMinB, G.n + 1), G.n))
  have hs7 := fillRange_mem (base := inMinB) (val := G.n + 1) (len := G.n) s6
  have hmc7 := memoryCost_fillRange inMinB (G.n + 1) G.n s6
  have hcsr7 : CSRAt G.adj offB edgeB s7.mem := csrAt_of_eqOn h4.2.2.2.2.1 le_rfl
    (fun a _ ha2 => (hs7.2.2 a (Or.inl (by omega))).trans
      ((hs6.2.2 a (Or.inl (by omega))).trans (h5.2.2.2.2.2.2 a (Or.inl (by omega)))))
    (fun a _ ha2 => (hs7.2.2 a (Or.inl (by omega))).trans
      ((hs6.2.2 a (Or.inl (by omega))).trans (h5.2.2.2.2.2.2 a (Or.inl (by omega)))))
  have hpos7 : ∀ x : Fin G.n, s7.mem (posB + x.val) = dagPos G x := fun x =>
    (hs7.2.2 _ (Or.inl (by have := x.isLt; omega))).trans
      ((hs6.2.2 _ (Or.inl (by have := x.isLt; omega))).trans (h5.2.2.2.2.2.1 x))
  have hom7 : ∀ i < G.n, s7.mem (outMaxB + i) = 0 := fun i hi =>
    (hs7.2.2 _ (Or.inl (by omega))).trans (hs6.2.1 i hi)
  -- Step 7: scanOut
  have h8 := scanOut_spec G hacyc (w := w) (offB := offB) (edgeB := edgeB) (posB := posB)
    (outMaxB := outMaxB) (inMinB := inMinB) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega))
    (by rw [hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1]; dsimp only [s0]; omega)
    hcsr7 hpos7 hom7 (fun i hi => hs7.2.1 i hi)
  set s8 := (Memory.spec 0).clientState s7
    (iterate scanOutStep ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n) G.n 0)
  -- Step 8: fixInMin
  have h9 := fixInMin_spec G hacyc (w := w) (inMinB := inMinB) (hfit.of_le (by omega))
    (by rw [h8.2.2.2.1, hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1];
        dsimp only [s0]; omega)
    h8.2.2.2.2.2.1
  set s9 := (Memory.spec 0).clientState s8 (iterate fixInMinStep (inMinB, G.n) G.n 0)
  have hord9 : ∀ i (hi : i < G.n),
      s9.mem (ordB + i) = ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)).val :=
    fun i hi =>
      (h9.2.2.2.2.2 _ (Or.inl (by omega))).trans
        ((h8.2.2.2.2.2.2 _ (Or.inl (by omega))).trans
          ((hs7.2.2 _ (Or.inl (by omega))).trans
            ((hs6.2.2 _ (Or.inl (by omega))).trans (h5.2.2.2.2.1 i hi))))
  have hom9 : ∀ i < G.n, s9.mem (outMaxB + i) = dagOutMax G i := fun i hi =>
    (h9.2.2.2.2.2 _ (Or.inl (by omega))).trans (h8.2.2.2.2.1 i hi)
  -- Step 9: dagStack
  have h10 := dagStack_spec G hacyc (w := w) (ordB := ordB) (outMaxB := outMaxB)
    (inMinB := inMinB) (mStkB := mStkB) (outB := outB) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega))
    (by rw [h9.2.2.2.1, h8.2.2.2.1, hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1];
        dsimp only [s0]; omega)
    hord9 hom9 h9.2.2.2.2.1
  set s10 := (Memory.spec 0).clientState s9
    (iterate dagStackIterStep ((((inMinB, outMaxB), ordB), (mStkB, outB)), G.n) G.n (0, 0, 0))
  have hlow9 : ∀ a < base, s9.mem a = s.mem a := fun a ha =>
    (h9.2.2.2.2.2 a (Or.inl (by omega))).trans
      ((h8.2.2.2.2.2.2 a (Or.inl (by omega))).trans
        ((hs7.2.2 a (Or.inl (by omega))).trans
          ((hs6.2.2 a (Or.inl (by omega))).trans
            ((h5.2.2.2.2.2.2 a (Or.inl (by omega))).trans
              ((h4.2.2.2.2.2.2 a (Or.inl (by omega))).trans
                ((hs3.2.2 a (Or.inl (by omega))).trans
                  ((h2.2.2.2.2.2 a (Or.inl (by omega))).trans
                    (hs1.2.2 a (Or.inl (by omega))))))))))
  -- Assemble all 6 conjuncts cleanly by unfolding `dagSuperbubblesProg`
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dagSuperbubblesProg; dsimp only; rw [hn12]
    refine validHistory_bind_step hv_alloc ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    refine validHistory_bind_step hv1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step hv3 (validHistory_bind_step h4.2.1
        (validHistory_bind_step h5.2.1 (validHistory_bind_step hv6
          (validHistory_bind_step hv7 (validHistory_bind_step h8.2.1
            (validHistory_bind_step h9.2.1 (validHistory_bind_step h10.2.1
              (validHistory_pure _ _ _))))))))))
  · unfold dagSuperbubblesProg; dsimp only; rw [hn12]
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure]
    change 1 + (memoryCost (fillRange ((inDegB, 0), G.n)) s0 +
      (memoryCost (iterate incInDegStep (edgeB, inDegB) m 0) s1 +
        (memoryCost (fillRange ((visB, 0), G.n)) s2 +
          (memoryCost (iterate dagDfsStep
              (((offB, edgeB), (visB, finB, stkB)), (inDegB, G.n, m)) G.n (0, 0)) s3 +
            (memoryCost (iterate buildOrdPosStep (((finB, ordB), posB), G.n) G.n 0) s4 +
              (memoryCost (fillRange ((outMaxB, 0), G.n)) s5 +
                (memoryCost (fillRange ((inMinB, G.n + 1), G.n)) s6 +
                  (memoryCost (iterate scanOutStep
                      ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n) G.n 0) s7 +
                    (memoryCost (iterate fixInMinStep (inMinB, G.n) G.n 0) s8 +
                      (memoryCost (iterate dagStackIterStep
                          ((((inMinB, outMaxB), ordB), (mStkB, outB)), G.n) G.n (0, 0, 0)) s9 +
                        0)))))))))) ≤ 59 * G.n + 21 * m + 1
    have hmc2 : memoryCost (iterate incInDegStep (edgeB, inDegB) m 0) s1 ≤ 3 * m := h2.2.2.1
    have hmc4 : memoryCost (iterate dagDfsStep
        (((offB, edgeB), (visB, finB, stkB)), (inDegB, G.n, m)) G.n (0, 0)) s3 ≤
        29 * G.n + 12 * m := h4.2.2.1
    have hmc5 : memoryCost (iterate buildOrdPosStep (((finB, ordB), posB), G.n) G.n 0) s4 ≤
        3 * G.n := h5.2.2.1
    have hmc8 : memoryCost (iterate scanOutStep
        ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n) G.n 0) s7 ≤
        4 * G.n + 6 * m := h8.2.2.1
    have hmc9 : memoryCost (iterate fixInMinStep (inMinB, G.n) G.n 0) s8 ≤ 2 * G.n := h9.2.2.1
    have hmc10 : memoryCost (iterate dagStackIterStep
        ((((inMinB, outMaxB), ordB), (mStkB, outB)), G.n) G.n (0, 0, 0)) s9 ≤ 17 * G.n :=
      h10.2.2.1
    omega
  · unfold dagSuperbubblesProg; dsimp only; rw [hn12]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_bind, clientResult_pure]
    exact h10.2.2.2.1
  · unfold dagSuperbubblesProg dagStackProg
    simp only [incInDegProg_eq_iterate, dagDfsProg_eq_iterate, buildOrdPosProg_eq_iterate,
      scanOutProg_eq_iterate, fixInMinProg_eq_iterate]
    rw [hn12]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]
    rw [h10.2.2.2.2.1, h9.2.2.2.1, h8.2.2.2.1, hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1,
      h2.2.2.2.1, hs1.1]
  · unfold dagSuperbubblesProg; dsimp only; rw [hn12]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]
    exact h10.2.2.2.2.2.1
  · intro a ha hout_a
    unfold dagSuperbubblesProg; dsimp only; rw [hn12]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]
    exact (h10.2.2.2.2.2.2 a (by omega)).trans (hlow9 a ha)

/-- Exact-basis realization certificate for Engine 1 (`dagSuperbubblesProg`) with zero work. -/
theorem dagSuperbubblesProg_realizes :
    Realizes .exact dagSuperbubblesProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let ((offB, edgeB), (outB, n, m)) := d
        offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧ outB + 2 * n ≤ s.frontier ∧
        Fits w (s.frontier + 12 * n + m + 4) ∧
        ∃ G : Graph, G.n = n ∧ csrOffset G.adj G.n = m ∧
          IsDigraphAcyclic (toDigraph G) ∧ CSRAt G.adj offB edgeB s.mem)
      (fun _ _ => 0) := by
  unfold dagSuperbubblesProg
  realize [fillRange_realizes, incInDegProg_realizes, dagDfsProg_realizes,
    buildOrdPosProg_realizes, scanOutProg_realizes, fixInMinProg_realizes, dagStackProg_realizes]
  all_goals (
    rcases d with ⟨⟨offB, edgeB⟩, ⟨outB, n, m⟩⟩
    obtain ⟨hfro, hfre, hfrout, hfit, G, rfl, rfl, hacyc, hcsr⟩ := h
    dsimp only
    first
    | exact hfit.of_le (by omega)
    | ( set base := s.frontier
        set visB := base + G.n; set finB := visB + G.n; set stkB := finB + G.n
        set ordB := stkB + G.n + G.n + G.n; set posB := ordB + G.n
        set outMaxB := posB + G.n; set inMinB := outMaxB + G.n; set mStkB := inMinB + G.n
        set s0 : Memory.State := ⟨s.mem, s.frontier + (G.n + G.n + (G.n + G.n) +
          (G.n + G.n + (G.n + G.n)) + (G.n + G.n + (G.n + G.n)))⟩
        have hfr0 : s0.frontier = base + 12 * G.n := by dsimp only [s0, base]; omega
        set s1 := (Memory.spec 0).clientState s0 (fillRange ((base, 0), G.n))
        have hs1 := fillRange_mem (base := base) (val := 0) (len := G.n) s0
        have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr le_rfl
          (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
          (fun a _ ha2 => hs1.2.2 a (Or.inl (by omega)))
        have h2 := incInDeg_spec (w := w) (adj := G.adj) (offB := offB) (edgeB := edgeB)
          (inDegB := base) (by omega) (hfit.of_le (by omega)) (by rw [hs1.1, hfr0]; omega)
          (by rw [hs1.1, hfr0]; omega) hcsr1 (fun v => hs1.2.1 v.val v.isLt)
        first
        | exact h2.1
        | ( set s2 := (Memory.spec 0).clientState s1
              (iterate incInDegStep (edgeB, base) (csrOffset G.adj G.n) 0)
            have hcsr2 : CSRAt G.adj offB edgeB s2.mem := csrAt_of_eqOn hcsr1 le_rfl
              (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
              (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
            set s3 := (Memory.spec 0).clientState s2 (fillRange ((visB, 0), G.n))
            have hs3 := fillRange_mem (base := visB) (val := 0) (len := G.n) s2
            have hcsr3 : CSRAt G.adj offB edgeB s3.mem := csrAt_of_eqOn hcsr2 le_rfl
              (fun a _ ha2 => hs3.2.2 a (Or.inl (by omega)))
              (fun a _ ha2 => hs3.2.2 a (Or.inl (by omega)))
            have hind3 : ∀ v : Fin G.n,
                s3.mem (base + v.val) = 0 ↔ ∀ u : Fin G.n, v ∉ G.adj u :=
              fun v => by
                rw [hs3.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact h2.2.2.2.2.1 v
            have h4 := dagDfs_spec G hacyc (w := w) (offB := offB) (edgeB := edgeB) (inDegB := base)
              (visB := visB) (finB := finB) (stkB := stkB) (by omega) (by omega) (by omega)
              (by omega) (by omega) (hfit.of_le (by omega))
              (by rw [hs3.1, h2.2.2.2.1, hs1.1, hfr0]; omega) hcsr3 hind3
              (fun v => hs3.2.1 v.val v.isLt)
            first
            | exact h4.1
            | ( set s4 := (Memory.spec 0).clientState s3
                  (iterate dagDfsStep (((offB, edgeB), (visB, finB, stkB)),
                    (base, G.n, csrOffset G.adj G.n)) G.n (0, 0))
                have h5 := buildOrdPos_spec G hacyc (w := w) (finB := finB) (ordB := ordB)
                  (posB := posB) (by omega) (by omega) (hfit.of_le (by omega))
                  (by rw [h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1, hfr0]; omega) h4.2.2.2.2.2.1
                first
                | exact h5.1
                | ( set s5 := (Memory.spec 0).clientState s4
                      (iterate buildOrdPosStep (((finB, ordB), posB), G.n) G.n 0)
                    set s6 := (Memory.spec 0).clientState s5 (fillRange ((outMaxB, 0), G.n))
                    have hs6 := fillRange_mem (base := outMaxB) (val := 0) (len := G.n) s5
                    set s7 := (Memory.spec 0).clientState s6 (fillRange ((inMinB, G.n + 1), G.n))
                    have hs7 := fillRange_mem (base := inMinB) (val := G.n + 1) (len := G.n) s6
                    have hcsr7 : CSRAt G.adj offB edgeB s7.mem := csrAt_of_eqOn h4.2.2.2.2.1 le_rfl
                      (fun a _ ha2 => (hs7.2.2 a (Or.inl (by omega))).trans
                        ((hs6.2.2 a (Or.inl (by omega))).trans
                          (h5.2.2.2.2.2.2 a (Or.inl (by omega)))))
                      (fun a _ ha2 => (hs7.2.2 a (Or.inl (by omega))).trans
                        ((hs6.2.2 a (Or.inl (by omega))).trans
                          (h5.2.2.2.2.2.2 a (Or.inl (by omega)))))
                    have hpos7 : ∀ x : Fin G.n, s7.mem (posB + x.val) = dagPos G x := fun x =>
                      (hs7.2.2 _ (Or.inl (by have := x.isLt; omega))).trans
                        ((hs6.2.2 _ (Or.inl (by have := x.isLt; omega))).trans (h5.2.2.2.2.2.1 x))
                    have hom7 : ∀ i < G.n, s7.mem (outMaxB + i) = 0 := fun i hi =>
                      (hs7.2.2 _ (Or.inl (by omega))).trans (hs6.2.1 i hi)
                    have h8 := scanOut_spec G hacyc (w := w) (offB := offB) (edgeB := edgeB)
                      (posB := posB) (outMaxB := outMaxB) (inMinB := inMinB) (by omega) (by omega)
                      (by omega) (by omega) (hfit.of_le (by omega))
                      (by rw [hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1, h2.2.2.2.1, hs1.1, hfr0];
                          omega)
                      hcsr7 hpos7 hom7 (fun i hi => hs7.2.1 i hi)
                    first
                    | exact h8.1
                    | ( set s8 := (Memory.spec 0).clientState s7
                          (iterate scanOutStep ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n)
                            G.n 0)
                        have h9 := fixInMin_spec G hacyc (w := w) (inMinB := inMinB)
                          (hfit.of_le (by omega))
                          (by rw [h8.2.2.2.1, hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1, hs3.1,
                              h2.2.2.2.1, hs1.1, hfr0]; omega)
                          h8.2.2.2.2.2.1
                        first
                        | exact h9.1
                        | ( set s9 := (Memory.spec 0).clientState s8
                              (iterate fixInMinStep (inMinB, G.n) G.n 0)
                            have hord9 : ∀ i (hi : i < G.n),
                                s9.mem (ordB + i) =
                                  ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)).val :=
                              fun i hi =>
                                (h9.2.2.2.2.2 _ (Or.inl (by omega))).trans
                                  ((h8.2.2.2.2.2.2 _ (Or.inl (by omega))).trans
                                    ((hs7.2.2 _ (Or.inl (by omega))).trans
                                      ((hs6.2.2 _ (Or.inl (by omega))).trans
                                        (h5.2.2.2.2.1 i hi))))
                            have hom9 : ∀ i < G.n, s9.mem (outMaxB + i) = dagOutMax G i :=
                              fun i hi =>
                                (h9.2.2.2.2.2 _ (Or.inl (by omega))).trans (h8.2.2.2.2.1 i hi)
                            have h10 := dagStack_spec G hacyc (w := w) (ordB := ordB)
                              (outMaxB := outMaxB) (inMinB := inMinB) (mStkB := mStkB)
                              (outB := outB) (by omega) (by omega) (by omega) (by omega)
                              (hfit.of_le (by omega))
                              (by rw [h9.2.2.2.1, h8.2.2.2.1, hs7.1, hs6.1, h5.2.2.2.1, h4.2.2.2.1,
                                  hs3.1, h2.2.2.2.1, hs1.1, hfr0]; omega)
                              hord9 hom9 h9.2.2.2.2.1
                            exact h10.1)))))))

end Papers.arxiv_2605_13074
