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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcPure
import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3b Word-RAM Steps (Passes 9–10): Feedback-Arc Prefix Sweeps

Implements and certifies the final two `O(L)` Word-RAM sweeps of Engine 3b after topological DP
tables (`dpMaxI1Prog`, `dpMaxMinJProg`) are computed:

9. `findLastBadJProg`: `O(L)` sweep computing `lastBadJ1`.
10. `sweepMarkFbProg`: `O(L)` prefix sweep marking `isFbB[e] = 1 ↔ IsFeedbackArc M e` via
    `isFeedbackArc_iff_dp_sweep` and `isFeedbackArc_mem_cycle`.

## Main definitions

* `Papers.«arxiv-2605.13074».findLastBadJProg`, `Papers.«arxiv-2605.13074».sweepMarkFbProg`.

## Main results

* `Papers.«arxiv-2605.13074».findLastBadJ_spec`, `Papers.«arxiv-2605.13074».sweepMarkFb_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 9: `findLastBadJProg` (`O(L)` sweep for Condition 3) -/

/-- Single cycle-index step updating the rightmost cycle position with `j + 1 < maxI1`. -/
def findLastBadJStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((orbVertB, maxI1B), cycStart), (j, lastBad)) => do
    let v ← Memory.read (orbVertB + cycStart + j)
    let mi ← Memory.read (maxI1B + v)
    if j + 1 < mi then pure (j + 1, j + 1) else pure (j + 1, lastBad)

/-- Realization precondition for `findLastBadJStep`. -/
@[expose] def findLastBadJSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((orbVertB, maxI1B), cycStart), (j, _lastBad)) := d
  Fits w (orbVertB + cycStart + j) ∧ Fits w (maxI1B + s.mem (orbVertB + cycStart + j)) ∧
  Fits w (j + 1)

theorem findLastBadJStep_realizes :
    Realizes .exact findLastBadJStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) findLastBadJSafe (fun _ _ => 0) := by
  unfold findLastBadJStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨ovB, miB⟩, cs⟩, ⟨j, lb⟩⟩
    dsimp only [findLastBadJSafe] at h ⊢
    first | exact h.1.of_le (by omega) | exact h.2.1 | exact h.2.2)

/-- Linear-time cycle sweep computing `lastBadJ1` for Condition 3 of the DP sweep. -/
@[expose] def findLastBadJProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, len) => iterate findLastBadJStep env len (0, 0)

theorem findLastBadJProg_realizes :
    Realizes .exact findLastBadJProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe findLastBadJStep findLastBadJSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold findLastBadJProg
  realize [findLastBadJStep_realizes]
  rcases d with ⟨env, len⟩
  refine iterationSafe_map (step := findLastBadJStep) (safe := findLastBadJSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem findLastBadJ_spec (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w orbVertB maxI1B cycStart : ℕ}
    (hcs : cycStart + γ.len ≤ M.n)
    (hfit : Fits w (maxI1B + M.n + 1)) (hfitO : Fits w (orbVertB + M.n + 1))
    {s : Memory.State} (hfrO : orbVertB + M.n ≤ s.frontier) (hfrM : maxI1B + M.n ≤ s.frontier)
    (hov : ∀ i : Fin γ.len, s.mem (orbVertB + cycStart + i.val) = (γ.verts i).val) :
    let env := ((orbVertB, maxI1B), cycStart)
    let prog := findLastBadJProg (env, γ.len)
    let lb := ((Memory.spec 0).clientResult s prog).2
    iterationSafe findLastBadJStep findLastBadJSafe w env γ.len (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * γ.len ∧
    (Memory.spec 0).clientState s prog = s ∧
    lb ≤ γ.len ∧
    (∀ j : Fin γ.len, j.val + 1 < s.mem (maxI1B + (γ.verts j).val) → j.val + 1 ≤ lb) ∧
    (0 < lb → ∃ j : Fin γ.len, lb = j.val + 1 ∧ j.val + 1 < s.mem (maxI1B + (γ.verts j).val)) := by
  let env := ((orbVertB, maxI1B), cycStart)
  have hgo : ∀ (rem j lb : ℕ), j + rem = γ.len → lb ≤ j →
      (∀ i : Fin γ.len, i.val < j → i.val + 1 < s.mem (maxI1B + (γ.verts i).val) →
        i.val + 1 ≤ lb) →
      (0 < lb → ∃ i : Fin γ.len, i.val < j ∧ lb = i.val + 1 ∧
        i.val + 1 < s.mem (maxI1B + (γ.verts i).val)) →
      let prog := iterate findLastBadJStep env rem (j, lb)
      let lbEnd := ((Memory.spec 0).clientResult s prog).2
      iterationSafe findLastBadJStep findLastBadJSafe w env rem (j, lb) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 * rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      lbEnd ≤ γ.len ∧
      (∀ i : Fin γ.len, i.val + 1 < s.mem (maxI1B + (γ.verts i).val) → i.val + 1 ≤ lbEnd) ∧
      (0 < lbEnd → ∃ i : Fin γ.len, lbEnd = i.val + 1 ∧
        i.val + 1 < s.mem (maxI1B + (γ.verts i).val)) := by
    intro rem
    induction rem with
    | zero =>
      intro j lb hsum hlb h1 h2
      have hj : j = γ.len := by omega
      subst hj
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; exact clientState_pure _ _,
        by unfold iterate; rw [clientResult_pure]; exact hlb,
        fun i hi => by unfold iterate; rw [clientResult_pure]; exact h1 i i.isLt hi,
        fun hpos => by unfold iterate at hpos ⊢; rw [clientResult_pure] at hpos ⊢
                       let ⟨i, _, hi1, hi2⟩ := h2 hpos; exact ⟨i, hi1, hi2⟩⟩
    | succ rem ih =>
      intro j lb hsum hlb h1 h2
      have hj_lt : j < γ.len := by omega
      let jF : Fin γ.len := ⟨j, hj_lt⟩
      have hv_mem : s.mem (orbVertB + cycStart + j) = (γ.verts jF).val := hov jF
      let lb' := if j + 1 < s.mem (maxI1B + (γ.verts jF).val) then j + 1 else lb
      have hres1 : (Memory.spec 0).clientResult s (findLastBadJStep (env, (j, lb))) =
          (j + 1, lb') := by
        unfold findLastBadJStep
        rw [clientResult_bind_read, hv_mem, clientResult_bind_read]
        dsimp only [lb']; split_ifs <;> rw [clientResult_pure]
      have hst1 : (Memory.spec 0).clientState s (findLastBadJStep (env, (j, lb))) = s := by
        unfold findLastBadJStep
        rw [clientState_bind_read, hv_mem, clientState_bind_read]
        split_ifs <;> rw [clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (findLastBadJStep (env, (j, lb)))) := by
        unfold findLastBadJStep
        refine validHistory_read_bind (by omega) ?_
        rw [hv_mem]
        refine validHistory_read_bind (by have := (γ.verts jF).isLt; omega) ?_
        split_ifs <;> exact validHistory_pure _ _ _
      have hmc1 : memoryCost (findLastBadJStep (env, (j, lb))) s ≤ 2 := by
        unfold findLastBadJStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_pure]
      have hsafe1 : findLastBadJSafe w (env, (j, lb)) s := by
        dsimp only [findLastBadJSafe, env]; rw [hv_mem]
        exact ⟨hfitO.of_le (by omega), hfit.of_le (by have := (γ.verts jF).isLt; omega),
          hfitO.of_le (by omega)⟩
      have h1' : ∀ i : Fin γ.len, i.val < j + 1 →
          i.val + 1 < s.mem (maxI1B + (γ.verts i).val) → i.val + 1 ≤ lb' := by
        intro i hi hlt; dsimp only [lb']
        by_cases hij : i.val = j
        · have heq : i = jF := Fin.ext hij; subst heq; rw [ite_eq_left hlt]
        · have := h1 i (by omega) hlt; split_ifs <;> omega
      have h2' : 0 < lb' → ∃ i : Fin γ.len, i.val < j + 1 ∧ lb' = i.val + 1 ∧
          i.val + 1 < s.mem (maxI1B + (γ.verts i).val) := by
        intro hpos; dsimp only [lb'] at hpos ⊢
        split_ifs at hpos ⊢ with hbad
        · exact ⟨jF, Nat.lt_succ_self _, rfl, hbad⟩
        · obtain ⟨i, hi1, hi2, hi3⟩ := h2 hpos; exact ⟨i, by omega, hi2, hi3⟩
      have hih := ih (j + 1) lb' (by omega) (by dsimp only [lb']; split_ifs <;> omega) h1' h2'
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  exact hgo γ.len 0 0 (Nat.zero_add _) le_rfl (fun _ h => by omega) (fun h => by omega)

/-! ### Pass 10: `sweepMarkFbProg` (`O(L)` sweep writing `isFbB`) -/

/-- Single prefix-sweep step marking feedback arcs along the cycle. -/
def sweepMarkFbStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, cycStart), lastBad)),
      ((k, prefMax), prefBad)) => do
    let v ← Memory.read (orbVertB + cycStart + k)
    let mj ← Memory.read (maxJ1B + v)
    let nj ← Memory.read (minJB + v)
    let e ← Memory.read (orbArcB + cycStart + k)
    let pm' := if prefMax < mj then mj else prefMax
    let pb' := if nj < k then 1 else prefBad
    if pm' ≤ k + 1 then
      if pb' = 0 then
        if lastBad ≤ k + 1 then
          Memory.write (isFbB + e) 1
          pure ((k + 1, pm'), pb')
        else pure ((k + 1, pm'), pb')
      else pure ((k + 1, pm'), pb')
    else pure ((k + 1, pm'), pb')

/-- Realization precondition for `sweepMarkFbStep`. -/
@[expose] def sweepMarkFbSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  let ((((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, cycStart), _lastBad)), ((k, _), _)) := d
  let v := s.mem (orbVertB + cycStart + k)
  let e := s.mem (orbArcB + cycStart + k)
  Fits w (orbVertB + cycStart + k) ∧ Fits w (maxJ1B + v) ∧ Fits w (minJB + v) ∧
  Fits w (orbArcB + cycStart + k) ∧ Fits w (isFbB + e) ∧ Fits w (k + 1) ∧ Fits w 1

theorem sweepMarkFbStep_realizes :
    Realizes .exact sweepMarkFbStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) sweepMarkFbSafe (fun _ _ => 0) := by
  unfold sweepMarkFbStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨ovB, oaB⟩, ⟨mjB, njB⟩⟩, ⟨⟨fbB, cs⟩, lb⟩⟩, ⟨⟨k, pm⟩, pb⟩⟩
    dsimp only [sweepMarkFbSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3
    | exact h4.of_le (by omega) | exact h5 | exact h6 | exact h7)

/-- Linear-time prefix sweep marking all feedback arcs in `isFbB`. -/
@[expose] def sweepMarkFbProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (env, len) => iterate sweepMarkFbStep env len ((0, 0), 0)

theorem sweepMarkFbProg_realizes :
    Realizes .exact sweepMarkFbProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d s => iterationSafe sweepMarkFbStep sweepMarkFbSafe w d.1 d.2 ((0, 0), 0) s)
      (fun _ _ => 0) := by
  unfold sweepMarkFbProg
  realize [sweepMarkFbStep_realizes]
  rcases d with ⟨env, len⟩
  refine iterationSafe_map (step := sweepMarkFbStep) (safe := sweepMarkFbSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem sweepMarkFb_spec (M : MultiDigraph) (γ : SimpleArcCycle M)
    (hoff : Relation.Acyclic (M.EdgeOff γ.arcSet))
    {w orbVertB orbArcB maxI1B maxJ1B minJB isFbB cycStart lastBad : ℕ}
    (hcs : cycStart + γ.len ≤ M.n)
    (hdo : isFbB + M.m ≤ orbVertB) (hdv : orbVertB + M.n ≤ orbArcB)
    (hda : orbArcB + M.n ≤ maxJ1B) (hdm : maxJ1B + M.n ≤ minJB)
    (hfit : Fits w (minJB + M.n + 1))
    {s : Memory.State} (hfr : minJB + M.n ≤ s.frontier)
    (hov : ∀ i : Fin γ.len, s.mem (orbVertB + cycStart + i.val) = (γ.verts i).val)
    (hoa : ∀ i : Fin γ.len, s.mem (orbArcB + cycStart + i.val) = (γ.arcs i).val)
    (hI : IsMaxI1Table M γ (fun v => s.mem (maxI1B + v.val)))
    (hJmax : IsMaxJ1Table M γ (fun v => s.mem (maxJ1B + v.val)))
    (hJmin : IsMinJTable M γ (fun v => s.mem (minJB + v.val)))
    (hlast : (∀ j : Fin γ.len, j.val + 1 < s.mem (maxI1B + (γ.verts j).val) → j.val + 1 ≤ lastBad) ∧
      (0 < lastBad → ∃ j : Fin γ.len, lastBad = j.val + 1 ∧
        j.val + 1 < s.mem (maxI1B + (γ.verts j).val)))
    (hfb0 : ∀ e : Fin M.m, s.mem (isFbB + e.val) = 0) :
    let env := (((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, cycStart), lastBad))
    let prog := sweepMarkFbProg (env, γ.len)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe sweepMarkFbStep sweepMarkFbSafe w env γ.len ((0, 0), 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * γ.len ∧
    t.frontier = s.frontier ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
    (∀ e : Fin M.m, t.mem (isFbB + e.val) ≤ 1) ∧
    (∀ a, a < isFbB ∨ isFbB + M.m ≤ a → t.mem a = s.mem a) := by
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  let env := (((orbVertB, orbArcB), (maxJ1B, minJB)), ((isFbB, cycStart), lastBad))
  have hgo : ∀ (rem k pm pb : ℕ) (st : Memory.State),
      k + rem = γ.len → st.frontier = s.frontier →
      (∀ i : Fin γ.len, i.val < k → s.mem (maxJ1B + (γ.verts i).val) ≤ pm) ∧
      (0 < pm → ∃ i : Fin γ.len, i.val < k ∧ pm ≤ s.mem (maxJ1B + (γ.verts i).val)) →
      (pb = 0 ↔ ∀ i : Fin γ.len, i.val < k → i.val ≤ s.mem (minJB + (γ.verts i).val)) →
      (∀ e : Fin M.m, st.mem (isFbB + e.val) = 1 ↔
        ∃ j : Fin γ.len, j.val < k ∧ γ.arcs j = e ∧ IsFeedbackArc M e) →
      (∀ e : Fin M.m, st.mem (isFbB + e.val) ≤ 1) →
      (∀ a, a < isFbB ∨ isFbB + M.m ≤ a → st.mem a = s.mem a) →
      let prog := iterate sweepMarkFbStep env rem ((k, pm), pb)
      let tEnd := (Memory.spec 0).clientState st prog
      iterationSafe sweepMarkFbStep sweepMarkFbSafe w env rem ((k, pm), pb) st ∧
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
      memoryCost prog st ≤ 5 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ e : Fin M.m, tEnd.mem (isFbB + e.val) = 1 ↔ IsFeedbackArc M e) ∧
      (∀ e : Fin M.m, tEnd.mem (isFbB + e.val) ≤ 1) ∧
      (∀ a, a < isFbB ∨ isFbB + M.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro k pm pb st hsum hfr_st _ _ hfb hle1 hout
      have hk : k = γ.len := by omega
      subst hk
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr_st, fun e => ?_,
        fun e => by unfold iterate; rw [clientState_pure]; exact hle1 e,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
      unfold iterate; rw [clientState_pure, hfb e]
      constructor
      · rintro ⟨_, _, _, h⟩; exact h
      · intro h
        obtain ⟨j, hj⟩ := (SimpleArcCycle.mem_arcSet_iff γ e).mp (isFeedbackArc_mem_cycle γ h)
        exact ⟨j, j.isLt, hj, h⟩
    | succ rem ih =>
      intro k pm pb st hsum hfr_st hpm hpb hfb hle1 hout
      have hk_lt : k < γ.len := by omega
      let kF : Fin γ.len := ⟨k, hk_lt⟩
      let vF := γ.verts kF; let eF := γ.arcs kF
      have hv_mem : st.mem (orbVertB + cycStart + k) = vF.val :=
        (hout _ (Or.inr (by omega))).trans (hov kF)
      have he_mem : st.mem (orbArcB + cycStart + k) = eF.val :=
        (hout _ (Or.inr (by omega))).trans (hoa kF)
      have hmj_mem : st.mem (maxJ1B + vF.val) = s.mem (maxJ1B + vF.val) :=
        hout _ (Or.inr (by have := vF.isLt; omega))
      have hnj_mem : st.mem (minJB + vF.val) = s.mem (minJB + vF.val) :=
        hout _ (Or.inr (by have := vF.isLt; omega))
      set pm' := if pm < s.mem (maxJ1B + vF.val) then s.mem (maxJ1B + vF.val) else pm
      set pb' := if s.mem (minJB + vF.val) < k then 1 else pb
      have hpm' : (∀ i : Fin γ.len, i.val < k + 1 → s.mem (maxJ1B + (γ.verts i).val) ≤ pm') ∧
          (0 < pm' → ∃ i : Fin γ.len, i.val < k + 1 ∧ pm' ≤ s.mem (maxJ1B + (γ.verts i).val)) := by
        refine ⟨fun i hi => ?_, fun hpos => ?_⟩
        · dsimp only [pm']
          by_cases hik : i.val = k
          · have : i = kF := Fin.ext hik; subst this; dsimp only [vF]; split_ifs <;> omega
          · have := hpm.1 i (by omega); split_ifs <;> omega
        · dsimp only [pm'] at hpos ⊢
          split_ifs at hpos ⊢ with hlt
          · exact ⟨kF, Nat.lt_succ_self _, le_rfl⟩
          · obtain ⟨i, hi1, hi2⟩ := hpm.2 hpos; exact ⟨i, by omega, hi2⟩
      have hpb' : pb' = 0 ↔ ∀ i : Fin γ.len, i.val < k + 1 →
          i.val ≤ s.mem (minJB + (γ.verts i).val) := by
        dsimp only [pb']; split_ifs with hlt
        · refine ⟨fun h => absurd h (by decide), fun h => absurd (h kF (Nat.lt_succ_self _))
            (by dsimp only [kF, vF] at hlt ⊢; omega)⟩
        · rw [hpb]
          refine ⟨fun h i hi => ?_, fun h i hi => h i (by omega)⟩
          by_cases hik : i.val = k
          · have : i = kF := Fin.ext hik; subst this; dsimp only [kF, vF] at hlt ⊢; omega
          · exact h i (by omega)
      have hcond_iff : (pm' ≤ k + 1 ∧ pb' = 0 ∧ lastBad ≤ k + 1) ↔ IsFeedbackArc M eF := by
        rw [isFeedbackArc_iff_dp_sweep hoff hI hJmax hJmin lastBad hlast kF]
        have hc1 : pm' ≤ k + 1 ↔ ∀ i : Fin γ.len, i.val ≤ k →
            s.mem (maxJ1B + (γ.verts i).val) ≤ k + 1 := by
          constructor
          · intro hle i hi; exact le_trans (hpm'.1 i (by omega)) hle
          · intro hall
            by_cases h0 : pm' = 0
            · omega
            · obtain ⟨i, hi1, hi2⟩ := hpm'.2 (by omega)
              exact le_trans hi2 (hall i (by omega))
        have hc2 : pb' = 0 ↔ ∀ i : Fin γ.len, i.val ≤ k →
            i.val ≤ s.mem (minJB + (γ.verts i).val) :=
          hpb'.trans ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩
        rw [hc1, hc2]
      have hpm_fold : (if pm < s.mem (maxJ1B + vF.val) then s.mem (maxJ1B + vF.val) else pm) =
          pm' := rfl
      have hpb_fold : (if s.mem (minJB + vF.val) < k then 1 else pb) = pb' := rfl
      have hres1 : (Memory.spec 0).clientResult st (sweepMarkFbStep (env, ((k, pm), pb))) =
          ((k + 1, pm'), pb') := by
        unfold sweepMarkFbStep
        rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hmj_mem,
          clientResult_bind_read, hnj_mem, clientResult_bind_read, he_mem]
        dsimp only; rw [hpm_fold, hpb_fold]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]
        all_goals rw [clientResult_pure]
      set t1 := (Memory.spec 0).clientState st (sweepMarkFbStep (env, ((k, pm), pb)))
      have hvh1 : (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st (sweepMarkFbStep (env, ((k, pm), pb)))) := by
        unfold sweepMarkFbStep
        refine validHistory_read_bind (by omega) ?_
        rw [hv_mem]
        refine validHistory_read_bind (by have := vF.isLt; omega) ?_
        rw [hmj_mem]
        refine validHistory_read_bind (by have := vF.isLt; omega) ?_
        rw [hnj_mem]
        refine validHistory_read_bind (by omega) ?_
        rw [he_mem]; dsimp only; rw [hpm_fold, hpb_fold]
        split_ifs
        · exact validHistory_write_bind (by rw [hfr_st]; have := eF.isLt; omega) hf1
            (validHistory_pure _ _ _)
        all_goals exact validHistory_pure _ _ _
      have hmc1 : memoryCost (sweepMarkFbStep (env, ((k, pm), pb))) st ≤ 5 := by
        unfold sweepMarkFbStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmj_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hnj_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, he_mem]
        dsimp only; rw [hpm_fold, hpb_fold]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        all_goals (rw [memoryCost_pure]; omega)
      have hsafe1 : sweepMarkFbSafe w (env, ((k, pm), pb)) st := by
        dsimp only [sweepMarkFbSafe, env]; rw [hv_mem, he_mem]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by have := vF.isLt; omega), hfit.of_le (by omega),
          hfit.of_le (by have := eF.isLt; omega), hfit.of_le (by omega), hf1⟩
      have ht1_fr : t1.frontier = s.frontier := by
        dsimp only [t1]; unfold sweepMarkFbStep
        rw [clientState_bind_read, hv_mem, clientState_bind_read, hmj_mem,
          clientState_bind_read, hnj_mem, clientState_bind_read, he_mem]
        dsimp only; rw [hpm_fold, hpb_fold]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]; exact hfr_st
        all_goals (rw [clientState_pure]; exact hfr_st)
      have ht1_mem : ∀ a, t1.mem a =
          if a = isFbB + eF.val ∧ pm' ≤ k + 1 ∧ pb' = 0 ∧ lastBad ≤ k + 1 then 1 else st.mem a := by
        intro a; dsimp only [t1]; unfold sweepMarkFbStep
        rw [clientState_bind_read, hv_mem, clientState_bind_read, hmj_mem,
          clientState_bind_read, hnj_mem, clientState_bind_read, he_mem]
        dsimp only; rw [hpm_fold, hpb_fold]
        by_cases c1 : pm' ≤ k + 1
        · rw [ite_eq_left c1]
          by_cases c2 : pb' = 0
          · rw [ite_eq_left c2]
            by_cases c3 : lastBad ≤ k + 1
            · rw [ite_eq_left c3, clientState_bind_write, clientState_pure]; dsimp only
              by_cases ha : a = isFbB + eF.val
              · subst ha; rw [Function.update_self, ite_eq_left ⟨rfl, c1, c2, c3⟩]
              · rw [Function.update_of_ne ha, ite_eq_right (fun h => ha h.1)]
            · rw [ite_eq_right c3, clientState_pure, ite_eq_right (fun h => c3 h.2.2.2)]
          · rw [ite_eq_right c2, clientState_pure, ite_eq_right (fun h => c2 h.2.2.1)]
        · rw [ite_eq_right c1, clientState_pure, ite_eq_right (fun h => c1 h.2.1)]
      have hfb1 : ∀ e : Fin M.m, t1.mem (isFbB + e.val) = 1 ↔
          ∃ j : Fin γ.len, j.val < k + 1 ∧ γ.arcs j = e ∧ IsFeedbackArc M e := by
        intro e; rw [ht1_mem]
        by_cases he : e = eF
        · subst he
          have hnot_old : st.mem (isFbB + eF.val) ≠ 1 := fun h1 => by
            obtain ⟨j, hj1, hj2, _⟩ := (hfb eF).mp h1
            have := congrArg Fin.val (γ.arcs_inj hj2); dsimp only [kF] at this; omega
          by_cases hcond : pm' ≤ k + 1 ∧ pb' = 0 ∧ lastBad ≤ k + 1
          · rw [ite_eq_left ⟨rfl, hcond⟩]
            exact ⟨fun _ => ⟨kF, Nat.lt_succ_self _, rfl, hcond_iff.mp hcond⟩, fun _ => rfl⟩
          · rw [ite_eq_right (fun h => hcond h.2)]
            exact ⟨fun h => absurd h hnot_old, fun ⟨_, _, _, hj3⟩ =>
              absurd (hcond_iff.mpr hj3) hcond⟩
        · have hne : isFbB + e.val ≠ isFbB + eF.val := fun h => he (Fin.ext (by omega))
          rw [ite_eq_right (fun h => hne h.1), hfb e]
          exact ⟨fun ⟨j, hj1, hj2, hj3⟩ => ⟨j, by omega, hj2, hj3⟩,
            fun ⟨j, hj1, hj2, hj3⟩ => ⟨j, by
              have : j.val ≠ k := fun h => he ((Fin.ext h : j = kF) ▸ hj2).symm; omega, hj2, hj3⟩⟩
      have hle1' : ∀ e : Fin M.m, t1.mem (isFbB + e.val) ≤ 1 := fun e => by
        rw [ht1_mem]; have := hle1 e; split_ifs <;> omega
      have hout1 : ∀ a, a < isFbB ∨ isFbB + M.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        rw [ht1_mem, ite_eq_right (fun h => by have := eF.isLt; rcases ha with h1 | h1 <;> omega)]
        exact hout a ha
      have hih := ih (k + 1) pm' pb' t1 (by omega) ht1_fr hpm' hpb' hfb1 hle1' hout1
      refine ⟨⟨hsafe1, by rw [hres1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1]
           have hmc_ih := hih.2.2.1; dsimp only [t1] at hmc_ih; omega,
        by unfold iterate; rw [clientState_bind, hres1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1]; exact hih.2.2.2.2.2.2⟩
  exact hgo γ.len 0 0 0 s (Nat.zero_add _) rfl
    ⟨fun _ h => by omega, fun h => by omega⟩ (by simp)
    (fun e => by rw [hfb0 e]; simp) (fun e => by rw [hfb0 e]; omega) (fun _ _ => rfl)

end Papers.arxiv_2605_13074
