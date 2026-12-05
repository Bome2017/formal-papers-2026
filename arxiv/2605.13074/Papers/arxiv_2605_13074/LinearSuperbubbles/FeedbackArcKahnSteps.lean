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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcCycleSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3b Word-RAM Steps (Passes 5–6): Kahn Topological Sort on Off-Cycle Graph

Implements and certifies Kahn's algorithm (`kahnInitProg`, `kahnProg`) over the off-cycle CSR
`(offOffB, offEdgeB)` of `offGraph M γ`, yielding either a full topological ordering
`IsTopoOrderOff M γ topo` (`qTail = M.n`) or a nonempty closed positive-in-degree witness proving
`¬Relation.Acyclic (M.EdgeOff γ.arcSet)` (`qTail < M.n`).

## Main definitions

* `Papers.«arxiv-2605.13074».kahnInitProg`, `Papers.«arxiv-2605.13074».kahnProg`.

## Main results

* `Papers.«arxiv-2605.13074».kahnInit_spec`, `Papers.«arxiv-2605.13074».kahn_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 5: Kahn queue initialization `kahnInitProg` -/

/-- Single vertex step enqueuing zero-in-degree vertices for Kahn's topological sort. -/
def kahnInitStep : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((inDegB, topoB), (v, qTail)) => do
    let d ← Memory.read (inDegB + v)
    if d = 0 then
      Memory.write (topoB + qTail) v
      pure (v + 1, qTail + 1)
    else
      pure (v + 1, qTail)

/-- Realization precondition for `kahnInitStep`. -/
@[expose] def kahnInitSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let ((inDegB, topoB), (v, qTail)) := d
  Fits w (inDegB + v) ∧ Fits w (topoB + qTail) ∧ Fits w (v + 1) ∧ Fits w (qTail + 1)

theorem kahnInitStep_realizes :
    Realizes .exact kahnInitStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) kahnInitSafe (fun _ _ => 0) := by
  unfold kahnInitStep
  realize
  all_goals (
    rcases d with ⟨⟨idB, tB⟩, ⟨v, qt⟩⟩
    dsimp only [kahnInitSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)

/-- Iterated Word-RAM pass initializing Kahn's queue with zero-in-degree vertices. -/
@[expose] def kahnInitProg : (ℕ × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | (env, n) => iterate kahnInitStep env n (0, 0)

theorem kahnInitProg_realizes :
    Realizes .exact kahnInitProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe kahnInitStep kahnInitSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold kahnInitProg
  realize [kahnInitStep_realizes]
  rcases d with ⟨env, n⟩
  refine iterationSafe_map (step := kahnInitStep) (safe := kahnInitSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem kahnInit_spec {n w inDegB topoB : ℕ}
    (hdi : inDegB + n ≤ topoB) (hfit : Fits w (topoB + n + 1))
    {s : Memory.State} (hfr : topoB + n ≤ s.frontier) :
    let env := (inDegB, topoB)
    let prog := kahnInitProg (env, n)
    let t := (Memory.spec 0).clientState s prog
    let Q := (List.finRange n).filter (fun v => decide (s.mem (inDegB + v.val) = 0))
    iterationSafe kahnInitStep kahnInitSafe w env n (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * n ∧
    (Memory.spec 0).clientResult s prog = (n, Q.length) ∧
    t.frontier = s.frontier ∧
    Q.Nodup ∧ Q.length ≤ n ∧ FinAt Q topoB t.mem ∧
    (∀ v : Fin n, v ∈ Q ↔ s.mem (inDegB + v.val) = 0) ∧
    (∀ a, a < topoB ∨ topoB + n ≤ a → t.mem a = s.mem a) := by
  let p0 : Fin n → Bool := fun v => decide (s.mem (inDegB + v.val) = 0)
  have hgo : ∀ (rem v : ℕ) (t : Memory.State),
      v + rem = n → t.frontier = s.frontier →
      let pref := ((List.finRange n).take v).filter p0
      FinAt pref topoB t.mem →
      (∀ a, a < topoB ∨ topoB + n ≤ a → t.mem a = s.mem a) →
      let prog := iterate kahnInitStep (inDegB, topoB) rem (v, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe kahnInitStep kahnInitSafe w (inDegB, topoB) rem (v, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      (Memory.spec 0).clientResult t prog = (n, ((List.finRange n).filter p0).length) ∧
      tEnd.frontier = s.frontier ∧
      FinAt ((List.finRange n).filter p0) topoB tEnd.mem ∧
      (∀ a, a < topoB ∨ topoB + n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro v t hsum hfr_t pref hfin hout
      have hv : v = n := by omega
      subst hv
      have hpeq : pref = (List.finRange v).filter p0 := by
        dsimp only [pref]; rw [List.take_of_length_le (by simp)]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, hpeq],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure, ← hpeq]; exact hfin,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro v t hsum hfr_t pref hfin hout
      have hv_lt : v < n := by omega
      let vF : Fin n := ⟨v, hv_lt⟩
      have hlen_le : pref.length ≤ v :=
        le_trans (List.length_filter_le _ _) (by simp)
      have hd_mem : t.mem (inDegB + v) = s.mem (inDegB + v) := hout _ (Or.inl (by omega))
      have hlt_fr : v < (List.finRange n).length := by simp [hv_lt]
      set pref' := ((List.finRange n).take (v + 1)).filter p0
      by_cases hz : s.mem (inDegB + v) = 0
      · have hpref' : pref' = pref ++ [vF] := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filter_append, List.getElem_finRange]
          simp [p0, vF, hz]
        set t1 : Memory.State := ⟨Function.update t.mem (topoB + pref.length) v, t.frontier⟩
        have hres1 : (Memory.spec 0).clientResult t
            (kahnInitStep ((inDegB, topoB), (v, pref.length))) = (v + 1, pref'.length) := by
          unfold kahnInitStep
          rw [clientResult_bind_read, hd_mem, ite_eq_left hz, clientResult_bind_write,
            clientResult_pure, hpref', List.length_append, List.length_singleton]
        have hst1 : (Memory.spec 0).clientState t
            (kahnInitStep ((inDegB, topoB), (v, pref.length))) = t1 := by
          unfold kahnInitStep
          rw [clientState_bind_read, hd_mem, ite_eq_left hz, clientState_bind_write,
            clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (kahnInitStep ((inDegB, topoB), (v, pref.length)))) := by
          unfold kahnInitStep
          refine validHistory_read_bind (by omega) ?_
          rw [hd_mem, ite_eq_left hz]
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega)) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (kahnInitStep ((inDegB, topoB), (v, pref.length))) t ≤ 2 := by
          unfold kahnInitStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hd_mem, ite_eq_left hz, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hsafe1 : kahnInitSafe w ((inDegB, topoB), (v, pref.length)) t := by
          dsimp only [kahnInitSafe]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega)⟩
        have hfin1 : FinAt pref' topoB t1.mem := by
          intro q hq
          have hq' : q < (pref ++ [vF]).length := by rwa [← hpref']
          have hget : pref'[q]'hq = (pref ++ [vF])[q]'hq' := by simp [hpref']
          rw [hget]
          by_cases hql : q < pref.length
          · rw [List.getElem_append_left hql]; dsimp only [t1]
            rw [Function.update_of_ne (by omega)]; exact hfin q hql
          · have hqe : q = pref.length := by
              rw [List.length_append, List.length_singleton] at hq'; omega
            have hget' : (pref ++ [vF])[q]'hq' = vF := by subst hqe; simp
            rw [hget']; subst hqe; dsimp only [t1, vF]; exact Function.update_self _ _ _
        have hout1 : ∀ a, a < topoB ∨ topoB + n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]; exact hout a ha
        have hih := ih (v + 1) t1 (by omega) hfr_t hfin1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
      · have hpref' : pref' = pref := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filter_append, List.getElem_finRange]
          simp [p0, hz]
        have hres1 : (Memory.spec 0).clientResult t
            (kahnInitStep ((inDegB, topoB), (v, pref.length))) = (v + 1, pref'.length) := by
          unfold kahnInitStep
          rw [clientResult_bind_read, hd_mem, ite_eq_right hz, clientResult_pure, hpref']
        have hst1 : (Memory.spec 0).clientState t
            (kahnInitStep ((inDegB, topoB), (v, pref.length))) = t := by
          unfold kahnInitStep
          rw [clientState_bind_read, hd_mem, ite_eq_right hz, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (kahnInitStep ((inDegB, topoB), (v, pref.length)))) := by
          unfold kahnInitStep
          refine validHistory_read_bind (by omega) ?_
          rw [hd_mem, ite_eq_right hz]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (kahnInitStep ((inDegB, topoB), (v, pref.length))) t ≤ 2 := by
          unfold kahnInitStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hd_mem, ite_eq_right hz, memoryCost_pure]; omega
        have hsafe1 : kahnInitSafe w ((inDegB, topoB), (v, pref.length)) t := by
          dsimp only [kahnInitSafe]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega)⟩
        have hfin1' : FinAt (((List.finRange n).take (v + 1)).filter p0) topoB t.mem := by
          change FinAt pref' topoB t.mem; rw [hpref']; exact hfin
        have hih := ih (v + 1) t (by omega) hfr_t hfin1' hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  have hres := hgo n 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
    (List.nodup_finRange n).filter _, le_trans (List.length_filter_le _ _) (by simp),
    hres.2.2.2.2.2.1, fun v => by simp, hres.2.2.2.2.2.2⟩

/-! ### Pass 6: Kahn queue relaxation `kahnProg` -/

/-- Single outgoing-arc step decrementing target in-degrees and enqueuing zeros. -/
def kahnRelaxArcStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | (((offEdgeB, inDegB), topoB), (j, jEnd, qTail)) => do
    let v ← Memory.read (offEdgeB + j)
    let d ← Memory.read (inDegB + v)
    let d' := d - 1
    Memory.write (inDegB + v) d'
    if d' = 0 then
      Memory.write (topoB + qTail) v
      pure (j + 1, jEnd, qTail + 1)
    else
      pure (j + 1, jEnd, qTail)

/-- Realization precondition for `kahnRelaxArcStep`. -/
@[expose] def kahnRelaxArcSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((offEdgeB, inDegB), topoB), (j, _jEnd, qTail)) := d
  let v := s.mem (offEdgeB + j)
  1 ≤ s.mem (inDegB + v) ∧ Fits w (offEdgeB + j) ∧ Fits w (inDegB + v) ∧ Fits w (j + 1) ∧
  Fits w (topoB + qTail) ∧ Fits w (qTail + 1)

theorem kahnRelaxArcStep_realizes :
    Realizes .exact kahnRelaxArcStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) kahnRelaxArcSafe (fun _ _ => 0) := by
  unfold kahnRelaxArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨oeB, idB⟩, tB⟩, ⟨j, jEnd, qt⟩⟩
    dsimp only [kahnRelaxArcSafe] at h ⊢
    obtain ⟨hge1, hoe, hid, hj1, htq, hq1⟩ := h
    first | exact hge1 | exact hoe | exact hid | exact hj1 | exact htq | exact hq1)

theorem memoryCost_kahnRelaxArcStep_le (x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (kahnRelaxArcStep x) s ∧ memoryCost (kahnRelaxArcStep x) s ≤ 4 := by
  rcases x with ⟨⟨⟨oeB, idB⟩, tB⟩, ⟨j, jEnd, qt⟩⟩
  unfold kahnRelaxArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Single queue-pop step advancing Kahn's topological sort of `M_off`. -/
def kahnStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((offOffB, offEdgeB), (inDegB, topoB)), (qHead, qTail)) => do
    let u ← Memory.read (topoB + qHead)
    let j0 ← Memory.read (offOffB + u)
    let j1 ← Memory.read (offOffB + u + 1)
    let (_, _, qTail') ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
      kahnRelaxArcStep ((offEdgeB, inDegB), topoB) (j1 - j0) (j0, j1, qTail)
    pure (qHead + 1, qTail')

/-- Realization precondition for `kahnStep`. -/
@[expose] def kahnSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((offOffB, offEdgeB), (inDegB, topoB)), (qHead, qTail)) := d
  let u := s.mem (topoB + qHead)
  let j0 := s.mem (offOffB + u)
  let j1 := s.mem (offOffB + u + 1)
  ∃ n : ℕ, j0 ≤ j1 ∧ Fits w (topoB + qHead) ∧ Fits w (qHead + 1) ∧ Fits w (offOffB + u + 1) ∧
    Fits w (offEdgeB + j1) ∧ Fits w (inDegB + n) ∧ Fits w (topoB + n) ∧
    offEdgeB + j1 ≤ inDegB ∧ inDegB + n ≤ topoB ∧
    (∀ j, j0 ≤ j → j < j1 → s.mem (offEdgeB + j) < n) ∧
    whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep kahnRelaxArcSafe w
      ((offEdgeB, inDegB), topoB) (j1 - j0) (j0, j1, qTail) s

theorem kahnStep_realizes :
    Realizes .exact kahnStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) kahnSafe (fun _ _ => 0) := by
  unfold kahnStep
  have hpos : ∀ x s, 1 ≤ memoryCost (kahnRelaxArcStep x) s := fun x s =>
    (memoryCost_kahnRelaxArcStep_le x s).1
  realize [kahnRelaxArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨ooB, oeB⟩, ⟨idB, tB⟩⟩, ⟨qh, qt⟩⟩
    dsimp only [kahnSafe] at h ⊢
    obtain ⟨n, hj01, hft, hqh1, hfo, hfe, hfid, hftn, hd1, hd2, hedge, hws⟩ := h
    first
    | exact hft | exact hqh1 | exact hfo.of_le (by omega)
    | ( intro _
        exact whileSafe_mono (s₁ := kahnRelaxArcSafe)
          (s₂ := fun w x s => kahnRelaxArcSafe w (((oeB, idB), tB), x.2.1, x.2.2) s)
          (fun _ _ hs => hs) hws))

theorem memoryCost_kahnStep_pos (x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (kahnStep x) s := by
  rcases x with ⟨⟨⟨ooB, oeB⟩, ⟨idB, tB⟩⟩, ⟨qh, qt⟩⟩
  unfold kahnStep; rw [memoryCost_bind', memoryCost_read]; omega

/-- Iterated Word-RAM Kahn topological sort computing `topo` for `M_off`. -/
@[expose] def kahnProg : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (env, (n, qTail0)) =>
    boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep env n (0, qTail0)

theorem kahnProg_realizes :
    Realizes .exact kahnProg (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep kahnSafe w
          d.1 d.2.1 (0, d.2.2) s)
      (fun _ _ => 0) := by
  unfold kahnProg
  have hpos : ∀ x s, 1 ≤ memoryCost (kahnStep x) s := memoryCost_kahnStep_pos
  realize [kahnStep_realizes, hpos]
  intro _
  rcases d with ⟨⟨⟨ooB, oeB⟩, ⟨idB, tB⟩⟩, ⟨n, qt0⟩⟩
  exact whileSafe_mono (s₁ := kahnSafe)
    (s₂ := fun w x s => kahnSafe w (((ooB, oeB), (idB, tB)), x.2.1, x.2.2) s)
    (fun _ _ hs => hs) h

/-- Remaining incoming `offGraph` arc multiplicity to `v` from vertices not in `processed`. -/
@[expose] noncomputable def remInDeg {M : MultiDigraph} (γ : SimpleArcCycle M)
    (processed : List (Fin M.n)) (v : Fin M.n) : ℕ :=
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  (((List.finRange M.n).filter (fun u => decide (u ∉ processed))).map
    fun u => ((adjOff u).filter (· == v)).length).sum

theorem remInDeg_nil {M : MultiDigraph} (γ : SimpleArcCycle M) (v : Fin M.n) :
    let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
    remInDeg γ [] v =
      ((List.finRange M.n).map fun u => ((adjOff u).filter (· == v)).length).sum := by
  simp [remInDeg]

private theorem remInDeg_append_singleton {M : MultiDigraph} (γ : SimpleArcCycle M)
    {processed : List (Fin M.n)} {u : Fin M.n} (hu : u ∉ processed) (v : Fin M.n) :
    let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
    remInDeg γ processed v =
      remInDeg γ (processed ++ [u]) v + ((adjOff u).filter (· == v)).length := by
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  have hgo : ∀ l : List (Fin M.n), l.Nodup → u ∈ l →
      ((l.filter (fun x => decide (x ∉ processed))).map
        fun x => ((adjOff x).filter (· == v)).length).sum =
      ((l.filter (fun x => decide (x ∉ processed ++ [u]))).map
        fun x => ((adjOff x).filter (· == v)).length).sum +
      ((adjOff u).filter (· == v)).length := by
    intro l hnd hmem
    induction l with
    | nil => simp at hmem
    | cons a l ihl =>
      rw [List.nodup_cons] at hnd
      by_cases hau : a = u
      · subst hau
        have h1 : decide (a ∉ processed) = true := by simp [hu]
        have h2 : decide (a ∉ processed ++ [a]) = false := by simp
        have hflt : l.filter (fun x => decide (x ∉ processed)) =
            l.filter (fun x => decide (x ∉ processed ++ [a])) := by
          refine List.filter_congr fun x hx => ?_
          have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
          simp [hxa]
        simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, hflt]
        omega
      · have hmem' : u ∈ l := by simpa [Ne.symm hau] using hmem
        have ih' := ihl hnd.2 hmem'
        have hsame : decide (a ∉ processed ++ [u]) = decide (a ∉ processed) := by simp [hau]
        simp only [List.filter_cons, hsame]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · exact ih'
  exact hgo _ (List.nodup_finRange M.n) (List.mem_finRange u)

private theorem remInDeg_pos_iff {M : MultiDigraph} (γ : SimpleArcCycle M)
    (processed : List (Fin M.n)) (v : Fin M.n) :
    0 < remInDeg γ processed v ↔ ∃ u : Fin M.n, u ∉ processed ∧ M.EdgeOff γ.arcSet u v := by
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  change 0 < (((List.finRange M.n).filter (fun u => decide (u ∉ processed))).map
    fun u => ((adjOff u).filter (· == v)).length).sum ↔ _
  rw [Nat.pos_iff_ne_zero, ne_eq, List.sum_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨c, hc, hne⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_filter] at hu
    have hup : u ∉ processed := by simpa using hu.2
    have hpos : 0 < ((adjOff u).filter (· == v)).length := Nat.pos_of_ne_zero hne
    have hne_l : (adjOff u).filter (· == v) ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne_l
    rw [List.mem_filter] at hw
    have hwv : w = v := by simpa using hw.2
    exact ⟨u, hup, (edge_offGraph_iff M γ u v).mp (hwv ▸ hw.1)⟩
  · rintro ⟨u, hup, huv⟩
    have hv_mem : v ∈ (adjOff u).filter (· == v) :=
      List.mem_filter.mpr ⟨(edge_offGraph_iff M γ u v).mpr huv, by simp⟩
    have hpos : 0 < ((adjOff u).filter (· == v)).length := List.length_pos_of_mem hv_mem
    refine ⟨((adjOff u).filter (· == v)).length, List.mem_map.mpr ⟨u, ?_, rfl⟩, by omega⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hup]⟩

/-- Certifies Kahn's algorithm on `offGraph M γ`: returns `(qHead, qTail)` with `qHead = qTail ≤ n`;
if `qTail = n` then `topoB[0..n-1]` stores an `IsTopoOrderOff M γ topo`, and if `qTail < n` then
`¬Relation.Acyclic (M.EdgeOff γ.arcSet)`. -/
theorem kahn_spec (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w offOffB offEdgeB inDegB topoB : ℕ}
    (hdo : offOffB + M.n + 1 ≤ offEdgeB) (hde : offEdgeB + (offPairs M γ).length ≤ inDegB)
    (hdi : inDegB + M.n ≤ topoB)
    (hfit : Fits w (topoB + M.n + 1))
    {s : Memory.State} (hfr : topoB + M.n ≤ s.frontier)
    (hcsr : CSRAt (offGraph M γ).adj offOffB offEdgeB s.mem)
    (hid0 : ∀ v : Fin M.n, s.mem (inDegB + v.val) = remInDeg γ [] v)
    (Q0 : List (Fin M.n)) (hnd0 : Q0.Nodup) (hfin0 : FinAt Q0 topoB s.mem)
    (hq0_iff : ∀ v : Fin M.n, v ∈ Q0 ↔ s.mem (inDegB + v.val) = 0) :
    let env := ((offOffB, offEdgeB), (inDegB, topoB))
    let prog := kahnProg (env, (M.n, Q0.length))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep kahnSafe w env M.n (0, Q0.length) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * M.n + 4 * M.m ∧
    t.frontier = s.frontier ∧
    res.2 ≤ M.n ∧
    ((res.2 = M.n ∧ ∃ topo : List (Fin M.n),
        IsTopoOrderOff M γ topo ∧ FinAt topo topoB t.mem) ∨
     (res.2 < M.n ∧ ¬Relation.Acyclic (M.EdgeOff γ.arcSet))) ∧
    (∀ a, a < inDegB ∨ topoB + M.n ≤ a → t.mem a = s.mem a) := by
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  have hm_eq : csrOffset adjOff M.n = (offPairs M γ).length :=
    csrOffset_adjFromPairs_full (offPairs M γ)
  have hm_le : (offPairs M γ).length ≤ M.m := length_offPairs_le M γ
  let env := ((offOffB, offEdgeB), (inDegB, topoB))
  have hrow : ∀ (u : Fin M.n) (Q : List (Fin M.n)) (qHead : ℕ) (t : Memory.State)
      (hqh_lt : qHead < Q.length), Q.Nodup → Q[qHead]'hqh_lt = u → t.frontier = s.frontier →
      CSRAt adjOff offOffB offEdgeB t.mem →
      FinAt Q topoB t.mem →
      (∀ v : Fin M.n, t.mem (inDegB + v.val) = remInDeg γ (Q.take qHead) v) →
      (∀ v : Fin M.n, v ∈ Q ↔ t.mem (inDegB + v.val) = 0) →
      (∀ a b : Fin M.n, a ∈ Q.take qHead → M.EdgeOff γ.arcSet a b →
        b ∈ Q → Q.idxOf a < Q.idxOf b) →
      let j0 := csrOffset adjOff u.val
      let j1 := csrOffset adjOff (u.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep
        ((offEdgeB, inDegB), topoB) (j1 - j0) (j0, j1, Q.length)
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep kahnRelaxArcSafe w
        ((offEdgeB, inDegB), topoB) (j1 - j0) (j0, j1, Q.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * (adjOff u).length ∧
      tEnd.frontier = s.frontier ∧
      (∃ Q' : List (Fin M.n),
        Q.length ≤ Q'.length ∧ Q'.length ≤ M.n ∧ Q'.Nodup ∧
        Q'.take Q.length = Q ∧
        (Memory.spec 0).clientResult t prog = (j1, j1, Q'.length) ∧
        FinAt Q' topoB tEnd.mem ∧
        (∀ v : Fin M.n, tEnd.mem (inDegB + v.val) = remInDeg γ (Q'.take (qHead + 1)) v) ∧
        (∀ v : Fin M.n, v ∈ Q' ↔ tEnd.mem (inDegB + v.val) = 0) ∧
        (∀ a b : Fin M.n, a ∈ Q'.take (qHead + 1) → M.EdgeOff γ.arcSet a b →
          b ∈ Q' → Q'.idxOf a < Q'.idxOf b)) ∧
      (∀ a, a < inDegB ∨ topoB + M.n ≤ a → tEnd.mem a = t.mem a) := by
    intro u Q qHead t hqh_lt hndQ hQu hfr_t hcsr_t hfin_t hid_t hq_iff hord_t
    have hoff_u := csrOffset_succ_fin' adjOff u
    have hj1_le : csrOffset adjOff (u.val + 1) ≤ (offPairs M γ).length :=
      hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt u.isLt)
    have hu_not_take : u ∉ Q.take qHead := by
      intro hmem
      obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take] at hk_lt
      rw [List.getElem_take] at hkeq
      have hsame : Q[k]'(by omega) = Q[qHead]'hqh_lt := hkeq.trans hQu.symm
      have := (List.nodup_iff_injective_getElem.mp hndQ) (a₁ := ⟨k, by omega⟩)
        (a₂ := ⟨qHead, hqh_lt⟩) hsame
      have := congrArg Fin.val this; dsimp only at this; omega
    have htake_succ : Q.take (qHead + 1) = Q.take qHead ++ [u] := by
      rw [List.take_succ_eq_append_getElem hqh_lt, hQu]
    have hsplit : ∀ v : Fin M.n, remInDeg γ (Q.take qHead) v =
        remInDeg γ (Q.take (qHead + 1)) v + ((adjOff u).filter (· == v)).length := fun v => by
      rw [htake_succ]; exact remInDeg_append_singleton γ hu_not_take v
    have hgo_a : ∀ (rem idx : ℕ) (Qc : List (Fin M.n)) (t' : Memory.State),
        idx + rem = (adjOff u).length → Qc.Nodup → Q.length ≤ Qc.length →
        Qc.take Q.length = Q → t'.frontier = s.frontier →
        CSRAt adjOff offOffB offEdgeB t'.mem → FinAt Qc topoB t'.mem →
        (∀ v : Fin M.n, t'.mem (inDegB + v.val) =
          remInDeg γ (Q.take (qHead + 1)) v + (((adjOff u).drop idx).filter (· == v)).length) →
        (∀ v : Fin M.n, v ∈ Qc ↔ t'.mem (inDegB + v.val) = 0) →
        (∀ a, a < inDegB ∨ topoB + M.n ≤ a → t'.mem a = t.mem a) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep
          ((offEdgeB, inDegB), topoB) rem
          (csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1), Qc.length)
        let tEnd := (Memory.spec 0).clientState t' prog
        whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep kahnRelaxArcSafe w
          ((offEdgeB, inDegB), topoB) rem
          (csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1), Qc.length) t' ∧
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 4 * rem ∧
        tEnd.frontier = s.frontier ∧
        (∃ Q' : List (Fin M.n),
          Q.length ≤ Q'.length ∧ Q'.length ≤ M.n ∧ Q'.Nodup ∧ Q'.take Q.length = Q ∧
          (Memory.spec 0).clientResult t' prog =
            (csrOffset adjOff (u.val + 1), csrOffset adjOff (u.val + 1), Q'.length) ∧
          FinAt Q' topoB tEnd.mem ∧
          (∀ v : Fin M.n, tEnd.mem (inDegB + v.val) = remInDeg γ (Q.take (qHead + 1)) v) ∧
          (∀ v : Fin M.n, v ∈ Q' ↔ tEnd.mem (inDegB + v.val) = 0)) ∧
        (∀ a, a < inDegB ∨ topoB + M.n ≤ a → tEnd.mem a = t.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro idx Qc t' hsum hndC hleQ htakeQ hfr' _ hfinC hidC hqC hout'
        have hidx : idx = (adjOff u).length := by omega
        subst hidx
        have hlenC : Qc.length ≤ M.n := by
          have := List.toFinset_card_of_nodup hndC
          have h2 : Qc.toFinset.card ≤ M.n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ Qc.toFinset
          omega
        have hid_end : ∀ v : Fin M.n, t'.mem (inDegB + v.val) = remInDeg γ (Q.take (qHead + 1)) v :=
          fun v => by simpa [List.drop_length] using hidC v
        refine ⟨by unfold whileSafe; dsimp only; omega,
          validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          ⟨Qc, hleQ, hlenC, hndC, htakeQ,
            by unfold boundedWhile; simp [clientResult_pure, hoff_u],
            by unfold boundedWhile; rw [clientState_pure]; exact hfinC,
            fun v => by unfold boundedWhile; rw [clientState_pure]; exact hid_end v,
            fun v => by unfold boundedWhile; rw [clientState_pure]; exact hqC v⟩,
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout' a ha⟩
      | succ rem ih =>
        intro idx Qc t' hsum hndC hleQ htakeQ hfr' hcsr' hfinC hidC hqC hout'
        have hidx_lt : idx < (adjOff u).length := by omega
        have hlt_j : csrOffset adjOff u.val + idx < csrOffset adjOff (u.val + 1) := by omega
        let vF : Fin M.n := (adjOff u)[idx]'hidx_lt
        have hv_mem : t'.mem (offEdgeB + (csrOffset adjOff u.val + idx)) = vF.val := by
          have := hcsr'.2 u idx hidx_lt; simpa [vF, Nat.add_assoc] using this
        have hdrop : (adjOff u).drop idx = vF :: (adjOff u).drop (idx + 1) :=
          List.drop_eq_getElem_cons hidx_lt
        have hd_v : t'.mem (inDegB + vF.val) =
            remInDeg γ (Q.take (qHead + 1)) vF +
              (((adjOff u).drop (idx + 1)).filter (· == vF)).length + 1 := by
          rw [hidC vF, hdrop, List.filter_cons]; simp; omega
        have hlenC_le : Qc.length ≤ M.n := by
          have := List.toFinset_card_of_nodup hndC
          have h2 : Qc.toFinset.card ≤ M.n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ Qc.toFinset
          omega
        have hv_not_Qc : vF ∉ Qc := by
          intro hmem; have := (hqC vF).mp hmem; omega
        have hlenC_lt : Qc.length < M.n := by
          have h1 := List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hv_not_Qc, hndC⟩)
          have h2 : (vF :: Qc).toFinset.card ≤ M.n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (vF :: Qc).toFinset
          simp only [List.length_cons] at h1; omega
        set d' := t'.mem (inDegB + vF.val) - 1
        let envA := ((offEdgeB, inDegB), topoB)
        let stA := (csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1), Qc.length)
        have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
          (body := kahnRelaxArcStep) (g := envA) (n := rem) (a := stA) hlt_j
        have hsafe1 : kahnRelaxArcSafe w (envA, stA) t' := by
          dsimp only [kahnRelaxArcSafe, envA, stA]; rw [hv_mem]
          exact ⟨by omega, hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
            hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
        have hmc1 : memoryCost (kahnRelaxArcStep (envA, stA)) t' ≤ 4 :=
          (memoryCost_kahnRelaxArcStep_le _ _).2
        by_cases hd0 : d' = 0
        · set Qc' := Qc ++ [vF]
          set m1 := Function.update t'.mem (inDegB + vF.val) 0
          set t1 : Memory.State := ⟨Function.update m1 (topoB + Qc.length) vF.val, t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (kahnRelaxArcStep (envA, stA)) =
              (csrOffset adjOff u.val + (idx + 1), csrOffset adjOff (u.val + 1), Qc'.length) := by
            unfold kahnRelaxArcStep
            rw [clientResult_bind_read, hv_mem, clientResult_bind_read, clientResult_bind_write,
              ite_eq_left hd0, clientResult_bind_write, clientResult_pure,
              List.length_append, List.length_singleton, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (kahnRelaxArcStep (envA, stA)) = t1 := by
            unfold kahnRelaxArcStep
            rw [clientState_bind_read, hv_mem, clientState_bind_read, clientState_bind_write,
              ite_eq_left hd0, clientState_bind_write, clientState_pure]
            simp [t1, m1, d', hd0]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (kahnRelaxArcStep (envA, stA))) := by
            unfold kahnRelaxArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hv_mem]
            refine validHistory_read_bind (by have := vF.isLt; omega) ?_
            refine validHistory_write_bind (by have := vF.isLt; omega)
              (by change Fits w d'; rw [hd0]; exact fits_zero w) ?_
            change (Memory.spec w).ValidHistory _ ((Memory.spec w).clientHistory _ (if d' = 0 then
              do Memory.write (topoB + Qc.length) vF.val
                 pure (csrOffset adjOff u.val + idx + 1, csrOffset adjOff (u.val + 1),
                   Qc.length + 1)
              else pure _))
            rw [ite_eq_left hd0]
            exact validHistory_write_bind (by dsimp only; omega)
              (hfit.of_le (by have := vF.isLt; omega)) (validHistory_pure _ _ _)
          have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
            csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
              (fun a _ ha2 => by dsimp only [t1, m1]; rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)])
              (fun a _ ha2 => by dsimp only [t1, m1]; rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)])
          have hndC' : Qc'.Nodup :=
            List.nodup_append.mpr ⟨hndC, List.nodup_singleton _,
              fun x hx y hy hxy =>
                hv_not_Qc (by simp only [List.mem_singleton] at hy; rwa [← hy, ← hxy])⟩
          have htakeC' : Qc'.take Q.length = Q := by
            dsimp only [Qc']; rw [List.take_append_of_le_length hleQ, htakeQ]
          have hfinC' : FinAt Qc' topoB t1.mem := by
            intro q hq
            have hq' : q < Qc.length + 1 := by simpa [Qc'] using hq
            by_cases hql : q < Qc.length
            · dsimp only [Qc', t1, m1]
              rw [List.getElem_append_left hql, Function.update_of_ne (by omega),
                Function.update_of_ne (by have := vF.isLt; omega)]
              exact hfinC q hql
            · have hqe : q = Qc.length := by omega
              subst hqe; dsimp only [Qc', t1, m1]
              rw [List.getElem_append_right le_rfl, Function.update_self]; simp
          have hidC' : ∀ v : Fin M.n, t1.mem (inDegB + v.val) =
              remInDeg γ (Q.take (qHead + 1)) v +
                (((adjOff u).drop (idx + 1)).filter (· == v)).length := by
            intro v; dsimp only [t1, m1]
            rw [Function.update_of_ne (by have := v.isLt; omega)]
            by_cases hv : v = vF
            · subst hv; rw [Function.update_self]; omega
            · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))), hidC v, hdrop,
                List.filter_cons]
              have : (vF == v) = false := beq_false_of_ne (Ne.symm hv)
              simp [this]
          have hqC' : ∀ v : Fin M.n, v ∈ Qc' ↔ t1.mem (inDegB + v.val) = 0 := by
            intro v; rw [hidC' v]
            by_cases hv : v = vF
            · subst hv
              have hz : remInDeg γ (Q.take (qHead + 1)) vF +
                  (((adjOff u).drop (idx + 1)).filter (· == vF)).length = 0 := by omega
              simp [Qc', hz]
            · have hmem' : v ∈ Qc' ↔ v ∈ Qc := by simp [Qc', hv]
              rw [hmem', hqC v, hidC v, hdrop, List.filter_cons]
              have : (vF == v) = false := beq_false_of_ne (Ne.symm hv)
              simp [this]
          have hout1 : ∀ a, a < inDegB ∨ topoB + M.n ≤ a → t1.mem a = t.mem a := fun a ha => by
            dsimp only [t1, m1]
            rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
              Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega)]
            exact hout' a ha
          have hih := ih (idx + 1) Qc' t1 (by omega) hndC' (by simp [Qc']; omega) htakeC' hfr'
            hcsr1 hfinC' hidC' hqC' hout1
          refine ⟨by unfold whileSafe; rw [ite_eq_left hlt_j]
                     exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
            by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]
               have := hih.2.2.1; dsimp only [envA] at hmc1 ⊢; omega,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by obtain ⟨Q', hQ'⟩ := hih.2.2.2.2.1
               refine ⟨Q', hQ'.1, hQ'.2.1, hQ'.2.2.1, hQ'.2.2.2.1,
                 by rw [hbw, clientResult_bind, hres1, hst1]; exact hQ'.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.2.2⟩,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
        · set t1 : Memory.State := ⟨Function.update t'.mem (inDegB + vF.val) d', t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (kahnRelaxArcStep (envA, stA)) =
              (csrOffset adjOff u.val + (idx + 1), csrOffset adjOff (u.val + 1), Qc.length) := by
            unfold kahnRelaxArcStep
            rw [clientResult_bind_read, hv_mem, clientResult_bind_read, clientResult_bind_write,
              ite_eq_right hd0, clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (kahnRelaxArcStep (envA, stA)) = t1 := by
            unfold kahnRelaxArcStep
            rw [clientState_bind_read, hv_mem, clientState_bind_read, clientState_bind_write,
              ite_eq_right hd0, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (kahnRelaxArcStep (envA, stA))) := by
            unfold kahnRelaxArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hv_mem]
            refine validHistory_read_bind (by have := vF.isLt; omega) ?_
            have hd'_le : d' ≤ (offPairs M γ).length := by
              have h1 : (((adjOff u).drop (idx + 1)).filter (· == vF)).length ≤
                  (adjOff u).length := le_trans (List.length_filter_le _ _) (by simp)
              have h2 : t'.mem (inDegB + vF.val) ≤ (offPairs M γ).length := by
                have := hsplit vF
                have h3 : remInDeg γ (Q.take qHead) vF ≤ remInDeg γ [] vF := by
                  have hsub :
                      ((List.finRange M.n).filter (fun x => decide (x ∉ Q.take qHead))).Sublist
                        (List.finRange M.n) := List.filter_sublist
                  have := List.Sublist.map
                    (fun x => ((adjOff x).filter (· == vF)).length) hsub
                  have hsum_le : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ → l₁.sum ≤ l₂.sum := by
                    intro l₁ l₂ hs; induction hs with
                    | slnil => simp
                    | cons _ _ ihs => simp; omega
                    | cons_cons _ _ ihs => simp; omega
                  rw [remInDeg_nil]; exact hsum_le this
                have hsum_cnt : remInDeg γ [] vF =
                    ((offPairs M γ).filter (fun p => p.2 == vF)).length := by
                  rw [remInDeg_nil]; exact sum_adjFromPairs_count_eq (offPairs M γ) vF
                rw [hsum_cnt] at h3
                have h4 := List.length_filter_le (fun p : Fin M.n × Fin M.n => p.2 == vF)
                  (offPairs M γ)
                have h5 : (((adjOff u).drop (idx + 1)).filter (· == vF)).length + 1 ≤
                    ((adjOff u).filter (· == vF)).length := by
                  have h6 : (adjOff u).filter (· == vF) =
                      ((adjOff u).take idx).filter (· == vF) ++
                        ((adjOff u).drop idx).filter (· == vF) := by
                    rw [← List.filter_append, List.take_append_drop]
                  rw [h6, List.length_append, hdrop, List.filter_cons]; simp
                omega
              omega
            refine validHistory_write_bind (by have := vF.isLt; omega)
              (hfit.of_le (by omega)) ?_
            change (Memory.spec w).ValidHistory _ ((Memory.spec w).clientHistory _ (if d' = 0 then
              _ else pure _))
            rw [ite_eq_right hd0]; exact validHistory_pure _ _ _
          have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
            csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
              (fun a _ ha2 => by dsimp only [t1]; rw [Function.update_of_ne (by omega)])
              (fun a _ ha2 => by dsimp only [t1]; rw [Function.update_of_ne (by omega)])
          have hfinC1 : FinAt Qc topoB t1.mem := fun q hq => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := vF.isLt; omega)]; exact hfinC q hq
          have hidC1 : ∀ v : Fin M.n, t1.mem (inDegB + v.val) =
              remInDeg γ (Q.take (qHead + 1)) v +
                (((adjOff u).drop (idx + 1)).filter (· == v)).length := by
            intro v; dsimp only [t1]
            by_cases hv : v = vF
            · subst hv; rw [Function.update_self]; omega
            · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))), hidC v, hdrop,
                List.filter_cons]
              have : (vF == v) = false := beq_false_of_ne (Ne.symm hv)
              simp [this]
          have hqC1 : ∀ v : Fin M.n, v ∈ Qc ↔ t1.mem (inDegB + v.val) = 0 := by
            intro v; rw [hidC1 v]
            by_cases hv : v = vF
            · subst hv
              have hpos : 0 < remInDeg γ (Q.take (qHead + 1)) vF +
                  (((adjOff u).drop (idx + 1)).filter (· == vF)).length := by omega
              exact ⟨fun hm => absurd hm hv_not_Qc, fun hz => by omega⟩
            · rw [hqC v, hidC v, hdrop, List.filter_cons]
              have : (vF == v) = false := beq_false_of_ne (Ne.symm hv)
              simp [this]
          have hout1 : ∀ a, a < inDegB ∨ topoB + M.n ≤ a → t1.mem a = t.mem a := fun a ha => by
            dsimp only [t1]
            rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega)]
            exact hout' a ha
          have hih := ih (idx + 1) Qc t1 (by omega) hndC hleQ htakeQ hfr' hcsr1 hfinC1 hidC1 hqC1
            hout1
          refine ⟨by unfold whileSafe; rw [ite_eq_left hlt_j]
                     exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
            by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]
               have := hih.2.2.1; dsimp only [envA] at hmc1 ⊢; omega,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by obtain ⟨Q', hQ'⟩ := hih.2.2.2.2.1
               refine ⟨Q', hQ'.1, hQ'.2.1, hQ'.2.2.1, hQ'.2.2.2.1,
                 by rw [hbw, clientResult_bind, hres1, hst1]; exact hQ'.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.2.1,
                 by rw [hbw, clientState_bind, hres1, hst1]; exact hQ'.2.2.2.2.2.2.2⟩,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
    have h0 := hgo_a (adjOff u).length 0 Q t (Nat.zero_add _) hndQ le_rfl List.take_length hfr_t
      hcsr_t hfin_t (fun v => by simpa [hsplit v] using hid_t v) hq_iff (fun _ _ => rfl)
    have hdiff : csrOffset adjOff (u.val + 1) - csrOffset adjOff u.val = (adjOff u).length := by
      omega
    rw [← hdiff] at h0
    obtain ⟨Q', hleQ, hlenQ', hndQ', htakeQ', hresQ', hfinQ', hidQ', hqQ'⟩ := h0.2.2.2.2.1
    have htake_q1 : Q'.take (qHead + 1) = Q.take (qHead + 1) := by
      rw [← htakeQ', List.take_take, Nat.min_eq_left (by omega)]
    have hord' : ∀ a b : Fin M.n, a ∈ Q'.take (qHead + 1) → M.EdgeOff γ.arcSet a b →
        b ∈ Q' → Q'.idxOf a < Q'.idxOf b := by
      intro a b ha hab hb
      rw [htake_q1, htake_succ, List.mem_append, List.mem_singleton] at ha
      have hidx_pref : ∀ x ∈ Q, Q'.idxOf x = Q.idxOf x := fun x hx => by
        have hx_lt : Q.idxOf x < Q.length := List.idxOf_lt_length_of_mem hx
        have hget : Q'[Q.idxOf x]'(by omega) = x := by
          have := List.getElem_take (xs := Q') (i := Q.idxOf x) (j := Q.length)
            (h := by rw [List.length_take]; omega)
          simp only [htakeQ'] at this; rw [← this]; exact List.getElem_idxOf hx_lt
        have := List.Nodup.idxOf_getElem hndQ' (Q.idxOf x) (by omega)
        rwa [hget] at this
      have hidx_ge : ∀ x ∈ Q', x ∉ Q → Q.length ≤ Q'.idxOf x := fun x hx hxn => by
        by_contra hlt
        have hget : Q'[Q'.idxOf x]'(by omega) = x :=
          List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
        have hmem : x ∈ Q'.take Q.length := by
          rw [List.mem_iff_getElem]
          exact ⟨Q'.idxOf x, by rw [List.length_take]; omega, by rw [List.getElem_take, hget]⟩
        rw [htakeQ'] at hmem; exact hxn hmem
      rcases ha with ha_old | hau
      · have ha_Q : a ∈ Q := List.mem_of_mem_take ha_old
        rw [hidx_pref a ha_Q]
        by_cases hbQ : b ∈ Q
        · rw [hidx_pref b hbQ]; exact hord_t a b ha_old hab hbQ
        · have := hidx_ge b hb hbQ
          have := List.idxOf_lt_length_of_mem ha_Q; omega
      · rw [hau] at hab ⊢
        have hu_Q : u ∈ Q := hQu ▸ List.getElem_mem hqh_lt
        have hidx_u : Q.idxOf u = qHead := by
          rw [← hQu]; exact List.Nodup.idxOf_getElem hndQ qHead hqh_lt
        rw [hidx_pref u hu_Q, hidx_u]
        have hb_not_Q : b ∉ Q := by
          intro hbQ
          have h0b := (hq_iff b).mp hbQ
          rw [hid_t b] at h0b
          have hpos : 0 < remInDeg γ (Q.take qHead) b :=
            (remInDeg_pos_iff γ (Q.take qHead) b).mpr ⟨u, hu_not_take, hab⟩
          omega
        have := hidx_ge b hb hb_not_Q; omega
    refine ⟨by simpa [Nat.add_zero] using h0.1, by simpa [Nat.add_zero] using h0.2.1,
      by simpa [Nat.add_zero, hdiff] using h0.2.2.1, by simpa [Nat.add_zero] using h0.2.2.2.1,
      ⟨Q', hleQ, hlenQ', hndQ', htakeQ', by simpa [Nat.add_zero] using hresQ',
        by simpa [Nat.add_zero] using hfinQ',
        fun v => by rw [htake_q1]; simpa [Nat.add_zero] using hidQ' v,
        fun v => by simpa [Nat.add_zero] using hqQ' v, hord'⟩,
      by simpa [Nat.add_zero] using h0.2.2.2.2.2⟩
  have hgo : ∀ (rem qHead : ℕ) (Q : List (Fin M.n)) (t : Memory.State),
      qHead + rem = M.n → qHead ≤ Q.length → Q.Nodup → t.frontier = s.frontier →
      CSRAt adjOff offOffB offEdgeB t.mem → FinAt Q topoB t.mem →
      (∀ v : Fin M.n, t.mem (inDegB + v.val) = remInDeg γ (Q.take qHead) v) →
      (∀ v : Fin M.n, v ∈ Q ↔ t.mem (inDegB + v.val) = 0) →
      (∀ a b : Fin M.n, a ∈ Q.take qHead → M.EdgeOff γ.arcSet a b →
        b ∈ Q → Q.idxOf a < Q.idxOf b) →
      (∀ a, a < inDegB ∨ topoB + M.n ≤ a → t.mem a = s.mem a) →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep env rem (qHead, Q.length)
      let res := (Memory.spec 0).clientResult t prog
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep kahnSafe w env rem (qHead, Q.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem + 4 * (M.m - outDegreeSum adjOff (Q.take qHead)) ∧
      tEnd.frontier = s.frontier ∧
      res.2 ≤ M.n ∧
      ((res.2 = M.n ∧ ∃ topo : List (Fin M.n),
          IsTopoOrderOff M γ topo ∧ FinAt topo topoB tEnd.mem) ∨
       (res.2 < M.n ∧ ¬Relation.Acyclic (M.EdgeOff γ.arcSet))) ∧
      (∀ a, a < inDegB ∨ topoB + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro qHead Q t hsum hle hndQ hfr_t _ hfinQ hidQ hqQ hordQ hout
      have hqh : qHead = M.n := by omega
      subst hqh
      have hlen_le : Q.length ≤ M.n := by
        have := List.toFinset_card_of_nodup hndQ
        have h2 : Q.toFinset.card ≤ M.n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ Q.toFinset
        omega
      have hlen_eq : Q.length = M.n := by omega
      have htake_full : Q.take M.n = Q := List.take_of_length_le (by omega)
      have htopo : IsTopoOrderOff M γ Q := by
        refine ⟨hndQ, hlen_eq, fun a b hab => ?_⟩
        have hmem_all : ∀ x : Fin M.n, x ∈ Q := fun x => by
          have hc : Q.toFinset.card = Fintype.card (Fin M.n) := by
            rw [List.toFinset_card_of_nodup hndQ, hlen_eq, Fintype.card_fin]
          exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hc) ▸ Finset.mem_univ x)
        exact hordQ a b (by rw [htake_full]; exact hmem_all a) hab (hmem_all b)
      refine ⟨by unfold whileSafe; dsimp only; omega,
        validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
        by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
        by unfold boundedWhile; rw [clientResult_pure]; omega,
        Or.inl ⟨by unfold boundedWhile; rw [clientResult_pure]; exact hlen_eq,
          ⟨Q, htopo, by unfold boundedWhile; rw [clientState_pure]; exact hfinQ⟩⟩,
        fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro qHead Q t hsum hle hndQ hfr_t hcsr_t hfinQ hidQ hqQ hordQ hout
      by_cases hlt : qHead < Q.length
      · let uF : Fin M.n := Q[qHead]'hlt
        have hu_mem : t.mem (topoB + qHead) = uF.val := hfinQ qHead hlt
        have hj0 : t.mem (offOffB + uF.val) = csrOffset adjOff uF.val :=
          hcsr_t.1 uF.val (le_of_lt uF.isLt)
        have hj1 : t.mem (offOffB + uF.val + 1) = csrOffset adjOff (uF.val + 1) := by
          have := hcsr_t.1 (uF.val + 1) (Nat.succ_le_of_lt uF.isLt)
          simpa [Nat.add_assoc] using this
        have hoff_u := csrOffset_succ_fin' adjOff uF
        have hj1_le : csrOffset adjOff (uF.val + 1) ≤ (offPairs M γ).length :=
          hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt uF.isLt)
        have hrs := hrow uF Q qHead t hlt hndQ rfl hfr_t hcsr_t hfinQ hidQ hqQ hordQ
        obtain ⟨Q', hleQ', hlenQ', hndQ', htakeQ', hresQ', hfinQ', hidQ', hqQ', hordQ'⟩ :=
          hrs.2.2.2.2.1
        set bw := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) kahnRelaxArcStep
          ((offEdgeB, inDegB), topoB) (csrOffset adjOff (uF.val + 1) - csrOffset adjOff uF.val)
          (csrOffset adjOff uF.val, csrOffset adjOff (uF.val + 1), Q.length)
        set t1 := (Memory.spec 0).clientState t bw
        have hres1 : (Memory.spec 0).clientResult t (kahnStep (env, (qHead, Q.length))) =
            (qHead + 1, Q'.length) := by
          unfold kahnStep
          rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hj0,
            clientResult_bind_read, hj1, clientResult_bind, hresQ', clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (kahnStep (env, (qHead, Q.length))) = t1 := by
          unfold kahnStep
          rw [clientState_bind_read, hu_mem, clientState_bind_read, hj0,
            clientState_bind_read, hj1, clientState_bind, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (kahnStep (env, (qHead, Q.length)))) := by
          unfold kahnStep
          refine validHistory_read_bind (by omega) ?_
          rw [hu_mem]
          refine validHistory_read_bind (by have := uF.isLt; omega) ?_
          rw [hj0]
          refine validHistory_read_bind (by have := uF.isLt; omega) ?_
          rw [hj1]
          exact validHistory_bind_step hrs.2.1 (validHistory_pure _ _ _)
        have hmc1 : memoryCost (kahnStep (env, (qHead, Q.length))) t ≤
            3 + 4 * (adjOff uF).length := by
          unfold kahnStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
            memoryCost_bind', memoryCost_pure]
          have := hrs.2.2.1; omega
        have hsafe1 : kahnSafe w (env, (qHead, Q.length)) t := by
          dsimp only [kahnSafe, env]; rw [hu_mem, hj0, hj1]
          refine ⟨M.n, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by have := uF.isLt; omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega), by omega, by omega,
            fun j hj1' hj2' => ?_, hrs.1⟩
          have hidx_lt : j - csrOffset adjOff uF.val < (adjOff uF).length := by omega
          have heq := hcsr_t.2 uF (j - csrOffset adjOff uF.val) hidx_lt
          have hj_eq : offEdgeB + csrOffset adjOff uF.val + (j - csrOffset adjOff uF.val) =
              offEdgeB + j := by omega
          rw [hj_eq] at heq; rw [heq]; exact ((adjOff uF)[j - csrOffset adjOff uF.val]'hidx_lt).isLt
        have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
          csrAt_of_eqOn hcsr_t (le_of_eq hm_eq)
            (fun a _ ha2 => hrs.2.2.2.2.2 a (Or.inl (by omega)))
            (fun a _ ha2 => hrs.2.2.2.2.2 a (Or.inl (by omega)))
        have hdeg_s : outDegreeSum adjOff (Q'.take (qHead + 1)) =
            outDegreeSum adjOff (Q.take qHead) + (adjOff uF).length := by
          have htk : Q'.take (qHead + 1) = Q.take qHead ++ [uF] := by
            have h1 : Q'.take (qHead + 1) = Q.take (qHead + 1) := by
              rw [← htakeQ', List.take_take, Nat.min_eq_left (by omega)]
            rw [h1, List.take_succ_eq_append_getElem hlt]
          rw [htk, outDegreeSum_append]; simp [outDegreeSum]
        have hdeg_le : outDegreeSum adjOff (Q'.take (qHead + 1)) ≤ M.m := by
          have hnd_tk : (Q'.take (qHead + 1)).Nodup := hndQ'.sublist (List.take_sublist _ _)
          have := outDegreeSum_le_csrOffset adjOff hnd_tk; omega
        have hout1 : ∀ a, a < inDegB ∨ topoB + M.n ≤ a → t1.mem a = s.mem a := fun a ha =>
          (hrs.2.2.2.2.2 a ha).trans (hout a ha)
        have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ) => p.1 < p.2)
          (body := kahnStep) (g := env) (n := rem) (a := (qHead, Q.length)) hlt
        have hih := ih (qHead + 1) Q' t1 (by omega) (by omega) hndQ' hrs.2.2.2.1 hcsr1
          hfinQ' hidQ' hqQ' hordQ' hout1
        refine ⟨by unfold whileSafe; rw [ite_eq_left hlt]
                   exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1, clientState_bind, hres1, hst1]
             exact hih.2.2.2.2.2.1,
          fun a ha => by
            rw [hbw, clientState_bind, hres1, hst1]
            exact hih.2.2.2.2.2.2 a ha⟩
      · have hqeq : qHead = Q.length := by omega
        have hlen_lt : Q.length < M.n := by omega
        have hpeq : boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) kahnStep env (rem + 1)
            (qHead, Q.length) = pure (qHead, Q.length) := by
          unfold boundedWhile; exact ite_eq_right hlt
        have hnot_acyc : ¬Relation.Acyclic (M.EdgeOff γ.arcSet) := by
          let S : Finset (Fin M.n) := Finset.univ.filter (fun v => v ∉ Q)
          have hne : S.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hall : ∀ v : Fin M.n, v ∈ Q := fun v => by
              by_contra hv
              have : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
              rw [hempty] at this; exact Finset.notMem_empty v this
            have hc : Q.toFinset.card = M.n := by
              have hu : Q.toFinset = Finset.univ := by ext v; simp [hall v]
              rw [hu, Finset.card_univ, Fintype.card_fin]
            rw [List.toFinset_card_of_nodup hndQ] at hc; omega
          refine not_acyclic_of_closed_indeg_pos S hne fun v hv => ?_
          have hv_notQ : v ∉ Q := (Finset.mem_filter.mp hv).2
          have hpos : 0 < t.mem (inDegB + v.val) := by
            by_contra h0
            exact hv_notQ ((hqQ v).mpr (by omega))
          rw [hidQ v, hqeq, List.take_length] at hpos
          obtain ⟨u, hu_notQ, huv⟩ := (remInDeg_pos_iff γ Q v).mp hpos
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_notQ⟩, huv⟩
        refine ⟨by unfold whileSafe; rw [ite_eq_right hlt]; trivial,
          by rw [hpeq]; exact validHistory_pure _ _ _,
          by rw [hpeq, memoryCost_pure]; omega,
          by rw [hpeq, clientState_pure]; exact hfr_t,
          by rw [hpeq, clientResult_pure]; omega,
          Or.inr ⟨by rw [hpeq, clientResult_pure]; exact hlen_lt, hnot_acyc⟩,
          fun a ha => by rw [hpeq, clientState_pure]; exact hout a ha⟩
  have hres := hgo M.n 0 Q0 s (Nat.zero_add _) (Nat.zero_le _) hnd0 rfl hcsr hfin0 hid0 hq0_iff
    (fun _ _ h => by simp at h) (fun _ _ => rfl)
  simpa [kahnProg, env, outDegreeSum] using hres

end Papers.arxiv_2605_13074
