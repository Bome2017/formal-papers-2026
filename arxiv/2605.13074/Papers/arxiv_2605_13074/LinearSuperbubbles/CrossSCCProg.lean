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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.CrossSCCSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2b (Word-RAM): Linear-Time Cross-SCC Weak Superbubble Program

Composes the step primitives from `CrossSCCSteps` with `buildCSRFromPairs` and Engine 1
(`dagSuperbubblesProg`) into `crossSCCProg` (`O(n + m)`).

## Main definitions

* `Papers.«arxiv-2605.13074».crossSpace`: scratch allocation size `5 * n + 3 * m + 9`.
* `Papers.«arxiv-2605.13074».crossSCCProg`: `O(n + m)` Word-RAM program emitting
  `crossWeakSuperbubbles G`.

## Main results

* `Papers.«arxiv-2605.13074».crossSCCProg_spec`,
  `Papers.«arxiv-2605.13074».crossSCCProg_realizes`: exact `PairsAt` output, `ValidHistory`,
  framing, `O(n + m)` cost, and `Basis.exact` realization certificate.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Single filtering step keeping only cross-SCC weak superbubbles with singleton endpoints. -/
def filterCrossStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((inB, outB), n), (k, cnt)) => do
    let u ← Memory.read (inB + k + k)
    let v ← Memory.read (inB + k + k + 1)
    if u < n then
      if v < n then
        Memory.write (outB + cnt + cnt) u
        Memory.write (outB + cnt + cnt + 1) v
        pure (k + 1, cnt + 1)
      else
        pure (k + 1, cnt)
    else
      pure (k + 1, cnt)

/-- Realization precondition for `filterCrossStep`. -/
@[expose] def filterCrossSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let (((inB, outB), _n), (k, cnt)) := d
  Fits w (inB + 2 * k + 1) ∧ Fits w (outB + 2 * cnt + 1) ∧ Fits w (k + 1) ∧ Fits w (cnt + 1)

theorem filterCrossStep_realizes :
    Realizes .exact filterCrossStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) filterCrossSafe (fun _ _ => 0) := by
  unfold filterCrossStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨iB, oB⟩, n⟩, ⟨k, cnt⟩⟩
    dsimp only [filterCrossSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    first
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega))

/-! ### Top-level `crossSCCProg` -/


theorem filterCross_spec {w n inB outB : ℕ}
    (l : List (Fin (n + 2) × Fin (n + 2)))
    (hdisj : outB + 2 * n ≤ inB) (hfit : Fits w (inB + 2 * l.length + 1))
    {s : Memory.State} (hfri : inB + 2 * l.length ≤ s.frontier) (hfro : outB + 2 * n ≤ s.frontier)
    (hpairs : PairsAt l inB s.mem)
    (hout_le : (l.filterMap fun p =>
      if h : p.1.val < n ∧ p.2.val < n then
        some ((⟨p.1.val, h.1⟩ : Fin n), (⟨p.2.val, h.2⟩ : Fin n))
      else none).length ≤ n) :
    let resL := l.filterMap fun p =>
      if h : p.1.val < n ∧ p.2.val < n then
        some ((⟨p.1.val, h.1⟩ : Fin n), (⟨p.2.val, h.2⟩ : Fin n))
      else none
    let prog := iterate filterCrossStep ((inB, outB), n) l.length (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe filterCrossStep filterCrossSafe w ((inB, outB), n) l.length (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * l.length ∧
    (Memory.spec 0).clientResult s prog = (l.length, resL.length) ∧
    t.frontier = s.frontier ∧
    PairsAt resL outB t.mem ∧
    (∀ a, a < outB ∨ outB + 2 * n ≤ a → t.mem a = s.mem a) := by
  let f : Fin (n + 2) × Fin (n + 2) → Option (Fin n × Fin n) := fun p =>
    if h : p.1.val < n ∧ p.2.val < n then some (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else none
  have hout_le' : (l.filterMap f).length ≤ n := hout_le
  have hgo : ∀ (rem k : ℕ) (t : Memory.State),
      k + rem = l.length → t.frontier = s.frontier →
      PairsAt ((l.take k).filterMap f) outB t.mem →
      (∀ a, a < outB ∨ outB + 2 * n ≤ a → t.mem a = s.mem a) →
      let prog := iterate filterCrossStep ((inB, outB), n) rem (k, ((l.take k).filterMap f).length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe filterCrossStep filterCrossSafe w ((inB, outB), n) rem
        (k, ((l.take k).filterMap f).length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      (Memory.spec 0).clientResult t prog = (l.length, (l.filterMap f).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (l.filterMap f) outB tEnd.mem ∧
      (∀ a, a < outB ∨ outB + 2 * n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro k t hsum hfr_t hp_t hout_t
      have hkl : k = l.length := by omega
      subst hkl
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, List.take_length],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; simpa [List.take_length] using hp_t,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout_t a ha⟩
    | succ rem ih =>
      intro k t hsum hfr_t hp_t hout_t
      have hk_lt : k < l.length := by omega
      set pk := l[k]'hk_lt
      set pref := (l.take k).filterMap f
      set pref' := (l.take (k + 1)).filterMap f
      have hpref_sub : pref.length ≤ (l.filterMap f).length := by
        have := (List.take_sublist k l).filterMap f; exact this.length_le
      have hpref'_sub : pref'.length ≤ (l.filterMap f).length := by
        have := (List.take_sublist (k + 1) l).filterMap f; exact this.length_le
      have hpref'_eq : pref' = pref ++ ([pk].filterMap f) := by
        dsimp only [pref', pref, pk]
        rw [List.take_succ_eq_append_getElem hk_lt, List.filterMap_append]
      have hu_mem : t.mem (inB + k + k) = pk.1.val :=
        (hout_t _ (Or.inr (by omega))).trans (hpairs k hk_lt).1
      have hv_mem : t.mem (inB + k + k + 1) = pk.2.val :=
        (hout_t _ (Or.inr (by omega))).trans (hpairs k hk_lt).2
      have hstep_safe : filterCrossSafe w (((inB, outB), n), (k, pref.length)) t := by
        dsimp only [filterCrossSafe]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      by_cases hcond : pk.1.val < n ∧ pk.2.val < n
      · have hlen_p' : pref'.length = pref.length + 1 := by
          rw [hpref'_eq]; simp [f, hcond]
        set t1 : Memory.State := ⟨Function.update (Function.update t.mem
          (outB + pref.length + pref.length) pk.1.val)
          (outB + pref.length + pref.length + 1) pk.2.val, t.frontier⟩
        have hstep_res : (Memory.spec 0).clientResult t
            (filterCrossStep (((inB, outB), n), (k, pref.length))) = (k + 1, pref'.length) := by
          unfold filterCrossStep
          rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
            ite_eq_left hcond.1, ite_eq_left hcond.2, clientResult_bind_write,
            clientResult_bind_write, clientResult_pure, hlen_p']
        have hstep_st : (Memory.spec 0).clientState t
            (filterCrossStep (((inB, outB), n), (k, pref.length))) = t1 := by
          unfold filterCrossStep
          rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
            ite_eq_left hcond.1, ite_eq_left hcond.2, clientState_bind_write,
            clientState_bind_write, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (filterCrossStep (((inB, outB), n), (k, pref.length)))) := by
          unfold filterCrossStep
          refine validHistory_read_bind (by omega) ?_
          rw [hu_mem]
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem, ite_eq_left hcond.1, ite_eq_left hcond.2]
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _))
        have hstep_mc : memoryCost (filterCrossStep (((inB, outB), n), (k, pref.length))) t =
            4 := by
          unfold filterCrossStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
            ite_eq_left hcond.1, ite_eq_left hcond.2,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
        have hp1 : PairsAt pref' outB t1.mem := by
          rw [hpref'_eq]
          have hfm : [pk].filterMap f = [(⟨pk.1.val, hcond.1⟩, ⟨pk.2.val, hcond.2⟩)] := by
            simp [f, hcond]
          rw [hfm]
          intro q hq
          rw [List.length_append, List.length_singleton] at hq
          by_cases hql : q < pref.length
          · rw [List.getElem_append_left hql]
            dsimp only [t1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hp_t q hql
          · have hqeq : q = pref.length := by omega
            have hget : (pref ++ [(⟨pk.1.val, hcond.1⟩, ⟨pk.2.val, hcond.2⟩)])[q]'(by
                rw [List.length_append, List.length_singleton]; omega) =
                (⟨pk.1.val, hcond.1⟩, ⟨pk.2.val, hcond.2⟩) := by subst hqeq; simp
            rw [hget]; subst hqeq
            dsimp only [t1]
            rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
            exact ⟨rfl, rfl⟩
        have hout1 : ∀ a, a < outB ∨ outB + 2 * n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hout_t a ha
        have hih := ih (k + 1) t1 (by omega) hfr_t hp1 hout1
        refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
      · have hpref'_same : pref' = pref := by
          rw [hpref'_eq]; simp [f, hcond]
        have hstep_res : (Memory.spec 0).clientResult t
            (filterCrossStep (((inB, outB), n), (k, pref.length))) = (k + 1, pref'.length) := by
          unfold filterCrossStep
          rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem, hpref'_same]
          by_cases h1 : pk.1.val < n
          · have h2 : ¬pk.2.val < n := fun h => hcond ⟨h1, h⟩
            rw [ite_eq_left h1, ite_eq_right h2, clientResult_pure]
          · rw [ite_eq_right h1, clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t
            (filterCrossStep (((inB, outB), n), (k, pref.length))) = t := by
          unfold filterCrossStep
          rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem]
          by_cases h1 : pk.1.val < n
          · have h2 : ¬pk.2.val < n := fun h => hcond ⟨h1, h⟩
            rw [ite_eq_left h1, ite_eq_right h2, clientState_pure]
          · rw [ite_eq_right h1, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t
              (filterCrossStep (((inB, outB), n), (k, pref.length)))) := by
          unfold filterCrossStep
          refine validHistory_read_bind (by omega) ?_
          rw [hu_mem]
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          by_cases h1 : pk.1.val < n
          · have h2 : ¬pk.2.val < n := fun h => hcond ⟨h1, h⟩
            rw [ite_eq_left h1, ite_eq_right h2]; exact validHistory_pure _ _ _
          · rw [ite_eq_right h1]; exact validHistory_pure _ _ _
        have hstep_mc : memoryCost (filterCrossStep (((inB, outB), n), (k, pref.length))) t =
            2 := by
          unfold filterCrossStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem]
          by_cases h1 : pk.1.val < n
          · have h2 : ¬pk.2.val < n := fun h => hcond ⟨h1, h⟩
            rw [ite_eq_left h1, ite_eq_right h2, memoryCost_pure]
          · rw [ite_eq_right h1, memoryCost_pure]
        have hp1' : PairsAt ((l.take (k + 1)).filterMap f) outB t.mem := by
          change PairsAt pref' outB t.mem; rw [hpref'_same]; exact hp_t
        have hih := ih (k + 1) t (by omega) hfr_t hp1' hout_t
        refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
          validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
  simpa using hgo l.length 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h) (fun _ _ => rfl)

/-! ### Top-level specification and realization of `crossSCCProg` -/

/-- Standalone cross-pair filtering loop wrapper for zero-work `realize` composition. -/
@[expose] def filterCrossProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, len) => iterate filterCrossStep env len (0, 0)

theorem filterCrossProg_realizes :
    Realizes .exact filterCrossProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe filterCrossStep filterCrossSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold filterCrossProg
  realize [filterCrossStep_realizes]
  rcases d with ⟨⟨⟨iB, oB⟩, n⟩, len⟩
  refine iterationSafe_map (step := filterCrossStep) (safe := filterCrossSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

/-- Workspace size allocated internally by `crossSCCProg`: `5 * n + 3 * m + 9`. -/
@[expose] def crossSpace (n m : ℕ) : ℕ := 5 * n + 3 * m + 9

/-- Linear-time Word-RAM program computing all cross-SCC weak superbubbles of `G` into `outB`.
Input: `(((offB, edgeB), (compOfB, compOffB)), (outB, n, m))`. Returns count `outCnt ≤ n`. -/
def crossSCCProg :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) → Memory.Prog ℕ
  | (((offB, edgeB), (compOfB, compOffB)), (outB, n, m)) => do
    let base ← Memory.allocDirty (n + n + n + n + n + m + m + m + 9)
    let trivB := base
    let pairB := base + n
    let curB := pairB + m + m
    let dOffB := curB + n + 2
    let dEdgeB := dOffB + n + 3
    let tmpOutB := dEdgeB + m
    let _ ← initTrivProg (((compOfB, compOffB), trivB), n)
    let _ ← clearLoopProg (((offB, edgeB), trivB), n)
    let (_, pCnt) ← emitCrossProg (((offB, edgeB), (trivB, pairB)), n)
    buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (n + 2, pCnt))
    let rawCnt ← dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, n + 2, pCnt))
    let (_, outCnt) ← filterCrossProg (((tmpOutB, outB), n), rawCnt)
    pure outCnt

/-! ### Step specifications for `crossSCCProg` -/


/-- Full functional, framing, and `O(n + m)` cost specification of `crossSCCProg`. -/
theorem crossSCCProg_spec (G : Graph) {w offB edgeB compOfB compOffB outB : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfro : offB + G.n + 1 ≤ s.frontier) (hfre : edgeB + G.m ≤ s.frontier)
    (hfrco : compOfB + G.n ≤ s.frontier) (hfrcf : compOffB + G.n + 1 ≤ s.frontier)
    (hfrout : outB + 2 * G.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + 17 * G.n + 4 * G.m + 40))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v)
    (hcoff : ∀ c, c ≤ (kosarajuComps G).length →
      s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c) :
    let prog := crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, G.n, G.m))
    let t := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 77 * G.n + 35 * G.m + 140 ∧
    (Memory.spec 0).clientResult s prog = (crossWeakSuperbubbles G).length ∧
    t.frontier = s.frontier + 17 * G.n + 3 * G.m + 33 ∧
    PairsAt (crossWeakSuperbubbles G) outB t.mem ∧
    (∀ a < s.frontier, (a < outB ∨ outB + 2 * G.n ≤ a) → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  set base := s.frontier
  set trivB := base
  set pairB := base + G.n
  set curB := pairB + G.m + G.m
  set dOffB := curB + G.n + 2
  set dEdgeB := dOffB + G.n + 3
  set tmpOutB := dEdgeB + G.m
  have hsp : G.n + G.n + G.n + G.n + G.n + G.m + G.m + G.m + 9 = 5 * G.n + 3 * G.m + 9 := by omega
  have hv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty (5 * G.n + 3 * G.m + 9))) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  set s0 : Memory.State := ⟨s.mem, base + (5 * G.n + 3 * G.m + 9)⟩
  have hwf0 : Memory.WellFormed w s0 := by
    have h := wellFormed_clientState hwf hv0
    rw [clientState_allocDirty] at h
    exact h
  have h1 := initTriv_spec G (w := w) (compOfB := compOfB) (compOffB := compOffB) (trivB := trivB)
    (s := s0) (by omega) (by omega) (hfit.of_le (by omega)) (by dsimp [s0]; omega) hco hcoff
  set s1 := (Memory.spec 0).clientState s0 (iterate initTrivStep ((compOfB, compOffB), trivB) G.n 0)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 h1.2.1
  have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr (le_of_eq hm_eq.symm)
    (fun a _ ha2 => h1.2.2.2.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => h1.2.2.2.2.2 a (Or.inl (by omega)))
  have h2 := clearLoop_spec G (w := w) (offB := offB) (edgeB := edgeB) (trivB := trivB)
    (by omega) (by omega) (hfit.of_le (by omega)) (by rw [h1.2.2.2.1]; dsimp [s0]; omega)
    hcsr1 h1.2.2.2.2.1
  set s2 := (Memory.spec 0).clientState s1 (iterate clearLoopRowStep ((offB, edgeB), trivB) G.n 0)
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.2.1
  have hcsr2 : CSRAt G.adj offB edgeB s2.mem := csrAt_of_eqOn hcsr1 (le_of_eq hm_eq.symm)
    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
  have h3 := emitCross_spec G (w := w) (offB := offB) (edgeB := edgeB) (trivB := trivB)
    (pairB := pairB) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
    (by rw [h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega) hcsr2 h2.2.2.2.2.1
  set s3 := (Memory.spec 0).clientState s2
    (iterate emitCrossRowStep (((offB, edgeB), (trivB, pairB)), G.n) G.n (0, 0))
  have hwf3 : Memory.WellFormed w s3 := wellFormed_clientState hwf2 h3.2.1
  set pCnt := (crossPairs G).length
  have hp_le : pCnt ≤ G.m := length_crossPairs_le G
  have hlay_csr : BuildCSRLayout pairB curB dOffB dEdgeB (G.n + 2) pCnt :=
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
     Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
  have h4_spec := buildCSRFromPairs_spec (crossPairs G) hlay_csr h3.2.2.2.2.2.1
  have h4_vh := validHistory_buildCSRFromPairs (w := w) (crossPairs G) hwf3 hlay_csr
    h3.2.2.2.2.2.1
    (by rw [h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega)
    (by rw [h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega)
    (by rw [h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega)
    (by rw [h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  set s4 := (Memory.spec 0).clientState s3
    (buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (G.n + 2, pCnt)))
  have hs4_fr : s4.frontier = base + 5 * G.n + 3 * G.m + 9 := by
    rw [h4_spec.1, h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1]; dsimp [s0]; omega
  have hD_m : csrOffset (crossGraph G).adj (crossGraph G).n = pCnt :=
    csrOffset_adjFromPairs_full (crossPairs G)
  have hacyc := isDigraphAcyclic_of_isCrossSCCGraph (isCrossSCCGraph_crossGraph G)
  have h5 := dagSuperbubblesProg_spec (crossGraph G) hacyc (w := w) (offB := dOffB)
    (edgeB := dEdgeB) (outB := tmpOutB) (by rw [hs4_fr]; simp only [crossGraph_n]; omega)
    (by rw [hs4_fr, hD_m]; omega) (by rw [hs4_fr]; simp only [crossGraph_n]; omega)
    (hfit.of_le (by rw [hs4_fr, hD_m]; simp only [crossGraph_n]; omega)) h4_spec.2.1
  set s5 := (Memory.spec 0).clientState s4
    (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt)))
  have hs5_eq : dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt)) =
      dagSuperbubblesProg ((dOffB, dEdgeB),
        (tmpOutB, (crossGraph G).n, csrOffset (crossGraph G).adj (crossGraph G).n)) := by
    rw [hD_m]; rfl
  have hcn : (crossGraph G).n = G.n + 2 := rfl
  set dagL : List (Fin (G.n + 2) × Fin (G.n + 2)) := dagSuperbubbles (crossGraph G)
  have hdag_len : dagL.length ≤ G.n + 2 := length_dagSuperbubbles_le (crossGraph G)
  have h6 := filterCross_spec (w := w) (n := G.n) (inB := tmpOutB) (outB := outB)
    dagL (by omega) (hfit.of_le (by omega)) (s := s5)
    (by rw [show s5 = (Memory.spec 0).clientState s4
          (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt))) from rfl,
        hs5_eq, h5.2.2.2.1, hs4_fr, hcn]; omega)
    (by rw [show s5 = (Memory.spec 0).clientState s4
          (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt))) from rfl,
        hs5_eq, h5.2.2.2.1, hs4_fr, hcn]; omega)
    (by rw [show s5 = (Memory.spec 0).clientState s4
          (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt))) from rfl,
        hs5_eq]; exact h5.2.2.2.2.1) (crossWeakSuperbubbles_spec G).2.1
  set s6 := (Memory.spec 0).clientState s5
    (iterate filterCrossStep ((tmpOutB, outB), G.n) dagL.length (0, 0))
  have hres_all : (Memory.spec 0).clientResult s
      (crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, G.n, G.m))) =
      (crossWeakSuperbubbles G).length := by
    unfold crossSCCProg filterCrossProg
    simp only [initTrivProg_eq_iterate, clearLoopProg_eq_iterate, emitCrossProg_eq_iterate]
    rw [hsp]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientResult s0 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s1 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s2 _ = _
    rw [clientResult_bind, h3.2.2.2.1]; dsimp only
    change (Memory.spec 0).clientResult s3 _ = _
    rw [clientResult_bind]; change (Memory.spec 0).clientResult s4 _ = _
    rw [clientResult_bind, hs5_eq, h5.2.2.1, ← hs5_eq]
    change (Memory.spec 0).clientResult s5
      (do let p ← iterate filterCrossStep ((tmpOutB, outB), G.n) dagL.length (0, 0); pure p.2) = _
    rw [clientResult_bind, h6.2.2.2.1, clientResult_pure]; rfl
  have hst_all : (Memory.spec 0).clientState s
      (crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, G.n, G.m))) = s6 := by
    unfold crossSCCProg filterCrossProg
    simp only [initTrivProg_eq_iterate, clearLoopProg_eq_iterate, emitCrossProg_eq_iterate]
    rw [hsp]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty]
    change (Memory.spec 0).clientState s0 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s1 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s2 _ = _
    rw [clientState_bind, h3.2.2.2.1]; dsimp only
    change (Memory.spec 0).clientState s3 _ = _
    rw [clientState_bind]; change (Memory.spec 0).clientState s4 _ = _
    rw [clientState_bind, hs5_eq, h5.2.2.1, ← hs5_eq]
    change (Memory.spec 0).clientState s5
      (do let p ← iterate filterCrossStep ((tmpOutB, outB), G.n) dagL.length (0, 0); pure p.2) = _
    rw [clientState_bind, clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_⟩
  · unfold crossSCCProg filterCrossProg
    simp only [initTrivProg_eq_iterate, clearLoopProg_eq_iterate, emitCrossProg_eq_iterate]
    rw [hsp]
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    refine validHistory_bind_step h1.2.1 (validHistory_bind_step h2.2.1
      (validHistory_bind_step h3.2.1 ?_))
    rw [h3.2.2.2.1]; dsimp only
    refine validHistory_bind_step h4_vh (validHistory_bind_step (hs5_eq ▸ h5.1) ?_)
    rw [hs5_eq, h5.2.2.1, ← hs5_eq]
    exact validHistory_bind_step h6.2.1 (validHistory_pure _ _ _)
  · unfold crossSCCProg filterCrossProg
    simp only [initTrivProg_eq_iterate, clearLoopProg_eq_iterate, emitCrossProg_eq_iterate]
    rw [hsp]
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + memoryCost _ s0 ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost _ s0 + memoryCost _ s1) ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost _ s0 + (memoryCost _ s1 + memoryCost _ s2)) ≤ _
    rw [memoryCost_bind', h3.2.2.2.1]; dsimp only
    change 1 + (memoryCost _ s0 + (memoryCost _ s1 + (memoryCost _ s2 + memoryCost _ s3))) ≤ _
    rw [memoryCost_bind']
    change 1 + (memoryCost _ s0 + (memoryCost _ s1 +
      (memoryCost _ s2 + (memoryCost _ s3 + memoryCost _ s4)))) ≤ _
    rw [memoryCost_bind', hs5_eq, h5.2.2.1, ← hs5_eq]
    change 1 + (memoryCost _ s0 + (memoryCost _ s1 + (memoryCost _ s2 + (memoryCost _ s3 +
      (memoryCost (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt))) s4 +
        memoryCost (do let p ← iterate filterCrossStep ((tmpOutB, outB), G.n) dagL.length (0, 0)
                       pure p.2) s5))))) ≤ _
    rw [memoryCost_bind', memoryCost_pure]
    have m1 := h1.2.2.1
    have m2 := h2.2.2.1
    have m3 := h3.2.2.1
    have m4 := memoryCost_buildCSRFromPairs pairB curB dOffB dEdgeB (G.n + 2) pCnt s3
    have m5 : memoryCost (dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt))) s4 ≤
        59 * (G.n + 2) + 21 * pCnt + 1 := by
      have h5m := h5.2.1; rw [← hs5_eq] at h5m; exact le_trans h5m (by rw [hD_m, hcn])
    have m6 := h6.2.2.1
    dsimp only [trivB, pairB, curB, dOffB, dEdgeB, base] at m1 m2 m3 m4
    omega
  · rw [hst_all, h6.2.2.2.2.1]; dsimp only [s5]
    rw [hs5_eq, h5.2.2.2.1, hs4_fr, hcn]; omega
  · rw [hst_all]; exact h6.2.2.2.2.2.1
  · intro a ha hout_a
    rw [hst_all, h6.2.2.2.2.2.2 a hout_a]; dsimp only [s5]
    rw [hs5_eq, h5.2.2.2.2.2 a (by rw [hs4_fr]; omega) (Or.inl (by omega)),
      h4_spec.2.2 a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      h3.2.2.2.2.2.2 a (Or.inl (by omega)), h2.2.2.2.2.2 a (Or.inl (by omega)),
      h1.2.2.2.2.2 a (Or.inl (by omega))]

/-- Exact-basis realization certificate for `crossSCCProg` with zero absorbed local work. -/
theorem crossSCCProg_realizes :
    Realizes .exact crossSCCProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let (((offB, edgeB), (compOfB, compOffB)), (outB, n, m)) := d
        offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧
        compOfB + n ≤ s.frontier ∧ compOffB + n + 1 ≤ s.frontier ∧
        outB + 2 * n ≤ s.frontier ∧
        Fits w (s.frontier + 17 * n + 4 * m + 40) ∧
        ∃ G : Graph, G.n = n ∧ G.m = m ∧ CSRAt G.adj offB edgeB s.mem ∧
          (∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v) ∧
          (∀ c, c ≤ (kosarajuComps G).length →
            s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c))
      (fun _ _ => 0) := by
  unfold crossSCCProg
  realize [initTrivProg_realizes, clearLoopProg_realizes, emitCrossProg_realizes,
    buildCSRFromPairs_realizes, dagSuperbubblesProg_realizes, filterCrossProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨offB, edgeB⟩, ⟨compOfB, compOffB⟩⟩, ⟨outB, n, m⟩⟩
    simp only [initTrivProg_eq_iterate, clearLoopProg_eq_iterate,
      emitCrossProg_eq_iterate] at h ⊢
    obtain ⟨hfro, hfre, hfrco, hfrcf, hfrout, hfit, G, hn, hm, hcsr, hco, hcoff⟩ := h
    subst hn; subst hm
    have hm_eq : G.m = csrOffset G.adj G.n := rfl
    first
    | exact hfit.of_le (by omega)
    | ( set base := s.frontier
        set trivB := base
        set pairB := base + G.n
        set curB := pairB + G.m + G.m
        set dOffB := curB + G.n + 2
        set dEdgeB := dOffB + G.n + 3
        set tmpOutB := dEdgeB + G.m
        set s0 : Memory.State :=
          ⟨s.mem, base + (G.n + G.n + G.n + G.n + G.n + G.m + G.m + G.m + 9)⟩
        have hfr0 : s0.frontier = base + 5 * G.n + 3 * G.m + 9 := by dsimp [s0]; omega
        have hco0 : ∀ v : Fin G.n,
            s0.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v := hco
        have hcoff0 : ∀ c, c ≤ (kosarajuComps G).length →
            s0.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c := hcoff
        have hcsr0 : CSRAt G.adj offB edgeB s0.mem := hcsr
        have h1 := initTriv_spec G (w := w) (compOfB := compOfB) (compOffB := compOffB)
          (trivB := trivB) (s := s0) (by omega) (by omega) (hfit.of_le (by omega))
          (by rw [hfr0]; omega) hco0 hcoff0
        first
        | exact h1.1
        | ( set s1 := (Memory.spec 0).clientState s0
              (iterate initTrivStep ((compOfB, compOffB), trivB) G.n 0)
            have hcsr1 : CSRAt G.adj offB edgeB s1.mem := csrAt_of_eqOn hcsr0 (le_of_eq hm_eq.symm)
              (fun a _ ha2 => h1.2.2.2.2.2 a (Or.inl (by omega)))
              (fun a _ ha2 => h1.2.2.2.2.2 a (Or.inl (by omega)))
            have h2 := clearLoop_spec G (w := w) (offB := offB) (edgeB := edgeB) (trivB := trivB)
              (by omega) (by omega) (hfit.of_le (by omega)) (by rw [h1.2.2.2.1, hfr0]; omega)
              hcsr1 h1.2.2.2.2.1
            first
            | exact h2.1
            | ( set s2 := (Memory.spec 0).clientState s1
                  (iterate clearLoopRowStep ((offB, edgeB), trivB) G.n 0)
                have hcsr2 : CSRAt G.adj offB edgeB s2.mem :=
                  csrAt_of_eqOn hcsr1 (le_of_eq hm_eq.symm)
                    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
                    (fun a _ ha2 => h2.2.2.2.2.2 a (Or.inl (by omega)))
                have h3 := emitCross_spec G (w := w) (offB := offB) (edgeB := edgeB)
                  (trivB := trivB) (pairB := pairB) (by omega) (by omega) (by omega)
                  (hfit.of_le (by omega)) (by rw [h2.2.2.2.1, h1.2.2.2.1, hfr0]; omega) hcsr2
                  h2.2.2.2.2.1
                first
                | exact h3.1
                | ( rw [h3.2.2.2.1]; dsimp only
                    set pCnt := (crossPairs G).length
                    have hp_le : pCnt ≤ G.m := length_crossPairs_le G
                    have hlay_csr : BuildCSRLayout pairB curB dOffB dEdgeB (G.n + 2) pCnt :=
                      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
                       Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
                    set s3 := (Memory.spec 0).clientState s2
                      (iterate emitCrossRowStep (((offB, edgeB), (trivB, pairB)), G.n) G.n (0, 0))
                    have h4 := buildCSRFromPairs_spec (crossPairs G) hlay_csr h3.2.2.2.2.2.1
                    have hs4_fr : ((Memory.spec 0).clientState s3
                        (buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)),
                          (G.n + 2, pCnt)))).frontier =
                        base + 5 * G.n + 3 * G.m + 9 := by
                      rw [h4.1, h3.2.2.2.2.1, h2.2.2.2.1, h1.2.2.2.1, hfr0]
                    have hD_m : csrOffset (crossGraph G).adj (crossGraph G).n = pCnt :=
                      csrOffset_adjFromPairs_full (crossPairs G)
                    have hacyc := isDigraphAcyclic_of_isCrossSCCGraph (isCrossSCCGraph_crossGraph G)
                    first
                    | exact hlay_csr
                    | exact hfit.of_le (by omega)
                    | exact ⟨crossPairs G, rfl, h3.2.2.2.2.2.1⟩
                    | exact (by rw [hs4_fr]; omega)
                    | exact ⟨crossGraph G, rfl, hD_m, hacyc, h4.2.1⟩
                    | ( set s4 := (Memory.spec 0).clientState s3
                          (buildCSRFromPairs (((pairB, curB), (dOffB, dEdgeB)), (G.n + 2, pCnt)))
                        have h5 := dagSuperbubblesProg_spec (crossGraph G) hacyc (w := w)
                          (offB := dOffB) (edgeB := dEdgeB) (outB := tmpOutB)
                          (by rw [hs4_fr]; simp only [crossGraph_n]; omega)
                          (by rw [hs4_fr, hD_m]; omega)
                          (by rw [hs4_fr]; simp only [crossGraph_n]; omega)
                          (hfit.of_le (by
                            rw [hs4_fr, hD_m]; simp only [crossGraph_n]; omega)) h4.2.1
                        have hs5_eq :
                            dagSuperbubblesProg ((dOffB, dEdgeB), (tmpOutB, G.n + 2, pCnt)) =
                            dagSuperbubblesProg ((dOffB, dEdgeB),
                              (tmpOutB, (crossGraph G).n,
                                csrOffset (crossGraph G).adj (crossGraph G).n)) := by
                          rw [hD_m]; rfl
                        rw [hs5_eq, h5.2.2.1]
                        have hcn : (crossGraph G).n = G.n + 2 := rfl
                        set dagL : List (Fin (G.n + 2) × Fin (G.n + 2)) :=
                          dagSuperbubbles (crossGraph G)
                        have hdag_len : dagL.length ≤ G.n + 2 :=
                          length_dagSuperbubbles_le (crossGraph G)
                        have h6 := filterCross_spec (w := w) (n := G.n) (inB := tmpOutB)
                          (outB := outB) dagL (by omega)
                          (hfit.of_le (by omega))
                          (by rw [h5.2.2.2.1, hs4_fr, hcn]; omega)
                          (by rw [h5.2.2.2.1, hs4_fr, hcn]; omega)
                          h5.2.2.2.2.1 (crossWeakSuperbubbles_spec G).2.1
                        exact h6.1))))))

end Papers.arxiv_2605_13074
