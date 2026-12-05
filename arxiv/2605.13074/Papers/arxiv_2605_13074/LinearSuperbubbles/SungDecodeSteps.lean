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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2c-ii Word-RAM Steps (Passes 3–4): External-Arc Emission & Decoding

Implements and certifies `emitSungExtProg` (Pass 3) and `decodeSungProg` (Pass 4) for the
linear-time intra-SCC Sung DAG Word-RAM program (`SungProg.lean`).
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 3: Emit Sung DAG external-arc pairs (`emitSungExtProg`) -/

/-- Helper emitting external incoming arc(s) for local vertex `a` (`0`, `1`, or `2` pairs). -/
@[expose] def emitSungExtIn (pairB k rLoc ei a pCnt : ℕ) : Memory.Prog ℕ :=
  if ei = 1 then do
    Memory.write (pairB + pCnt + pCnt) (k + 1)
    Memory.write (pairB + pCnt + pCnt + 1) a
    if a = rLoc then do
      Memory.write (pairB + pCnt + pCnt + 2) (k + 1)
      Memory.write (pairB + pCnt + pCnt + 3) k
      pure (pCnt + 2)
    else pure (pCnt + 1)
  else pure pCnt

private theorem clientResult_emitSungExtIn_le (pairB k rLoc ei a pCnt : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (emitSungExtIn pairB k rLoc ei a pCnt) ≤ pCnt + 2 := by
  unfold emitSungExtIn
  by_cases h1 : ei = 1
  · rw [ite_eq_left h1]
    by_cases h2 : a = rLoc
    · rw [ite_eq_left h2, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure]
    · rw [ite_eq_right h2, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure]; omega
  · rw [ite_eq_right h1, clientResult_pure]; omega

/-- Emit external-arc pairs for local vertex `a` (`extInB[a]`, `extOutB[a]`). -/
def emitSungExtStep : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((extInB, extOutB), pairB), (k, rLoc)), (a, pCnt)) =>
    Memory.read (extInB + a) >>= fun ei =>
    Memory.read (extOutB + a) >>= fun eo =>
    emitSungExtIn pairB k rLoc ei a pCnt >>= fun p1 =>
    (if eo = 1 then do
        Memory.write (pairB + p1 + p1) a
        Memory.write (pairB + p1 + p1 + 1) (k + 2)
        if a = rLoc then do
          Memory.write (pairB + p1 + p1 + 2) k
          Memory.write (pairB + p1 + p1 + 3) (k + 2)
          pure (p1 + 2)
        else pure (p1 + 1)
      else pure p1) >>= fun p2 =>
    pure (a + 1, p2)

/-- Realization precondition for `emitSungExtStep`. -/
@[expose] def emitSungExtSafe (w : ℕ)
    (d : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let ((((extInB, extOutB), pairB), (k, _rLoc)), (a, pCnt)) := d
  Fits w 1 ∧ Fits w (extInB + a) ∧ Fits w (extOutB + a) ∧
  Fits w (pairB + 2 * pCnt + 7) ∧ Fits w (k + 2) ∧ Fits w (a + 1) ∧ Fits w (pCnt + 4)

theorem emitSungExtStep_realizes :
    Realizes .exact emitSungExtStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitSungExtSafe (fun _ _ => 0) := by
  unfold emitSungExtStep emitSungExtIn
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨eiB, eoB⟩, prB⟩, ⟨k, rL⟩⟩, ⟨a, pC⟩⟩
    dsimp only [emitSungExtSafe] at h ⊢
    obtain ⟨hf1, h1, h2, h3, h4, h5, _h6⟩ := h
    have hp1 : (Memory.spec 0).clientResult s
        (emitSungExtIn prB k rL (s.mem (eiB + a)) a pC) ≤ pC + 2 :=
      clientResult_emitSungExtIn_le prB k rL (s.mem (eiB + a)) a pC s
    dsimp only [emitSungExtIn] at hp1
    first
    | exact hf1 | exact h1 | exact h2 | exact h3.of_le (by omega)
    | exact h4.of_le (by omega) | exact h5)

/-- Standalone loop wrapper for `emitSungExtStep`. -/
@[expose] def emitSungExtProg : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, p0) => iterate emitSungExtStep env env.2.1 (0, p0)

theorem emitSungExtProg_eq_iterate (env : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (p0 : ℕ) :
    emitSungExtProg (env, p0) = iterate emitSungExtStep env env.2.1 (0, p0) := rfl

theorem emitSungExtProg_realizes :
    Realizes .exact emitSungExtProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitSungExtStep emitSungExtSafe w d.1 d.1.2.1 (0, d.2) s)
      (fun _ _ => 0) := by
  unfold emitSungExtProg
  realize [emitSungExtStep_realizes]
  rcases d with ⟨⟨⟨⟨eiB, eoB⟩, prB⟩, ⟨k, rL⟩⟩, p0⟩
  refine iterationSafe_map (step := emitSungExtStep) (safe := emitSungExtSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem emitSungExt_spec (G : Graph) {C : List (Fin G.n)} (rLoc : Fin C.length)
    {w extInB extOutB pairB p0 : ℕ}
    (hdei : extInB + C.length ≤ pairB) (hdeo : extOutB + C.length ≤ pairB)
    (hfit : Fits w (pairB + 2 * (p0 + 2 * C.length + 2) + 8))
    {s : Memory.State} (hfr : pairB + 2 * (p0 + 2 * C.length + 2) ≤ s.frontier)
    (hei : ∀ a : Fin C.length, s.mem (extInB + a.val) = (hasExtInB G C a).toNat)
    (heo : ∀ a : Fin C.length, s.mem (extOutB + a.val) = (hasExtOutB G C a).toNat) :
    let env := (((extInB, extOutB), pairB), (C.length, rLoc.val))
    let prog := iterate emitSungExtStep env C.length (0, p0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitSungExtStep emitSungExtSafe w env C.length (0, p0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 10 * C.length ∧
    (Memory.spec 0).clientResult s prog = (C.length, p0 + (sungExtPairs G C rLoc).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (sungExtPairs G C rLoc) (pairB + 2 * p0) t.mem ∧
    (∀ addr, addr < pairB + 2 * p0 ∨
      pairB + 2 * (p0 + (sungExtPairs G C rLoc).length) ≤ addr → t.mem addr = s.mem addr) := by
  have hgo : ∀ (rem a : ℕ) (t : Memory.State),
      (hsum : a + rem = C.length) → t.frontier = s.frontier →
      (∀ b : Fin C.length, t.mem (extInB + b.val) = (hasExtInB G C b).toNat) →
      (∀ b : Fin C.length, t.mem (extOutB + b.val) = (hasExtOutB G C b).toNat) →
      PairsAt (((List.finRange C.length).take a).flatMap (sungExtPair G C rLoc))
        (pairB + 2 * p0) t.mem →
      (∀ addr, addr < pairB + 2 * p0 ∨
        pairB + 2 * (p0 +
          (((List.finRange C.length).take a).flatMap (sungExtPair G C rLoc)).length)
          ≤ addr → t.mem addr = s.mem addr) →
      let env := (((extInB, extOutB), pairB), (C.length, rLoc.val))
      let pref := ((List.finRange C.length).take a).flatMap (sungExtPair G C rLoc)
      let prog := iterate emitSungExtStep env rem (a, p0 + pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitSungExtStep emitSungExtSafe w env rem (a, p0 + pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 10 * rem ∧
      (Memory.spec 0).clientResult t prog = (C.length, p0 + (sungExtPairs G C rLoc).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (sungExtPairs G C rLoc) (pairB + 2 * p0) tEnd.mem ∧
      (∀ addr, addr < pairB + 2 * p0 ∨
        pairB + 2 * (p0 + (sungExtPairs G C rLoc).length) ≤ addr → tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro a t hsum hfr_t _ _ hpairs_t hout_t
      have ha : a = C.length := by omega
      subst ha
      have htake : ((List.finRange C.length).take C.length).flatMap (sungExtPair G C rLoc) =
          sungExtPairs G C rLoc := by
        rw [List.take_of_length_le (by simp)]; rfl
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, htake],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; rwa [← htake],
        fun addr ha' => by
          unfold iterate; rw [clientState_pure]; exact hout_t addr (by rwa [htake])⟩
    | succ rem ih =>
      intro a t hsum hfr_t hei_t heo_t hpairs_t hout_t
      have ha_lt : a < C.length := by omega
      let aF : Fin C.length := ⟨a, ha_lt⟩
      set pref := ((List.finRange C.length).take a).flatMap (sungExtPair G C rLoc)
      set pref' := ((List.finRange C.length).take (a + 1)).flatMap (sungExtPair G C rLoc)
      have hpref'_eq : pref' = pref ++ sungExtPair G C rLoc aF := by
        have hlt : a < (List.finRange C.length).length := by simp [ha_lt]
        simp only [pref', pref, List.take_succ_eq_append_getElem hlt, List.flatMap_append,
          List.flatMap_singleton, List.getElem_finRange]; rfl
      have hpref'_le : pref'.length ≤ 2 * C.length + 2 := by
        have hsub : pref'.length ≤ (sungExtPairs G C rLoc).length := by
          have hsp : List.finRange C.length =
              (List.finRange C.length).take (a + 1) ++ (List.finRange C.length).drop (a + 1) :=
            (List.take_append_drop _ _).symm
          have h1 : (sungExtPairs G C rLoc).length =
              pref'.length +
                (((List.finRange C.length).drop (a + 1)).flatMap
                  (sungExtPair G C rLoc)).length := by
            conv_lhs => rw [sungExtPairs_eq, hsp, List.flatMap_append, List.length_append]
          omega
        exact le_trans hsub (length_sungExtPairs_le G C rLoc)
      set pc := p0 + pref.length
      set env := (((extInB, extOutB), pairB), (C.length, rLoc.val))
      let inL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
        if hasExtInB G C aF then
          if aF = rLoc then
            [(⟨C.length + 1, by omega⟩, ⟨a, by omega⟩),
             (⟨C.length + 1, by omega⟩, ⟨C.length, by omega⟩)]
          else [(⟨C.length + 1, by omega⟩, ⟨a, by omega⟩)]
        else []
      let outL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
        if hasExtOutB G C aF then
          if aF = rLoc then
            [(⟨a, by omega⟩, ⟨C.length + 2, by omega⟩),
             (⟨C.length, by omega⟩, ⟨C.length + 2, by omega⟩)]
          else [(⟨a, by omega⟩, ⟨C.length + 2, by omega⟩)]
        else []
      have hpair_eq : sungExtPair G C rLoc aF = inL ++ outL := rfl
      set progIn : Memory.Prog ℕ :=
        if (hasExtInB G C aF).toNat = 1 then do
          Memory.write (pairB + pc + pc) (C.length + 1)
          Memory.write (pairB + pc + pc + 1) a
          if a = rLoc.val then do
            Memory.write (pairB + pc + pc + 2) (C.length + 1)
            Memory.write (pairB + pc + pc + 3) C.length
            pure (pc + 2)
          else pure (pc + 1)
        else pure pc
      set tIn := (Memory.spec 0).clientState t progIn
      have hin_spec : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t progIn) ∧
          memoryCost progIn t ≤ 4 ∧
          (Memory.spec 0).clientResult t progIn = pc + inL.length ∧
          tIn.frontier = s.frontier ∧
          PairsAt inL (pairB + 2 * pc) tIn.mem ∧
          (∀ addr, addr < pairB + 2 * pc ∨ pairB + 2 * (pc + inL.length) ≤ addr →
            tIn.mem addr = t.mem addr) := by
        cases hbi : hasExtInB G C aF
        · have hin_eq : inL = [] := by dsimp only [inL]; rw [hbi]; rfl
          have hpi_eq : progIn = pure pc := by
            dsimp only [progIn]; rw [hbi, Bool.toNat_false, ite_eq_right (by omega)]
          have htIn_eq : tIn = t := by dsimp only [tIn]; rw [hpi_eq, clientState_pure]
          rw [hin_eq, hpi_eq, htIn_eq]
          exact ⟨validHistory_pure _ _ _, by rw [memoryCost_pure]; omega,
            by rw [clientResult_pure]; simp, hfr_t, fun _ h => by simp at h, fun _ _ => rfl⟩
        · by_cases har : a = rLoc.val
          · have harF : aF = rLoc := Fin.ext har
            have hin_eq : inL = [(⟨C.length + 1, by omega⟩, ⟨a, by omega⟩),
                (⟨C.length + 1, by omega⟩, ⟨C.length, by omega⟩)] := by
              dsimp only [inL]; rw [hbi]; simp [harF]
            have hpi_eq : progIn = (do
                Memory.write (pairB + pc + pc) (C.length + 1)
                Memory.write (pairB + pc + pc + 1) a
                Memory.write (pairB + pc + pc + 2) (C.length + 1)
                Memory.write (pairB + pc + pc + 3) C.length
                pure (pc + 2)) := by
              dsimp only [progIn]; rw [hbi, Bool.toNat_true, ite_eq_left rfl, ite_eq_left har]
            have hpc2 : pc + 2 ≤ p0 + 2 * C.length + 2 := by
              have : pref.length + inL.length ≤ pref'.length := by
                rw [hpref'_eq, hpair_eq, List.length_append, List.length_append]; omega
              rw [hin_eq] at this; simp at this; omega
            have htIn_eq : tIn = (Memory.spec 0).clientState t (do
                Memory.write (pairB + pc + pc) (C.length + 1)
                Memory.write (pairB + pc + pc + 1) a
                Memory.write (pairB + pc + pc + 2) (C.length + 1)
                Memory.write (pairB + pc + pc + 3) C.length
                pure (pc + 2)) := by dsimp only [tIn]; rw [hpi_eq]
            rw [hin_eq, hpi_eq, htIn_eq]
            refine ⟨validHistory_write_bind (by omega) (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                    (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                      (validHistory_pure _ _ _)))),
              by rw [memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, memoryCost_pure],
              by rw [clientResult_bind_write, clientResult_bind_write,
                  clientResult_bind_write, clientResult_bind_write, clientResult_pure]; rfl,
              by rw [clientState_bind_write, clientState_bind_write,
                  clientState_bind_write, clientState_bind_write, clientState_pure]; exact hfr_t,
              ?_, ?_⟩
            · intro q hq
              rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_pure]
              have hq2 : q = 0 ∨ q = 1 := by simp at hq; omega
              rcases hq2 with rfl | rfl
              · have ha0 : pairB + 2 * pc = pairB + pc + pc := by omega
                simp only [Nat.add_zero, ha0, List.getElem_cons_zero]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_self]⟩
              · have ha0 : pairB + 2 * pc + 1 + 1 = pairB + pc + pc + 2 := by omega
                simp only [ha0, List.getElem_cons_succ, List.getElem_cons_zero]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_self]⟩
            · intro addr ha
              rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_pure]
              dsimp only; simp only [List.length_cons, List.length_nil] at ha
              rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega)]
          · have harF : aF ≠ rLoc := fun h => har (congrArg Fin.val h)
            have hin_eq : inL = [(⟨C.length + 1, by omega⟩, ⟨a, by omega⟩)] := by
              dsimp only [inL]; rw [hbi]; simp [harF]
            have hpi_eq : progIn = (do
                Memory.write (pairB + pc + pc) (C.length + 1)
                Memory.write (pairB + pc + pc + 1) a
                pure (pc + 1)) := by
              dsimp only [progIn]; rw [hbi, Bool.toNat_true, ite_eq_left rfl, ite_eq_right har]
            have hpc1 : pc + 1 ≤ p0 + 2 * C.length + 2 := by
              have : pref.length + inL.length ≤ pref'.length := by
                rw [hpref'_eq, hpair_eq, List.length_append, List.length_append]; omega
              rw [hin_eq] at this; simp at this; omega
            have htIn_eq : tIn = (Memory.spec 0).clientState t (do
                Memory.write (pairB + pc + pc) (C.length + 1)
                Memory.write (pairB + pc + pc + 1) a
                pure (pc + 1)) := by dsimp only [tIn]; rw [hpi_eq]
            rw [hin_eq, hpi_eq, htIn_eq]
            refine ⟨validHistory_write_bind (by omega) (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                  (validHistory_pure _ _ _)),
              by rw [memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, memoryCost_pure]; omega,
              by rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; rfl,
              by rw [clientState_bind_write, clientState_bind_write, clientState_pure]; exact hfr_t,
              ?_, ?_⟩
            · intro q hq
              have hq0 : q = 0 := by simp at hq; omega
              subst hq0
              rw [clientState_bind_write, clientState_bind_write, clientState_pure]
              have ha0 : pairB + 2 * pc = pairB + pc + pc := by omega
              simp only [Nat.add_zero, ha0, List.getElem_cons_zero]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                by rw [Function.update_self]⟩
            · intro addr ha
              rw [clientState_bind_write, clientState_bind_write, clientState_pure]
              dsimp only; simp only [List.length_singleton] at ha
              rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega)]
      set p1 := pc + inL.length
      set progOut : Memory.Prog ℕ :=
        if (hasExtOutB G C aF).toNat = 1 then do
          Memory.write (pairB + p1 + p1) a
          Memory.write (pairB + p1 + p1 + 1) (C.length + 2)
          if a = rLoc.val then do
            Memory.write (pairB + p1 + p1 + 2) C.length
            Memory.write (pairB + p1 + p1 + 3) (C.length + 2)
            pure (p1 + 2)
          else pure (p1 + 1)
        else pure p1
      set t1 := (Memory.spec 0).clientState tIn progOut
      have hout_spec : (Memory.spec w).ValidHistory tIn
            ((Memory.spec w).clientHistory tIn progOut) ∧
          memoryCost progOut tIn ≤ 4 ∧
          (Memory.spec 0).clientResult tIn progOut = p1 + outL.length ∧
          t1.frontier = s.frontier ∧
          PairsAt outL (pairB + 2 * p1) t1.mem ∧
          (∀ addr, addr < pairB + 2 * p1 ∨ pairB + 2 * (p1 + outL.length) ≤ addr →
            t1.mem addr = tIn.mem addr) := by
        cases hbo : hasExtOutB G C aF
        · have hout_eq : outL = [] := by dsimp only [outL]; rw [hbo]; rfl
          have hpo_eq : progOut = pure p1 := by
            dsimp only [progOut]; rw [hbo, Bool.toNat_false, ite_eq_right (by omega)]
          have ht1_eq : t1 = tIn := by dsimp only [t1]; rw [hpo_eq, clientState_pure]
          rw [hout_eq, hpo_eq, ht1_eq]
          exact ⟨validHistory_pure _ _ _, by rw [memoryCost_pure]; omega,
            by rw [clientResult_pure]; simp, hin_spec.2.2.2.1, fun _ h => by simp at h,
            fun _ _ => rfl⟩
        · by_cases har : a = rLoc.val
          · have harF : aF = rLoc := Fin.ext har
            have hout_eq : outL = [(⟨a, by omega⟩, ⟨C.length + 2, by omega⟩),
                (⟨C.length, by omega⟩, ⟨C.length + 2, by omega⟩)] := by
              dsimp only [outL]; rw [hbo]; simp [harF]
            have hpo_eq : progOut = (do
                Memory.write (pairB + p1 + p1) a
                Memory.write (pairB + p1 + p1 + 1) (C.length + 2)
                Memory.write (pairB + p1 + p1 + 2) C.length
                Memory.write (pairB + p1 + p1 + 3) (C.length + 2)
                pure (p1 + 2)) := by
              dsimp only [progOut]; rw [hbo, Bool.toNat_true, ite_eq_left rfl, ite_eq_left har]
            have hp2 : p1 + 2 ≤ p0 + 2 * C.length + 2 := by
              have : pref.length + inL.length + outL.length = pref'.length := by
                rw [hpref'_eq, hpair_eq, List.length_append, List.length_append]; omega
              rw [hout_eq] at this; simp at this; omega
            have ht1_eq : t1 = (Memory.spec 0).clientState tIn (do
                Memory.write (pairB + p1 + p1) a
                Memory.write (pairB + p1 + p1 + 1) (C.length + 2)
                Memory.write (pairB + p1 + p1 + 2) C.length
                Memory.write (pairB + p1 + p1 + 3) (C.length + 2)
                pure (p1 + 2)) := by dsimp only [t1]; rw [hpo_eq]
            rw [hout_eq, hpo_eq, ht1_eq]
            refine ⟨validHistory_write_bind (by rw [hin_spec.2.2.2.1]; omega)
                  (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; rw [hin_spec.2.2.2.1]; omega)
                  (hfit.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; rw [hin_spec.2.2.2.1]; omega)
                    (hfit.of_le (by omega))
                    (validHistory_write_bind (by dsimp only; rw [hin_spec.2.2.2.1]; omega)
                      (hfit.of_le (by omega)) (validHistory_pure _ _ _)))),
              by rw [memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, memoryCost_pure],
              by rw [clientResult_bind_write, clientResult_bind_write,
                  clientResult_bind_write, clientResult_bind_write, clientResult_pure]; rfl,
              by rw [clientState_bind_write, clientState_bind_write,
                  clientState_bind_write, clientState_bind_write, clientState_pure]
                 exact hin_spec.2.2.2.1,
              ?_, ?_⟩
            · intro q hq
              rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_pure]
              have hq2 : q = 0 ∨ q = 1 := by simp at hq; omega
              rcases hq2 with rfl | rfl
              · have ha0 : pairB + 2 * p1 = pairB + p1 + p1 := by omega
                simp only [Nat.add_zero, ha0, List.getElem_cons_zero]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_self]⟩
              · have ha0 : pairB + 2 * p1 + 1 + 1 = pairB + p1 + p1 + 2 := by omega
                simp only [ha0, List.getElem_cons_succ, List.getElem_cons_zero]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_self]⟩
            · intro addr ha
              rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_pure]
              dsimp only; simp only [List.length_cons, List.length_nil] at ha
              rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega)]
          · have harF : aF ≠ rLoc := fun h => har (congrArg Fin.val h)
            have hout_eq : outL = [(⟨a, by omega⟩, ⟨C.length + 2, by omega⟩)] := by
              dsimp only [outL]; rw [hbo]; simp [harF]
            have hpo_eq : progOut = (do
                Memory.write (pairB + p1 + p1) a
                Memory.write (pairB + p1 + p1 + 1) (C.length + 2)
                pure (p1 + 1)) := by
              dsimp only [progOut]; rw [hbo, Bool.toNat_true, ite_eq_left rfl, ite_eq_right har]
            have hp1 : p1 + 1 ≤ p0 + 2 * C.length + 2 := by
              have : pref.length + inL.length + outL.length = pref'.length := by
                rw [hpref'_eq, hpair_eq, List.length_append, List.length_append]; omega
              rw [hout_eq] at this; simp at this; omega
            have ht1_eq : t1 = (Memory.spec 0).clientState tIn (do
                Memory.write (pairB + p1 + p1) a
                Memory.write (pairB + p1 + p1 + 1) (C.length + 2)
                pure (p1 + 1)) := by dsimp only [t1]; rw [hpo_eq]
            rw [hout_eq, hpo_eq, ht1_eq]
            refine ⟨validHistory_write_bind (by rw [hin_spec.2.2.2.1]; omega)
                  (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; rw [hin_spec.2.2.2.1]; omega)
                  (hfit.of_le (by omega)) (validHistory_pure _ _ _)),
              by rw [memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, memoryCost_pure]; omega,
              by rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; rfl,
              by rw [clientState_bind_write, clientState_bind_write, clientState_pure]
                 exact hin_spec.2.2.2.1,
              ?_, ?_⟩
            · intro q hq
              have hq0 : q = 0 := by simp at hq; omega
              subst hq0
              rw [clientState_bind_write, clientState_bind_write, clientState_pure]
              have ha0 : pairB + 2 * p1 = pairB + p1 + p1 := by omega
              simp only [Nat.add_zero, ha0, List.getElem_cons_zero]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                by rw [Function.update_self]⟩
            · intro addr ha
              rw [clientState_bind_write, clientState_bind_write, clientState_pure]
              dsimp only; simp only [List.length_singleton] at ha
              rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
                Function.update_of_ne (by rcases ha with h | h <;> omega)]
      have hlen_p2 : p1 + outL.length = p0 + pref'.length := by
        rw [hpref'_eq, hpair_eq, List.length_append, List.length_append]; omega
      have hstep_res : (Memory.spec 0).clientResult t (emitSungExtStep (env, (a, pc))) =
          (a + 1, p0 + pref'.length) := by
        unfold emitSungExtStep
        rw [clientResult_bind_read, hei_t aF, clientResult_bind_read, heo_t aF]
        change (Memory.spec 0).clientResult t (progIn >>= _) = _
        rw [clientResult_bind, hin_spec.2.2.1]
        change (Memory.spec 0).clientResult tIn (progOut >>= _) = _
        rw [clientResult_bind, hout_spec.2.2.1, clientResult_pure, hlen_p2]
      have hstep_st : (Memory.spec 0).clientState t (emitSungExtStep (env, (a, pc))) = t1 := by
        unfold emitSungExtStep
        rw [clientState_bind_read, hei_t aF, clientState_bind_read, heo_t aF]
        change (Memory.spec 0).clientState t (progIn >>= _) = _
        rw [clientState_bind, hin_spec.2.2.1]
        change (Memory.spec 0).clientState tIn (progOut >>= _) = _
        rw [clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitSungExtStep (env, (a, pc)))) := by
        unfold emitSungExtStep
        refine validHistory_read_bind (by omega) ?_; rw [hei_t aF]
        refine validHistory_read_bind (by omega) ?_; rw [heo_t aF]
        change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (progIn >>= _))
        refine validHistory_bind_step hin_spec.1 ?_; rw [hin_spec.2.2.1]
        change (Memory.spec w).ValidHistory tIn
          ((Memory.spec w).clientHistory tIn (progOut >>= _))
        exact validHistory_bind_step hout_spec.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (emitSungExtStep (env, (a, pc))) t ≤ 10 := by
        unfold emitSungExtStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hei_t aF,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, heo_t aF]
        change 1 + (1 + memoryCost (progIn >>= _) t) ≤ 10
        rw [memoryCost_bind', hin_spec.2.2.1]
        change 1 + (1 + (memoryCost progIn t + memoryCost (progOut >>= _) tIn)) ≤ 10
        rw [memoryCost_bind', memoryCost_pure]
        have := hin_spec.2.1; have := hout_spec.2.1; omega
      have hstep_safe : emitSungExtSafe w (env, (a, pc)) t := by
        dsimp only [emitSungExtSafe, env]
        have hpc_le : pc ≤ p0 + 2 * C.length + 2 := by
          have : pref.length ≤ pref'.length := by rw [hpref'_eq, List.length_append]; omega
          omega
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      have ht1_out : ∀ addr, addr < pairB + 2 * pc ∨ pairB + 2 * (p0 + pref'.length) ≤ addr →
          t1.mem addr = t.mem addr := fun addr ha =>
        (hout_spec.2.2.2.2.2 addr (by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hin_spec.2.2.2.2.2 addr (by
            rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      have hei1 : ∀ b : Fin C.length, t1.mem (extInB + b.val) = (hasExtInB G C b).toNat :=
        fun b => (ht1_out _ (Or.inl (by have := b.isLt; omega))).trans (hei_t b)
      have heo1 : ∀ b : Fin C.length, t1.mem (extOutB + b.val) = (hasExtOutB G C b).toNat :=
        fun b => (ht1_out _ (Or.inl (by have := b.isLt; omega))).trans (heo_t b)
      have hpairs1 : PairsAt pref' (pairB + 2 * p0) t1.mem := by
        intro q hq
        have hq_app : q < (pref ++ (inL ++ outL)).length := by
          rw [← hpair_eq, ← hpref'_eq]; exact hq
        have hget : pref'[q]'hq = (pref ++ (inL ++ outL))[q]'hq_app := by
          simp only [hpref'_eq, hpair_eq]
        rw [hget]
        rw [List.length_append, List.length_append] at hq_app
        by_cases hq1 : q < pref.length
        · rw [List.getElem_append_left hq1,
            ht1_out _ (Or.inl (by omega)), ht1_out _ (Or.inl (by omega))]
          exact hpairs_t q hq1
        · rw [List.getElem_append_right (by omega)]
          by_cases hq2 : q - pref.length < inL.length
          · rw [List.getElem_append_left hq2,
              hout_spec.2.2.2.2.2 _ (Or.inl (by omega)),
              hout_spec.2.2.2.2.2 _ (Or.inl (by omega))]
            have h1 := hin_spec.2.2.2.2.1 (q - pref.length) hq2
            have ha0 : pairB + 2 * pc + (q - pref.length) + (q - pref.length) =
                pairB + 2 * p0 + q + q := by omega
            rw [ha0] at h1; exact h1
          · rw [List.getElem_append_right (by omega)]
            have h1 := hout_spec.2.2.2.2.1 (q - pref.length - inL.length) (by omega)
            have ha0 : pairB + 2 * p1 + (q - pref.length - inL.length) +
                (q - pref.length - inL.length) = pairB + 2 * p0 + q + q := by omega
            rw [ha0] at h1; exact h1
      have hout1 : ∀ addr, addr < pairB + 2 * p0 ∨ pairB + 2 * (p0 + pref'.length) ≤ addr →
          t1.mem addr = s.mem addr := fun addr ha =>
        (ht1_out addr (by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr h])).trans
          (hout_t addr (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      have hih := ih (a + 1) t1 (by omega) hout_spec.2.2.2.1 hei1 heo1 hpairs1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
           have hih_mc : memoryCost (iterate emitSungExtStep env rem (a + 1, p0 + pref'.length))
               t1 ≤ 10 * rem := hih.2.2.1
           change memoryCost (emitSungExtStep (env, (a, pc))) t + _ ≤ _; omega,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
  simpa using hgo C.length 0 s (Nat.zero_add _) rfl hei heo (fun _ h => by simp at h)
    (fun _ _ => rfl)

/-! ### Pass 4: Decode Sung DAG weak superbubbles to global `(C[u], C[t])` pairs -/

/-- Decode one pair from `tmpOutB[2*q .. 2*q+1]` into `outB` at cursor `outCnt`. -/
def decodeSungStep : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc)), (q, outCnt)) => do
    let u ← Memory.read (tmpOutB + q + q)
    let v ← Memory.read (tmpOutB + q + q + 1)
    if u < k then
      if v < k then
        let gu ← Memory.read (compVertsB + cStart + u)
        let gv ← Memory.read (compVertsB + cStart + v)
        Memory.write (outB + outCnt + outCnt) gu
        Memory.write (outB + outCnt + outCnt + 1) gv
        pure (q + 1, outCnt + 1)
      else if v = k then
        if u = rLoc then
          pure (q + 1, outCnt)
        else
          let gu ← Memory.read (compVertsB + cStart + u)
          let gr ← Memory.read (compVertsB + cStart + rLoc)
          Memory.write (outB + outCnt + outCnt) gu
          Memory.write (outB + outCnt + outCnt + 1) gr
          pure (q + 1, outCnt + 1)
      else
        pure (q + 1, outCnt)
    else
      pure (q + 1, outCnt)

/-- Realization precondition for `decodeSungStep`. -/
@[expose] def decodeSungSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let ((((tmpOutB, outB), (compVertsB, cStart)), (k, rLoc)), (q, outCnt)) := d
  rLoc < k ∧ Fits w (tmpOutB + 2 * q + 1) ∧ Fits w (compVertsB + cStart + k) ∧
  Fits w (outB + 2 * outCnt + 1) ∧ Fits w (q + 1) ∧ Fits w (outCnt + 1)

theorem decodeSungStep_realizes :
    Realizes .exact decodeSungStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) decodeSungSafe (fun _ _ => 0) := by
  unfold decodeSungStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨tB, oB⟩, ⟨cvB, cSt⟩⟩, ⟨k, rL⟩⟩, ⟨q, oc⟩⟩
    dsimp only [decodeSungSafe] at *
    obtain ⟨hrk, h1, h2, h3, _h4, _h5⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2.of_le (by omega) | exact h3.of_le (by omega))

/-- Standalone loop wrapper for `decodeSungStep`. -/
@[expose] def decodeSungProg :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (env, (len, outCnt0)) => iterate decodeSungStep env len (0, outCnt0)

theorem decodeSungProg_eq_iterate (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (len outCnt0 : ℕ) :
    decodeSungProg (env, (len, outCnt0)) = iterate decodeSungStep env len (0, outCnt0) := rfl

theorem decodeSungProg_realizes :
    Realizes .exact decodeSungProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe decodeSungStep decodeSungSafe w d.1 d.2.1 (0, d.2.2) s)
      (fun _ _ => 0) := by
  unfold decodeSungProg
  realize [decodeSungStep_realizes]
  rcases d with ⟨⟨⟨⟨tB, oB⟩, ⟨cvB, cSt⟩⟩, ⟨k, rL⟩⟩, ⟨len, oc0⟩⟩
  refine iterationSafe_map (step := decodeSungStep) (safe := decodeSungSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

theorem decodeSung_spec (G : Graph) {C : List (Fin G.n)} (rLoc : Fin C.length)
    {w tmpOutB outB compVertsB cStart outCnt0 : ℕ}
    (l : List (Fin (C.length + 3) × Fin (C.length + 3)))
    (hlen_l : l.length ≤ C.length + 3)
    (hd_out_t : outB + 2 * (outCnt0 + (l.filterMap (decodeSungPair G C rLoc)).length) ≤ tmpOutB)
    (hd_cv_o : compVertsB + cStart + C.length ≤ outB ∨
      outB + 2 * (outCnt0 + (l.filterMap (decodeSungPair G C rLoc)).length) ≤ compVertsB + cStart)
    (hfit : Fits w (max (max (tmpOutB + 2 * l.length + 1) (compVertsB + cStart + C.length))
      (max (outB + 2 * (outCnt0 + (l.filterMap (decodeSungPair G C rLoc)).length) + 1)
        (max G.n (C.length + 4)))))
    {s : Memory.State} (hfr_t : tmpOutB + 2 * l.length ≤ s.frontier)
    (hfr_cv : compVertsB + cStart + C.length ≤ s.frontier)
    (hfr_o : outB + 2 * (outCnt0 + (l.filterMap (decodeSungPair G C rLoc)).length) ≤ s.frontier)
    (hl : PairsAt l tmpOutB s.mem)
    (hcv : FinAt C (compVertsB + cStart) s.mem) :
    let outL := l.filterMap (decodeSungPair G C rLoc)
    let env := (((tmpOutB, outB), (compVertsB, cStart)), (C.length, rLoc.val))
    let prog := iterate decodeSungStep env l.length (0, outCnt0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe decodeSungStep decodeSungSafe w env l.length (0, outCnt0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * l.length ∧
    (Memory.spec 0).clientResult s prog = (l.length, outCnt0 + outL.length) ∧
    t.frontier = s.frontier ∧
    PairsAt outL (outB + 2 * outCnt0) t.mem ∧
    (∀ addr, addr < outB + 2 * outCnt0 ∨ outB + 2 * (outCnt0 + outL.length) ≤ addr →
      t.mem addr = s.mem addr) := by
  let f := decodeSungPair G C rLoc
  set outL := l.filterMap f
  have hgo : ∀ (rem q : ℕ) (t : Memory.State),
      (hsum : q + rem = l.length) → t.frontier = s.frontier →
      PairsAt ((l.take q).filterMap f) (outB + 2 * outCnt0) t.mem →
      (∀ addr, addr < outB + 2 * outCnt0 ∨
        outB + 2 * (outCnt0 + ((l.take q).filterMap f).length) ≤ addr → t.mem addr = s.mem addr) →
      let env := (((tmpOutB, outB), (compVertsB, cStart)), (C.length, rLoc.val))
      let pref := (l.take q).filterMap f
      let prog := iterate decodeSungStep env rem (q, outCnt0 + pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe decodeSungStep decodeSungSafe w env rem (q, outCnt0 + pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * rem ∧
      (Memory.spec 0).clientResult t prog = (l.length, outCnt0 + outL.length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt outL (outB + 2 * outCnt0) tEnd.mem ∧
      (∀ addr, addr < outB + 2 * outCnt0 ∨ outB + 2 * (outCnt0 + outL.length) ≤ addr →
        tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro q t hsum hfr_t hpairs_t hout_t
      have hq : q = l.length := by omega
      subst hq
      have htk : (l.take l.length).filterMap f = outL := by simp [outL]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, htk],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; rwa [← htk],
        fun addr ha => by unfold iterate; rw [clientState_pure]; exact hout_t addr (by rwa [htk])⟩
    | succ rem ih =>
      intro q t hsum hfr_t hpairs_t hout_t
      have hq_lt : q < l.length := by omega
      set pq := l[q]'hq_lt
      set pref := (l.take q).filterMap f
      set pref' := (l.take (q + 1)).filterMap f
      have hpref'_eq : pref' = pref ++ [pq].filterMap f := by
        rw [show pref' = (l.take (q + 1)).filterMap f from rfl,
          List.take_succ_eq_append_getElem hq_lt, List.filterMap_append]
      have hpref'_le : pref'.length ≤ outL.length := by
        have hsp : l = l.take (q + 1) ++ l.drop (q + 1) := (List.take_append_drop _ _).symm
        have h1 : outL.length = pref'.length + ((l.drop (q + 1)).filterMap f).length := by
          conv_lhs => rw [show outL = l.filterMap f from rfl, hsp, List.filterMap_append,
            List.length_append]
        omega
      have hpref_le : pref.length ≤ outL.length := by
        rw [hpref'_eq, List.length_append] at hpref'_le; omega
      have hu_mem : t.mem (tmpOutB + q + q) = pq.1.val :=
        (hout_t _ (Or.inr (by omega))).trans (hl q hq_lt).1
      have hv_mem : t.mem (tmpOutB + q + q + 1) = pq.2.val :=
        (hout_t _ (Or.inr (by omega))).trans (hl q hq_lt).2
      have hcv_t : ∀ i (hi : i < C.length), t.mem (compVertsB + cStart + i) = (C[i]'hi).val :=
        fun i hi => (hout_t _ (by
          rcases hd_cv_o with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hcv i hi)
      set oc := outCnt0 + pref.length
      set env := (((tmpOutB, outB), (compVertsB, cStart)), (C.length, rLoc.val))
      have hsafe1 : decodeSungSafe w (env, (q, oc)) t :=
        ⟨rLoc.isLt, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      by_cases hu : pq.1.val < C.length
      · by_cases hv : pq.2.val < C.length
        · set gu := C[pq.1.val]'hu
          set gv := C[pq.2.val]'hv
          have hfm : [pq].filterMap f = [(gu, gv)] := by
            simp [f, decodeSungPair_eq, hu, hv, gu, gv]
          have hpref'_len : pref'.length = pref.length + 1 := by
            rw [hpref'_eq, hfm, List.length_append, List.length_singleton]
          set t1 : Memory.State :=
            ⟨Function.update (Function.update t.mem (outB + oc + oc) gu.val)
              (outB + oc + oc + 1) gv.val, t.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t (decodeSungStep (env, (q, oc))) =
              (q + 1, outCnt0 + pref'.length) := by
            unfold decodeSungStep
            rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
              ite_eq_left hu, ite_eq_left hv, clientResult_bind_read, hcv_t _ hu,
              clientResult_bind_read, hcv_t _ hv, clientResult_bind_write,
              clientResult_bind_write, clientResult_pure]
            congr 1; omega
          have hst1 : (Memory.spec 0).clientState t (decodeSungStep (env, (q, oc))) = t1 := by
            unfold decodeSungStep
            rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
              ite_eq_left hu, ite_eq_left hv, clientState_bind_read, hcv_t _ hu,
              clientState_bind_read, hcv_t _ hv, clientState_bind_write,
              clientState_bind_write, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (decodeSungStep (env, (q, oc)))) := by
            unfold decodeSungStep
            refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
            refine validHistory_read_bind (by omega) ?_; rw [hv_mem, ite_eq_left hu, ite_eq_left hv]
            refine validHistory_read_bind (by omega) ?_; rw [hcv_t _ hu]
            refine validHistory_read_bind (by omega) ?_; rw [hcv_t _ hv]
            exact validHistory_write_bind (by omega) (hfit.of_le (by have := gu.isLt; omega))
              (validHistory_write_bind (by dsimp only; omega)
                (hfit.of_le (by have := gv.isLt; omega)) (validHistory_pure _ _ _))
          have hmc1 : memoryCost (decodeSungStep (env, (q, oc))) t = 6 := by
            unfold decodeSungStep
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
              ite_eq_left hu, ite_eq_left hv,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_t _ hu,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcv_t _ hv,
              memoryCost_bind', memoryCost_write, clientState_write,
              memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
          have ht1_out : ∀ addr, addr ≠ outB + oc + oc → addr ≠ outB + oc + oc + 1 →
              t1.mem addr = t.mem addr := fun addr h1 h2 => by
            dsimp only [t1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
          have hp1 : PairsAt pref' (outB + 2 * outCnt0) t1.mem := by
            intro i hi
            have hi' : i < (pref ++ [(gu, gv)]).length := by rw [← hfm, ← hpref'_eq]; exact hi
            have hget : pref'[i]'hi = (pref ++ [(gu, gv)])[i]'hi' := by simp only [hpref'_eq, hfm]
            rw [hget]; rw [List.length_append, List.length_singleton] at hi'
            by_cases hil : i < pref.length
            · rw [List.getElem_append_left hil,
                ht1_out _ (by omega) (by omega), ht1_out _ (by omega) (by omega)]
              exact hpairs_t i hil
            · have hieq : i = pref.length := by omega
              subst hieq; rw [List.getElem_append_right le_rfl]
              have ha0 : outB + 2 * outCnt0 + pref.length + pref.length = outB + oc + oc := by omega
              simp only [Nat.sub_self, List.getElem_cons_zero, ha0, t1]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                by rw [Function.update_self]⟩
          have hih := ih (q + 1) t1 (by omega) hfr_t hp1 (fun addr ha => by
            change addr < outB + 2 * outCnt0 ∨ outB + 2 * (outCnt0 + pref'.length) ≤ addr at ha
            exact (ht1_out addr (by rcases ha with h | h <;> omega)
              (by rcases ha with h | h <;> omega)).trans
              (hout_t addr (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])))
          refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
            validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
            by unfold iterate; rw [memoryCost_bind', hres1, hst1]
               change memoryCost (decodeSungStep (env, (q, oc))) t + _ ≤ _
               have hih_mc : memoryCost (iterate decodeSungStep env rem
                   (q + 1, outCnt0 + pref'.length)) t1 ≤ 6 * rem := hih.2.2.1
               rw [hmc1]; omega,
            by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
            by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
        · by_cases hvk : pq.2.val = C.length
          · by_cases hur : pq.1.val = rLoc.val
            · have hfm : [pq].filterMap f = [] := by simp [f, decodeSungPair_eq, hvk, hur]
              have hpeq : pref' = pref := by rw [hpref'_eq, hfm, List.append_nil]
              have hres1 : (Memory.spec 0).clientResult t (decodeSungStep (env, (q, oc))) =
                  (q + 1, outCnt0 + pref'.length) := by
                unfold decodeSungStep
                rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_left hur,
                  clientResult_pure, hpeq]
              have hst1 : (Memory.spec 0).clientState t (decodeSungStep (env, (q, oc))) = t := by
                unfold decodeSungStep
                rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_left hur,
                  clientState_pure]
              have hvh1 : (Memory.spec w).ValidHistory t
                  ((Memory.spec w).clientHistory t (decodeSungStep (env, (q, oc)))) := by
                unfold decodeSungStep
                refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hv_mem, ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_left hur]
                exact validHistory_pure _ _ _
              have hmc1 : memoryCost (decodeSungStep (env, (q, oc))) t = 2 := by
                unfold decodeSungStep
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
                  memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_left hur,
                  memoryCost_pure]
              have hih := ih (q + 1) t (by omega) hfr_t
                (by change PairsAt pref' _ _; rw [hpeq]; exact hpairs_t)
                (fun addr ha => hout_t addr (by
                  change addr < _ ∨ outB + 2 * (outCnt0 + pref'.length) ≤ addr at ha
                  rw [hpeq] at ha; exact ha))
              refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
                validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
                by unfold iterate; rw [memoryCost_bind', hres1, hst1]
                   change memoryCost (decodeSungStep (env, (q, oc))) t + _ ≤ _
                   have hih_mc : memoryCost (iterate decodeSungStep env rem
                       (q + 1, outCnt0 + pref'.length)) t ≤ 6 * rem := hih.2.2.1
                   rw [hmc1]; omega,
                by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
            · set gu := C[pq.1.val]'hu
              set gr := C[rLoc]
              have hfm : [pq].filterMap f = [(gu, gr)] := by
                simp [f, decodeSungPair_eq, hu, hvk, hur, gu, gr]
              have hpref'_len : pref'.length = pref.length + 1 := by
                rw [hpref'_eq, hfm, List.length_append, List.length_singleton]
              set t1 : Memory.State :=
                ⟨Function.update (Function.update t.mem (outB + oc + oc) gu.val)
                  (outB + oc + oc + 1) gr.val, t.frontier⟩
              have hres1 : (Memory.spec 0).clientResult t (decodeSungStep (env, (q, oc))) =
                  (q + 1, outCnt0 + pref'.length) := by
                unfold decodeSungStep
                rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_right hur,
                  clientResult_bind_read, hcv_t _ hu, clientResult_bind_read, hcv_t _ rLoc.isLt,
                  clientResult_bind_write, clientResult_bind_write, clientResult_pure]
                congr 1; omega
              have hst1 : (Memory.spec 0).clientState t (decodeSungStep (env, (q, oc))) = t1 := by
                unfold decodeSungStep
                rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_right hur,
                  clientState_bind_read, hcv_t _ hu, clientState_bind_read, hcv_t _ rLoc.isLt,
                  clientState_bind_write, clientState_bind_write, clientState_pure]
                rfl
              have hvh1 : (Memory.spec w).ValidHistory t
                  ((Memory.spec w).clientHistory t (decodeSungStep (env, (q, oc)))) := by
                unfold decodeSungStep
                refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
                refine validHistory_read_bind (by omega) ?_
                rw [hv_mem, ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_right hur]
                refine validHistory_read_bind (by omega) ?_; rw [hcv_t _ hu]
                refine validHistory_read_bind (by have := rLoc.isLt; omega) ?_
                rw [hcv_t _ rLoc.isLt]
                exact validHistory_write_bind (by omega) (hfit.of_le (by have := gu.isLt; omega))
                  (validHistory_write_bind (by dsimp only; omega)
                    (hfit.of_le (by have := gr.isLt; omega)) (validHistory_pure _ _ _))
              have hmc1 : memoryCost (decodeSungStep (env, (q, oc))) t = 6 := by
                unfold decodeSungStep
                rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
                  memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
                  ite_eq_left hu, ite_eq_right hv, ite_eq_left hvk, ite_eq_right hur,
                  memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
                  hcv_t _ hu, memoryCost_bind', memoryCost_read, clientResult_read,
                  clientState_read, hcv_t _ rLoc.isLt,
                  memoryCost_bind', memoryCost_write, clientState_write,
                  memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
              have ht1_out : ∀ addr, addr ≠ outB + oc + oc → addr ≠ outB + oc + oc + 1 →
                  t1.mem addr = t.mem addr := fun addr h1 h2 => by
                dsimp only [t1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
              have hp1 : PairsAt pref' (outB + 2 * outCnt0) t1.mem := by
                intro i hi
                have hi' : i < (pref ++ [(gu, gr)]).length := by
                  rw [← hfm, ← hpref'_eq]; exact hi
                have hget : pref'[i]'hi = (pref ++ [(gu, gr)])[i]'hi' := by
                  simp only [hpref'_eq, hfm]
                rw [hget]; rw [List.length_append, List.length_singleton] at hi'
                by_cases hil : i < pref.length
                · rw [List.getElem_append_left hil,
                    ht1_out _ (by omega) (by omega), ht1_out _ (by omega) (by omega)]
                  exact hpairs_t i hil
                · have hieq : i = pref.length := by omega
                  subst hieq; rw [List.getElem_append_right le_rfl]
                  have ha0 : outB + 2 * outCnt0 + pref.length + pref.length = outB + oc + oc := by
                    omega
                  simp only [Nat.sub_self, List.getElem_cons_zero, ha0, t1]
                  exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                    by rw [Function.update_self]⟩
              have hih := ih (q + 1) t1 (by omega) hfr_t hp1 (fun addr ha => by
                change addr < outB + 2 * outCnt0 ∨ outB + 2 * (outCnt0 + pref'.length) ≤ addr at ha
                exact (ht1_out addr (by rcases ha with h | h <;> omega)
                  (by rcases ha with h | h <;> omega)).trans
                  (hout_t addr (by
                    rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])))
              refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
                validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
                by unfold iterate; rw [memoryCost_bind', hres1, hst1]
                   change memoryCost (decodeSungStep (env, (q, oc))) t + _ ≤ _
                   have hih_mc : memoryCost (iterate decodeSungStep env rem
                       (q + 1, outCnt0 + pref'.length)) t1 ≤ 6 * rem := hih.2.2.1
                   rw [hmc1]; omega,
                by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
                by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
          · have hfm : [pq].filterMap f = [] := by simp [f, decodeSungPair_eq, hu, hv, hvk]
            have hpeq : pref' = pref := by rw [hpref'_eq, hfm, List.append_nil]
            have hres1 : (Memory.spec 0).clientResult t (decodeSungStep (env, (q, oc))) =
                (q + 1, outCnt0 + pref'.length) := by
              unfold decodeSungStep
              rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
                ite_eq_left hu, ite_eq_right hv, ite_eq_right hvk, clientResult_pure, hpeq]
            have hst1 : (Memory.spec 0).clientState t (decodeSungStep (env, (q, oc))) = t := by
              unfold decodeSungStep
              rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
                ite_eq_left hu, ite_eq_right hv, ite_eq_right hvk, clientState_pure]
            have hvh1 : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (decodeSungStep (env, (q, oc)))) := by
              unfold decodeSungStep
              refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
              refine validHistory_read_bind (by omega) ?_
              rw [hv_mem, ite_eq_left hu, ite_eq_right hv, ite_eq_right hvk]
              exact validHistory_pure _ _ _
            have hmc1 : memoryCost (decodeSungStep (env, (q, oc))) t = 2 := by
              unfold decodeSungStep
              rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
                memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
                ite_eq_left hu, ite_eq_right hv, ite_eq_right hvk, memoryCost_pure]
            have hih := ih (q + 1) t (by omega) hfr_t
              (by change PairsAt pref' _ _; rw [hpeq]; exact hpairs_t)
              (fun addr ha => hout_t addr (by
                change addr < _ ∨ outB + 2 * (outCnt0 + pref'.length) ≤ addr at ha
                rw [hpeq] at ha; exact ha))
            refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
              validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
              by unfold iterate; rw [memoryCost_bind', hres1, hst1]
                 change memoryCost (decodeSungStep (env, (q, oc))) t + _ ≤ _
                 have hih_mc : memoryCost (iterate decodeSungStep env rem
                     (q + 1, outCnt0 + pref'.length)) t ≤ 6 * rem := hih.2.2.1
                 rw [hmc1]; omega,
              by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
              by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
              by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
              by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
      · have hfm : [pq].filterMap f = [] := by simp [f, decodeSungPair_eq, hu]
        have hpeq : pref' = pref := by rw [hpref'_eq, hfm, List.append_nil]
        have hres1 : (Memory.spec 0).clientResult t (decodeSungStep (env, (q, oc))) =
            (q + 1, outCnt0 + pref'.length) := by
          unfold decodeSungStep
          rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
            ite_eq_right hu, clientResult_pure, hpeq]
        have hst1 : (Memory.spec 0).clientState t (decodeSungStep (env, (q, oc))) = t := by
          unfold decodeSungStep
          rw [clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
            ite_eq_right hu, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (decodeSungStep (env, (q, oc)))) := by
          unfold decodeSungStep
          refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
          refine validHistory_read_bind (by omega) ?_; rw [hv_mem, ite_eq_right hu]
          exact validHistory_pure _ _ _
        have hmc1 : memoryCost (decodeSungStep (env, (q, oc))) t = 2 := by
          unfold decodeSungStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
            ite_eq_right hu, memoryCost_pure]
        have hih := ih (q + 1) t (by omega) hfr_t
          (by change PairsAt pref' _ _; rw [hpeq]; exact hpairs_t)
          (fun addr ha => hout_t addr (by
            change addr < _ ∨ outB + 2 * (outCnt0 + pref'.length) ≤ addr at ha
            rw [hpeq] at ha; exact ha))
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             change memoryCost (decodeSungStep (env, (q, oc))) t + _ ≤ _
             have hih_mc : memoryCost (iterate decodeSungStep env rem
                 (q + 1, outCnt0 + pref'.length)) t ≤ 6 * rem := hih.2.2.1
             rw [hmc1]; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  simpa using hgo l.length 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h) (fun _ _ => rfl)


end Papers.arxiv_2605_13074
