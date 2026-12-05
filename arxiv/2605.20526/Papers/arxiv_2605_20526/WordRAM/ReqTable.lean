module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2605_20526.WordRAM.ComponentsSpec
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Word-RAM requirement table (Phase 3) and `OrientedState` bridge

Implements and verifies Phase 3 (`reqProg`, Section 4.5 of `arXiv:2605.20526`) in `O(s^3)`
time and `O(s^3)` space, and proves the exact bijection between valid `PathCtx` table slots
and `OrientedState H` / `stateDigraph H` arcs.

## Main definitions

* `reqProg`: Phase 3 requirement-value table builder (`Req(v, p, b, w)`).
* `HoldsCompAndReq`, `IsValidSlot`, `decodeSlot`: bridge to `OrientedState H`.

## Main results

* `reqProg_realizesBounded`, `memoryCost_reqProg_le`, `validHistory_reqProg`, `reqProg_spec`.
* `exists_slot_decodeSlot_eq`, `decodeSlot_properties`, `decodeSlot_adj_iff`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Section 3: Phase 3 (`reqProg`) — Requirement Table `Req(v, p, b, w)` -/

section ReqProg

/-- Innermost `w`-loop step for `reqProg`: update `req[v, p, b, w] := max(..., dist[w, z])`. -/
private def reqUpdateW (d : (PathCtx × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2.1
  let b := d.1.2.2.2.1
  let z := d.1.2.2.2.2
  let w := d.2
  let dwz ← Memory.read (c.distBase + w * c.s + z)
  let cur ← Memory.read (c.reqBase + ((v * c.s + p) * 2 + b) * c.s + w)
  if cur < dwz then
    Memory.write (c.reqBase + ((v * c.s + p) * 2 + b) * c.s + w) dwz
  else
    pure ()
  pure (w + 1)

/-- `z`-loop step for `reqProg` (fixed center `v` and radius upper bound `ρ`): if
`2 ≤ dist[v, z] ≤ ρ + 1`, `kappa[v, d - 1] ≤ 2`, and `compLbl[v, d - 1, z] ∈ {1, 2}`, relax
`req[v, d - 1, lbl - 1, w]` for all `w < s`. -/
private def reqInnerZ (d : (PathCtx × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2.1
  let v := d.1.2.2
  let z := d.2
  let dvz ← Memory.read (c.distBase + v * c.s + z)
  if 2 ≤ dvz ∧ dvz ≤ rho + 1 then
    let p := dvz - 1
    let kap ← Memory.read (c.kappaBase + v * c.s + p)
    if kap ≤ 2 then
      let lbl ← Memory.read (c.compLblBase + (v * c.s + p) * c.s + z)
      if 1 ≤ lbl ∧ lbl ≤ 2 then
        let _ ← iterate reqUpdateW (c, v, p, lbl - 1, z) c.s 0
        pure (z + 1)
      else
        pure (z + 1)
    else
      pure (z + 1)
  else
    pure (z + 1)

/-- Outer `v`-loop step for `reqProg`. -/
private def reqOuterV (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate reqInnerZ (d.1.1, d.1.2, d.2) d.1.1.s 0
  pure (d.2 + 1)

/-- **Phase 3 (`reqProg`)**: populate `Req(v, p, b, w)` at `c.reqBase` for all `v, w < c.s`,
`1 ≤ p ≤ ρ`, `b < 2` in `O(s^3)` time and `O(s^3)` space. -/
def reqProg (d : PathCtx × ℕ) : Memory.Prog Unit := do
  let c := d.1
  fillRangeProg ((c.reqBase, 0), 2 * (c.s * c.s * c.s))
  let _ ← iterate reqOuterV d c.s 0
  pure ()

private theorem reqUpdateW_eval (c : PathCtx) (v p b z w : ℕ) (s : Memory.State) :
    let addr := c.reqBase + ((v * c.s + p) * 2 + b) * c.s + w
    let dwz := s.mem (c.distBase + w * c.s + z)
    (Memory.spec 0).clientResult s (reqUpdateW ((c, v, p, b, z), w)) = w + 1 ∧
      (Memory.spec 0).clientState s (reqUpdateW ((c, v, p, b, z), w)) =
        if s.mem addr < dwz then ⟨Function.update s.mem addr dwz, s.frontier⟩ else s := by
  unfold reqUpdateW; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read, clientState_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

private theorem reqUpdateW_realizesBounded :
    RealizesBounded .exact reqUpdateW
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2.1 < 2 ∧ d.1.2.2.2.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold reqUpdateW
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hp, hb, hz, hw⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (PathCtx.dist_lt_fr (c := d.1.1) le_rfl hw hz)).trans (by omega)
    | exact (le_of_lt (PathCtx.req_lt_fr (c := d.1.1) le_rfl hv hp hb hw)).trans (by omega)
    | (have := List.mul_add_lt_sq hv hp; have := d.1.1.layout_spec; omega)

private theorem reqInnerZ_realizesBounded :
    RealizesBounded .exact reqInnerZ (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold reqInnerZ
  realize [reqUpdateW_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hv, hz⟩ := h
    first
    | omega
    | (apply hfit.of_le; exact (le_of_lt (PathCtx.dist_lt_fr le_rfl hv hz)).trans (by omega))
    | (apply hfit.of_le
       exact (le_of_lt (PathCtx.kappa_lt_fr le_rfl hv (by omega))).trans (by omega))
    | (apply hfit.of_le
       exact (le_of_lt (PathCtx.compLbl_lt_fr le_rfl hv (by omega) hz)).trans (by omega))
    | (apply hfit.of_le
       have hvs : d.1.2.2 * d.1.1.s ≤ d.1.1.s * d.1.1.s := Nat.mul_le_mul_right _ (le_of_lt hv)
       have := d.1.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (wIdx : ℕ) _ => wIdx + rem = d.1.1.s) ?_ (Nat.zero_add _)
       intro rem wIdx t hsum
       dsimp only
       refine ⟨⟨by omega, by omega, ⟨hdisj, hfit⟩, hv, by omega, by omega, hz, by omega⟩, ?_⟩
       rw [(reqUpdateW_eval d.1.1 d.1.2.2 _ _ d.2 wIdx t).1]; omega)

private theorem reqOuterV_realizesBounded :
    RealizesBounded .exact reqOuterV (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold reqOuterV
  realize [reqInnerZ_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (z : ℕ) _ => z + rem = d.1.1.s) ?_ (Nat.zero_add _)
    intro rem z t hsum
    refine ⟨⟨h.1, h.2.1, h.2.2, by dsimp only; omega⟩, ?_⟩
    have hres : (Memory.spec 0).clientResult t (reqInnerZ ((d.1.1, d.1.2, d.2), z)) = z + 1 := by
      unfold reqInnerZ; dsimp only; rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read]; split_ifs
        · rw [clientResult_bind_read]; split_ifs
          · rw [clientResult_bind, clientResult_pure]
          · rw [clientResult_pure]
        · rw [clientResult_pure]
      · rw [clientResult_pure]
    rw [hres]; omega
  · obtain ⟨⟨_, hfit⟩, _, hv⟩ := h
    apply hfit.of_le; have := d.1.1.layout_spec; omega

/-- `reqProg` compiles to `Basis.exact` with frontier-bounded accesses and `O(s)` local work. -/
theorem reqProg_realizesBounded :
    RealizesBounded .exact reqProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s) := by
  unfold reqProg
  realize [fillRangeProg_realizesBounded, reqOuterV_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho⟩ := h
    first
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le
       have := d.1.layout_spec
       omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (v : ℕ) _ => v + rem = d.1.s) ?_ (Nat.zero_add _)
       intro rem v t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, by dsimp only; omega⟩, ?_⟩
       have hres : (Memory.spec 0).clientResult t (reqOuterV (d, v)) = v + 1 := by
         unfold reqOuterV; rw [clientResult_bind, clientResult_pure]
       rw [hres]; omega)

/-- **O(s^3) memory cost of Phase 3 (`reqProg`)**: at most `5 * s^3 + 3 * s^2`. -/
theorem memoryCost_reqProg_le (c : PathCtx) (rho : ℕ) (s : Memory.State) :
    memoryCost (reqProg (c, rho)) s ≤ 5 * (c.s * c.s * c.s) + 3 * (c.s * c.s) := by
  have hw : ∀ (v p b z w : ℕ) t, memoryCost (reqUpdateW ((c, v, p, b, z), w)) t ≤ 3 :=
    fun _ _ _ _ _ _ => by
      unfold reqUpdateW
      exact (memoryCost_read_bind_le fun _ _ =>
        memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (k := 1)
          (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
          ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  have hz : ∀ (v z : ℕ) t, memoryCost (reqInnerZ ((c, rho, v), z)) t ≤ 3 * c.s + 3 :=
    fun v z t => by
      unfold reqInnerZ; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
            have h1 := memoryCost_iterate_le_of reqUpdateW 3
              (c, v, t.mem (c.distBase + v * c.s + z) - 1,
                t.mem (c.compLblBase +
                  (v * c.s + (t.mem (c.distBase + v * c.s + z) - 1)) * c.s + z) - 1, z)
              (hw _ _ _ _) c.s 0 t
            omega
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
  have hv : ∀ (v : ℕ) t, memoryCost (reqOuterV ((c, rho), v)) t ≤ 3 * (c.s * c.s) + 3 * c.s :=
    fun v t => by
      unfold reqOuterV
      exact (memoryCost_bind_le (memoryCost_iterate_le_of reqInnerZ (3 * c.s + 3) (c, rho, v)
        (hz v) c.s 0 t) fun _ _ => (memoryCost_pure _ _).le).trans (by nlinarith)
  unfold reqProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
  have h1 := memoryCost_fillRangeProg_le c.reqBase 0 (2 * (c.s * c.s * c.s)) s
  have h2 := memoryCost_iterate_le_of reqOuterV (3 * (c.s * c.s) + 3 * c.s) (c, rho) hv c.s 0
    ((Memory.spec 0).clientState s (fillRangeProg ((c.reqBase, 0), 2 * (c.s * c.s * c.s))))
  nlinarith

/-- Valid history for `reqProg`. -/
theorem validHistory_reqProg {w rho : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hrho : rho < c.s)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (reqProg (c, rho))) := by
  have hvhW : ∀ (v p b z : ℕ) (t : Memory.State), v < c.s → p < c.s → b < 2 → z < c.s →
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate reqUpdateW (c, v, p, b, z) c.s 0)) := by
    intro v p b z t hv hp hb hz hwft hfrt
    refine validHistory_iterate_nat
      (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
      c.s 0 (fun wIdx hwIdx u hu => ⟨?_, ?_⟩) ⟨hwft, hfrt⟩
    · unfold reqUpdateW; dsimp only
      refine validHistory_read_bind (c.dist_lt_fr hu.2 (by omega) hz) ?_
      refine validHistory_read_bind (c.req_lt_fr hu.2 hv hp hb (by omega)) ?_
      split_ifs
      · exact validHistory_write_bind (c.req_lt_fr hu.2 hv hp hb (by omega)) (hu.1.2 _)
          (validHistory_pure _ _ _)
      · exact validHistory_pure _ _ _
    · exact (reqUpdateW_eval c v p b z wIdx u).1
  unfold reqProg; dsimp only
  have hvfill := validHistory_fillRangeProg (base := c.reqBase) (val := 0)
    (len := 2 * (c.s * c.s * c.s)) hwf (by have := c.layout_spec; omega)
    (fits_zero w)
  refine validHistory_bind_step hvfill ?_
  rw [clientState_width]
  have hsp := fillRangeProg_spec c.reqBase 0 (2 * (c.s * c.s * c.s)) s
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + pathScratch c.s ≤ t.frontier)
      c.s 0 (fun v hv t ht => ⟨?_, ?_⟩)
      ⟨wellFormed_clientState hwf hvfill, by rw [hsp.1]; exact hfr⟩)
    (validHistory_pure _ _ _)
  · unfold reqOuterV; dsimp only
    refine validHistory_bind_step
      (validHistory_iterate_nat
        (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
        c.s 0 (fun z hz u hu => ⟨?_, ?_⟩) ht)
      (validHistory_pure _ _ _)
    · unfold reqInnerZ; dsimp only
      refine validHistory_read_bind (c.dist_lt_fr hu.2 (by omega) (by omega)) ?_
      split_ifs with hd
      · refine validHistory_read_bind (c.kappa_lt_fr hu.2 (by omega) (by omega)) ?_
        split_ifs
        · refine validHistory_read_bind
            (c.compLbl_lt_fr hu.2 (by omega) (by omega) (by omega)) ?_
          split_ifs with hl
          · exact validHistory_bind_step
              (hvhW v _ _ z u (by omega) (by omega) (by omega) (by omega) hu.1 hu.2)
              (validHistory_pure _ _ _)
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · unfold reqInnerZ; dsimp only; rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read]; split_ifs
        · rw [clientResult_bind_read]; split_ifs
          · rw [clientResult_bind, clientResult_pure]
          · rw [clientResult_pure]
        · rw [clientResult_pure]
      · rw [clientResult_pure]
  · unfold reqOuterV; rw [clientResult_bind, clientResult_pure]

/-- Exact specification of `reqProg`: for every `v, w : Fin c.s`, `1 ≤ p ≤ rho`, `b < 2` with
`kappa[v, p] ≤ 2`, `req[v, p, b, w]` equals `reqValue H v p C_{v,p,b} w` where
`C_{v,p,b} = { u : Fin c.s | compLbl[v, p, u] = b + 1 }`, preserving all cells outside
`[c.reqBase, c.dpDistBase)` and the frontier. -/
theorem reqProg_spec {c : PathCtx} {rho : ℕ} (H : SimpleGraph (Fin c.s)) (hH : H.Connected)
    (hrho : rho < c.s) {s : Memory.State}
    (hdist : ∀ u v : Fin c.s, s.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v) :
    let s' := (Memory.spec 0).clientState s (reqProg (c, rho))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.reqBase ∨ c.dpDistBase ≤ a) → s'.mem a = s.mem a) ∧
      ∀ (v w : Fin c.s) (p : ℕ), 1 ≤ p → p ≤ rho →
        s.mem (c.kappaBase + v.1 * c.s + p) ≤ 2 →
        ∀ b < 2,
          s'.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) =
            reqValue H v p
              {u : Fin c.s | s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1} w := by
  -- Helper: `reqUpdateW` loop updates `(v, p, b, w)` to `max(cur, H.dist w z)` for all `w`.
  have hW_spec : ∀ (v : Fin c.s) (p b : ℕ) (z : Fin c.s) (t : Memory.State),
      p < c.s → b < 2 →
      (∀ a x : Fin c.s, t.mem (c.distBase + a.1 * c.s + x.1) = H.dist a x) →
      let t' := (Memory.spec 0).clientState t (iterate reqUpdateW (c, v.1, p, b, z.1) c.s 0)
      t'.frontier = t.frontier ∧
        (∀ w : Fin c.s, t'.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) =
          max (t.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1)) (H.dist w z)) ∧
        (∀ a, (a < c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s ∨
               c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + c.s ≤ a) →
          t'.mem a = t.mem a) := by
    intro v p b z t hp hb hdt
    have hinv := iterate_invariant_of reqUpdateW (c, v.1, p, b, z.1)
      (fun rem (wIdx : ℕ) m => wIdx + rem = c.s ∧ m.frontier = t.frontier ∧
        (∀ w : Fin c.s, w.1 < wIdx →
          m.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) =
            max (t.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1)) (H.dist w z)) ∧
        (∀ a, (a < c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s ∨
               c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + wIdx ≤ a) →
          m.mem a = t.mem a))
      (fun rem wIdx m ⟨hsum, hfr, hdone, hframe⟩ => by
        have hw : wIdx < c.s := by omega
        let wf : Fin c.s := ⟨wIdx, hw⟩
        obtain ⟨hres, hst⟩ := reqUpdateW_eval c v.1 p b z.1 wIdx m
        have hdm : m.mem (c.distBase + wIdx * c.s + z.1) = H.dist wf z := by
          have hlt := List.mul_add_lt_sq hw z.2
          rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
          exact hdt wf z
        have hcur : m.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + wIdx) =
            t.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + wIdx) :=
          hframe _ (Or.inr (by omega))
        rw [hres, hst, hdm, hcur]
        split_ifs with hlt
        · dsimp only
          refine ⟨by omega, hfr, fun w hw' => ?_, fun a ha => ?_⟩
          · rcases eq_or_ne w.1 wIdx with heq | hne
            · have hwf' : w = wf := Fin.ext heq; rw [hwf', Function.update_self]
              exact (max_eq_right (Nat.le_of_lt hlt)).symm
            · rw [Function.update_of_ne (by omega)]; exact hdone w (by omega)
          · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
        · refine ⟨by omega, hfr, fun w hw' => ?_, fun a ha => hframe a (by omega)⟩
          rcases eq_or_ne w.1 wIdx with heq | hne
          · have hwf' : w = wf := Fin.ext heq; rw [hwf', hcur]
            exact (max_eq_left (Nat.le_of_not_lt hlt)).symm
          · exact hdone w (by omega))
      (n := c.s) (a := 0) (s := t)
      ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    exact ⟨hinv.2.1, fun w => hinv.2.2.1 w (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩
  -- Initial zero-fill of `req`.
  have hfill := fillRangeProg_spec c.reqBase 0 (2 * (c.s * c.s * c.s)) s
  set s0 := (Memory.spec 0).clientState s (fillRangeProg ((c.reqBase, 0), 2 * (c.s * c.s * c.s)))
  -- Helper: `reqValue` prefix up to `z < k` for a given `v`.
  let prefixReq (v : Fin c.s) (p b k : ℕ) (w : Fin c.s) : ℕ :=
    (Finset.univ.filter fun z : Fin c.s =>
      z.1 < k ∧ H.dist v z = p + 1 ∧
      s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z.1) = b + 1).sup (fun z => H.dist w z)
  have hZ_loop : ∀ (v : Fin c.s) (t : Memory.State),
      (∀ a, (a < c.reqBase ∨ c.dpDistBase ≤ a) → t.mem a = s.mem a) →
      (∀ p < c.s, ∀ b < 2, ∀ w : Fin c.s,
        t.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) = 0) →
      let t' := (Memory.spec 0).clientState t (iterate reqInnerZ (c, rho, v.1) c.s 0)
      t'.frontier = t.frontier ∧
        (∀ a, (a < c.reqBase ∨ c.dpDistBase ≤ a) → t'.mem a = s.mem a) ∧
        (∀ (v' : Fin c.s) (p' b' : ℕ) (w : Fin c.s), v' ≠ v → p' < c.s → b' < 2 →
          t'.mem (c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1) =
            t.mem (c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1)) ∧
        (∀ p, 1 ≤ p → p ≤ rho → s.mem (c.kappaBase + v.1 * c.s + p) ≤ 2 →
          ∀ b < 2, ∀ w : Fin c.s,
            t'.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) =
              prefixReq v p b c.s w) := by
    intro v t hframe_t hzero_t
    have hinvZ := iterate_invariant_of reqInnerZ (c, rho, v.1)
      (fun rem (z : ℕ) m => z + rem = c.s ∧ m.frontier = t.frontier ∧
        (∀ a, (a < c.reqBase ∨ c.dpDistBase ≤ a) → m.mem a = s.mem a) ∧
        (∀ (v' : Fin c.s) (p' b' : ℕ) (w : Fin c.s), v' ≠ v → p' < c.s → b' < 2 →
          m.mem (c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1) =
            t.mem (c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1)) ∧
        (∀ p, 1 ≤ p → p ≤ rho → s.mem (c.kappaBase + v.1 * c.s + p) ≤ 2 →
          ∀ b < 2, ∀ w : Fin c.s,
            m.mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) = prefixReq v p b z w))
      (fun rem z m ⟨hsum, hfr, hframe, hother, hpref⟩ => by
        have hz : z < c.s := by omega
        let zf : Fin c.s := ⟨z, hz⟩
        have hdm : ∀ a x : Fin c.s, m.mem (c.distBase + a.1 * c.s + x.1) = H.dist a x :=
          fun a x => by
            have hlt := List.mul_add_lt_sq a.2 x.2
            rw [hframe _ (Or.inl (by have := c.layout_spec; omega))]
            exact hdist a x
        have hkap_m : ∀ p' < c.s, m.mem (c.kappaBase + v.1 * c.s + p') =
            s.mem (c.kappaBase + v.1 * c.s + p') := fun p' hp' => by
          have hlt := List.mul_add_lt_sq v.2 hp'
          exact hframe _ (Or.inl (by have := c.layout_spec; omega))
        have hlbl_m : ∀ p' < c.s, m.mem (c.compLblBase + (v.1 * c.s + p') * c.s + z) =
            s.mem (c.compLblBase + (v.1 * c.s + p') * c.s + z) := fun p' hp' => by
          have h1 := List.mul_add_lt_sq v.2 hp'
          have h2 := Nat.mul_le_mul_right c.s h1
          rw [Nat.succ_mul] at h2
          exact hframe _ (Or.inl (by have := c.layout_spec; omega))
        have hpref_step : ∀ (p b : ℕ) (w : Fin c.s),
            prefixReq v p b (z + 1) w =
              if H.dist v zf = p + 1 ∧
                  s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z) = b + 1
              then max (prefixReq v p b z w) (H.dist w zf) else prefixReq v p b z w := by
          intro p b w
          unfold prefixReq
          split_ifs with hcond
          · have hS : (Finset.univ.filter fun x : Fin c.s =>
                x.1 < z + 1 ∧ H.dist v x = p + 1 ∧
                s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = b + 1) =
                insert zf (Finset.univ.filter fun x : Fin c.s =>
                  x.1 < z ∧ H.dist v x = p + 1 ∧
                  s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = b + 1) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hxz : x.1 = z
              · have : x = zf := Fin.ext hxz; subst this; simp [zf, hcond]
              · have hne : x ≠ zf := fun h => hxz (congrArg Fin.val h)
                simp only [hne, false_or]; exact and_congr_left fun _ => by omega
            rw [hS, Finset.sup_insert, max_comm]
          · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxz : x.1 = z
            · have : x = zf := Fin.ext hxz; subst this; simp [zf, hcond]
            · exact and_congr_left fun _ => by omega
        unfold reqInnerZ; dsimp only
        rw [clientResult_bind_read, clientState_bind_read, hdm v zf]
        by_cases hd : 2 ≤ H.dist v zf ∧ H.dist v zf ≤ rho + 1
        · simp only [hd, and_self, ↓reduceIte]
          set p0 := H.dist v zf - 1
          have hp0_lt : p0 < c.s := by omega
          rw [clientResult_bind_read, clientState_bind_read, hkap_m p0 hp0_lt]
          by_cases hkap : s.mem (c.kappaBase + v.1 * c.s + p0) ≤ 2
          · simp only [hkap, ↓reduceIte]
            rw [clientResult_bind_read, clientState_bind_read, hlbl_m p0 hp0_lt]
            by_cases hlb : 1 ≤ s.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + z) ∧
                s.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + z) ≤ 2
            · simp only [hlb, and_self, ↓reduceIte]
              set b0 := s.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + z) - 1
              have hb0_lt : b0 < 2 := by omega
              rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
              have hW := hW_spec v p0 b0 zf m hp0_lt hb0_lt hdm
              have hblock_in :
                  c.reqBase + ((v.1 * c.s + p0) * 2 + b0) * c.s + c.s ≤ c.dpDistBase := by
                have h1 := List.mul_add_lt_sq v.2 hp0_lt
                have h2 : (v.1 * c.s + p0) * 2 + b0 + 1 ≤ 2 * (c.s * c.s) := by omega
                have h3 := Nat.mul_le_mul_right c.s h2
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h3
                have := c.layout_spec; omega
              have hslot_out : ∀ (v' : Fin c.s) (p' b' : ℕ) (w : Fin c.s),
                  p' < c.s → b' < 2 → (v' ≠ v ∨ p' ≠ p0 ∨ b' ≠ b0) →
                  c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1 <
                    c.reqBase + ((v.1 * c.s + p0) * 2 + b0) * c.s ∨
                  c.reqBase + ((v.1 * c.s + p0) * 2 + b0) * c.s + c.s ≤
                    c.reqBase + ((v'.1 * c.s + p') * 2 + b') * c.s + w.1 := by
                intro v' p' b' w hp' hb' hne
                have hidx_ne : (v'.1 * c.s + p') * 2 + b' ≠ (v.1 * c.s + p0) * 2 + b0 := by
                  intro h
                  have h1 : v'.1 * c.s + p' = v.1 * c.s + p0 := by omega
                  have hb_eq : b' = b0 := by omega
                  have hv_eq : v'.1 = v.1 := by
                    have hd' := congrArg (· / c.s) h1
                    rw [mul_comm v'.1 c.s, mul_comm v.1 c.s, Nat.mul_add_div (by omega),
                      Nat.div_eq_of_lt hp', Nat.mul_add_div (by omega),
                      Nat.div_eq_of_lt hp0_lt] at hd'
                    omega
                  have hp_eq : p' = p0 := by rw [hv_eq] at h1; omega
                  rcases hne with h1' | h2' | h3'
                  · exact h1' (Fin.ext hv_eq)
                  · exact h2' hp_eq
                  · exact h3' hb_eq
                rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
                · left
                  have := Nat.mul_le_mul_right c.s hlt
                  rw [Nat.succ_mul] at this; omega
                · right
                  have := Nat.mul_le_mul_right c.s hgt
                  rw [Nat.succ_mul] at this; omega
              refine ⟨by omega, hW.1.trans hfr, fun a ha => ?_, fun v' p' b' w hv' hp' hb' => ?_,
                fun p hp1 hp2 hkp b hb w => ?_⟩
              · rw [hW.2.2 a (by
                  rcases ha with h1 | h2
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega))]
                exact hframe a ha
              · rw [hW.2.2 _ (hslot_out v' p' b' w hp' hb' (Or.inl hv'))]
                exact hother v' p' b' w hv' hp' hb'
              · rw [hpref_step p b w]
                by_cases hmatch : p = p0 ∧ b = b0
                · rcases hmatch with ⟨rfl, rfl⟩
                  have hc : H.dist v zf = p0 + 1 ∧
                      s.mem (c.compLblBase + (v.1 * c.s + p0) * c.s + z) = b0 + 1 :=
                    ⟨by omega, by omega⟩
                  rw [hW.2.1 w, hpref p0 hp1 hp2 hkp b0 hb w]
                  simp only [hc, and_self, ↓reduceIte]
                · have hne : v ≠ v ∨ p ≠ p0 ∨ b ≠ b0 := by
                    by_cases hp' : p = p0
                    · exact Or.inr (Or.inr fun hb' => hmatch ⟨hp', hb'⟩)
                    · exact Or.inr (Or.inl hp')
                  have hnc : ¬(H.dist v zf = p + 1 ∧
                      s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z) = b + 1) := by
                    intro ⟨h1, h2⟩
                    have hp_eq : p = p0 := by omega
                    subst hp_eq
                    exact hmatch ⟨rfl, by omega⟩
                  rw [hW.2.2 _ (hslot_out v p b w (by omega) hb hne),
                    hpref p hp1 hp2 hkp b hb w]
                  simp only [hnc, ↓reduceIte]
            · simp only [hlb, ↓reduceIte, clientResult_pure]
              refine ⟨by omega, hfr, hframe, hother, fun p hp1 hp2 hkp b hb w => ?_⟩
              have hnc : ¬(H.dist v zf = p + 1 ∧
                  s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z) = b + 1) := by
                intro ⟨h1, h2⟩; have : p = p0 := by omega
                subst this; omega
              rw [hpref_step p b w]
              simp only [hnc, ↓reduceIte]
              exact hpref p hp1 hp2 hkp b hb w
          · simp only [hkap, ↓reduceIte, clientResult_pure]
            refine ⟨by omega, hfr, hframe, hother, fun p hp1 hp2 hkp b hb w => ?_⟩
            have hnc : ¬(H.dist v zf = p + 1 ∧
                s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z) = b + 1) := by
              intro ⟨h1, _⟩; have : p = p0 := by omega
              subst this; omega
            rw [hpref_step p b w]
            simp only [hnc, ↓reduceIte]
            exact hpref p hp1 hp2 hkp b hb w
        · simp only [hd, ↓reduceIte, clientResult_pure]
          refine ⟨by omega, hfr, hframe, hother, fun p hp1 hp2 hkp b hb w => ?_⟩
          have hnc : ¬(H.dist v zf = p + 1 ∧
              s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + z) = b + 1) := by
            intro ⟨h1, _⟩; omega
          rw [hpref_step p b w]
          simp only [hnc, ↓reduceIte]
          exact hpref p hp1 hp2 hkp b hb w)
      (n := c.s) (a := 0) (s := t)
      ⟨Nat.zero_add _, rfl, hframe_t, fun _ _ _ _ _ _ _ => rfl,
        fun p hp1 hp2 _ b hb w => by
          rw [hzero_t p (by omega) b hb w]; simp [prefixReq]⟩
    have hres_z : (Memory.spec 0).clientResult t (iterate reqInnerZ (c, rho, v.1) c.s 0) = c.s := by
      have := hinvZ.1; omega
    exact ⟨hinvZ.2.1, hinvZ.2.2.1, hinvZ.2.2.2.1,
      fun p hp1 hp2 hkp b hb w => by
        have h5 := hinvZ.2.2.2.2 p hp1 hp2 hkp b hb w
        rw [hres_z] at h5; exact h5⟩
  -- Outer `v`-loop.
  have hV_loop := iterate_invariant_of reqOuterV (c, rho)
    (fun rem (v : ℕ) m => v + rem = c.s ∧ m.frontier = s.frontier ∧
      (∀ a, (a < c.reqBase ∨ c.dpDistBase ≤ a) → m.mem a = s.mem a) ∧
      (∀ (v' : Fin c.s), v ≤ v'.1 → ∀ p < c.s, ∀ b < 2, ∀ w : Fin c.s,
        m.mem (c.reqBase + ((v'.1 * c.s + p) * 2 + b) * c.s + w.1) = 0) ∧
      (∀ (v' : Fin c.s), v'.1 < v → ∀ p, 1 ≤ p → p ≤ rho →
        s.mem (c.kappaBase + v'.1 * c.s + p) ≤ 2 →
        ∀ b < 2, ∀ w : Fin c.s,
          m.mem (c.reqBase + ((v'.1 * c.s + p) * 2 + b) * c.s + w.1) = prefixReq v' p b c.s w))
    (fun rem v m ⟨hsum, hfr, hframe, hzero, hdone⟩ => by
      have hv : v < c.s := by omega
      let vf : Fin c.s := ⟨v, hv⟩
      have hZ := hZ_loop vf m hframe (hzero vf le_rfl)
      unfold reqOuterV; dsimp only
      rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
      refine ⟨by omega, hZ.1.trans hfr, hZ.2.1, fun v' hv' p hp b hb w => ?_,
        fun v' hv' p hp1 hp2 hkp b hb w => ?_⟩
      · have hne : v' ≠ vf := fun h => by have := congrArg Fin.val h; dsimp only [vf] at this; omega
        rw [hZ.2.2.1 v' p b w hne hp hb]
        exact hzero v' (by omega) p hp b hb w
      · rcases eq_or_ne v'.1 v with heq | hne
        · have : v' = vf := Fin.ext heq; rw [this]
          exact hZ.2.2.2 p hp1 hp2 (by rw [← this]; exact hkp) b hb w
        · have hne' : v' ≠ vf := fun h => hne (congrArg Fin.val h)
          rw [hZ.2.2.1 v' p b w hne' (by omega) hb]
          exact hdone v' (by omega) p hp1 hp2 hkp b hb w)
    (n := c.s) (a := 0) (s := s0)
    ⟨Nat.zero_add _, hfill.1,
      fun a ha => hfill.2.2 a (by
        rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by have := c.layout_spec; omega)),
      fun v' _ p hp b hb w => by
        have h1 := List.mul_add_lt_sq v'.2 hp
        have h2 : (v'.1 * c.s + p) * 2 + b < 2 * (c.s * c.s) := by omega
        have h3 : ((v'.1 * c.s + p) * 2 + b) * c.s + w.1 < 2 * (c.s * c.s * c.s) := by
          have := Nat.mul_le_mul_right c.s h2
          rw [Nat.succ_mul, Nat.mul_assoc] at this; omega
        have := hfill.2.1 (((v'.1 * c.s + p) * 2 + b) * c.s + w.1) h3
        rwa [← Nat.add_assoc] at this,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  dsimp only [reqProg]
  rw [clientState_bind, clientState_bind, clientState_pure]
  refine ⟨hV_loop.2.1, hV_loop.2.2.1, fun v w p hp1 hp2 hkp b hb => ?_⟩
  rw [hV_loop.2.2.2.2 v (by omega) p hp1 hp2 hkp b hb w]
  have hle_iff : ∀ q : ℕ, prefixReq v p b c.s w ≤ q ↔
      reqValue H v p
        {u : Fin c.s | s.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1} w ≤ q := by
    intro q
    rw [← frontier_subset_closedBall_iff_reqValue_le hH]
    dsimp only [prefixReq]
    rw [Finset.sup_le_iff]
    constructor
    · intro hsub z ⟨hzN, hzC⟩
      rw [mem_closedBall_iff_dist hH]
      exact hsub z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, z.2, (mem_openNeighborhood_closedBall_iff hH).mp hzN, hzC⟩)
    · intro hsub z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact (mem_closedBall_iff_dist hH).mp
        (hsub ⟨(mem_openNeighborhood_closedBall_iff hH).mpr hz.2.1, hz.2.2⟩)
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

end ReqProg

/-! ## Section 4: `HoldsCompAndReq` Bridge to `OrientedState H` and `stateDigraph H` -/

section OrientedStateBridge

/-- Combined post-Phase-3 table invariant for a connected graph `H` on `Fin c.s` with radius
`rho = graphRadius H`: `dist`, `ecc`, `kappa`, `compLbl`, `compSz`, and `req` all hold their exact
mathematical values. -/
@[expose] def HoldsCompAndReq {c : PathCtx} (H : SimpleGraph (Fin c.s)) (rho : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  rho = graphRadius H ∧
  (∀ u v : Fin c.s, mem (c.distBase + u.1 * c.s + v.1) = H.dist u v) ∧
  (∀ v : Fin c.s, mem (c.eccBase + v.1) = graphEccent H v) ∧
  (∀ (v : Fin c.s) (p : ℕ), 1 ≤ p → p < c.s →
    let A : Finset (Fin c.s) := Finset.univ.filter fun u => p < H.dist v u
    let kap := mem (c.kappaBase + v.1 * c.s + p)
    (∃ f : Fin c.s → ℕ, CompInv H A f kap) ∧
    (kap ≤ 2 →
      (∀ u : Fin c.s, mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) ≤ 2) ∧
      (∀ u : Fin c.s, mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = 0 ↔ u ∉ A) ∧
      (∀ b < 2, mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) =
        (Finset.univ.filter fun u : Fin c.s =>
          mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1).card) ∧
      (∀ u (hu : u ∈ A) y (hy : y ∈ A),
        mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
          mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1) ↔
          (H.induce (A : Set (Fin c.s))).Reachable ⟨u, hu⟩ ⟨y, hy⟩) ∧
      (kap = 0 → mem (c.compSzBase + (v.1 * c.s + p) * 2) = 0 ∧
        mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
      (kap = 1 → 0 < mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
        mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1) = 0) ∧
      (kap = 2 → 0 < mem (c.compSzBase + (v.1 * c.s + p) * 2) ∧
        0 < mem (c.compSzBase + (v.1 * c.s + p) * 2 + 1)))) ∧
  (∀ (v w : Fin c.s) (p : ℕ), 1 ≤ p → p ≤ rho →
    mem (c.kappaBase + v.1 * c.s + p) ≤ 2 →
    ∀ b < 2,
      mem (c.reqBase + ((v.1 * c.s + p) * 2 + b) * c.s + w.1) =
        reqValue H v p
          {u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1} w)

/-- Valid DP slot `(v, p, o)` under `HoldsCompAndReq`: `1 ≤ p ≤ rho`, `o < 2`, `kappa[v, p] ≤ 2`. -/
@[expose] def IsValidSlot (c : PathCtx) (rho : ℕ) (mem : ℕ → ℕ)
    (v : Fin c.s) (p o : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ rho ∧ o < 2 ∧ mem (c.kappaBase + v.1 * c.s + p) ≤ 2

/-- Decode a valid slot `(v, p, o)` into an `OrientedState H` with
`leftSide = { u | compLbl[v, p, u] = o + 1 }` and
`rightSide = { u | compLbl[v, p, u] = (1 - o) + 1 }`. -/
def decodeSlot {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ} {mem : ℕ → ℕ}
    (hH : H.Connected) (hrho_lt : rho < c.s) (htbl : HoldsCompAndReq H rho mem)
    {v : Fin c.s} {p o : ℕ} (hval : IsValidSlot c rho mem v p o) : OrientedState H := by
  have hp_lt : p < c.s := lt_of_le_of_lt hval.2.1 hrho_lt
  obtain ⟨_, hpost⟩ := htbl.2.2.2.1 v p hval.1 hp_lt
  obtain ⟨hlbl_le, hlbl0, _, hreach, _, _, _⟩ := hpost hval.2.2.2
  let L : Set (Fin c.s) := {u | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = o + 1}
  let R : Set (Fin c.s) := {u | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = (1 - o) + 1}
  have hnotA_iff : ∀ u : Fin c.s, u ∉ (Finset.univ.filter fun x => p < H.dist v x) ↔
      u ∈ closedBall H v p := fun u => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_closedBall_iff_dist hH]; omega
  have hmemA : ∀ {u : Fin c.s} {k : ℕ}, k ≠ 0 →
      mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = k →
      u ∈ (Finset.univ.filter fun x => p < H.dist v x) := fun {u k} hk heq => by
    by_contra hna
    exact hk (heq.symm.trans ((hlbl0 u).mpr hna))
  have hconn_side : ∀ (b : ℕ), b < 2 →
      ({u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1} :
        Set (Fin c.s)).Nonempty →
      (H.induce
        {u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1}).Connected := by
    intro b hb ⟨u0, hu0⟩
    have : Nonempty {u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1} :=
      ⟨⟨u0, hu0⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxA := hmemA (by omega) x.2
    have hyA := hmemA (by omega) y.2
    have hxy : mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1.1) =
        mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1.1) := x.2.trans y.2.symm
    obtain ⟨w⟩ := (hreach x.1 hxA y.1 hyA).mp hxy
    -- Every vertex along `w` in `H[A]` is reachable from `x` in `H[A]`, hence has label `b + 1`!
    have hstay : ∀ z ∈ w.support,
        mem (c.compLblBase + (v.1 * c.s + p) * c.s + z.1.1) = b + 1 := by
      intro z hz
      have hxz : (H.induce ((Finset.univ.filter fun u => p < H.dist v u) : Set (Fin c.s))).Reachable
          ⟨x.1, hxA⟩ z := ⟨w.takeUntil z hz⟩
      have heq := (hreach x.1 hxA z.1 z.2).mpr hxz
      exact heq.symm.trans x.2
    have hlift : ∀ {p1 p2 : ((Finset.univ.filter fun u => p < H.dist v u) : Set (Fin c.s))}
        (q : (H.induce _).Walk p1 p2)
        (hp1 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + p1.1.1) = b + 1)
        (hp2 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + p2.1.1) = b + 1),
        (∀ z ∈ q.support, mem (c.compLblBase + (v.1 * c.s + p) * c.s + z.1.1) = b + 1) →
        (H.induce
          {u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1}).Reachable
          ⟨p1.1, hp1⟩ ⟨p2.1, hp2⟩ := by
      intro p1 p2 q
      induction q with
      | nil => intro hp1 hp2 _; exact Reachable.refl _
      | @cons a1 a2 a3 hadj tail ih =>
        intro hp1 hp2 hq
        have ha2 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + a2.1.1) = b + 1 :=
          hq a2 (by simp)
        have hadj' : (H.induce
            {u : Fin c.s | mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = b + 1}).Adj
            ⟨a1.1, hp1⟩ ⟨a2.1, ha2⟩ := hadj
        exact (Adj.reachable hadj').trans (ih ha2 hp2 fun z hz => hq z (by simp [hz]))
    exact hlift w x.2 y.2 hstay
  exact {
    center := v
    radius := p
    leftSide := L
    rightSide := R
    radius_pos := hval.1
    radius_le_graphRadius := by rw [← htbl.1]; exact hval.2.1
    disjoint_left_ball := Set.disjoint_left.mpr fun u hu hb => by
      have h0 := (hlbl0 u).mpr ((hnotA_iff u).mpr hb)
      have : mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = o + 1 := hu
      omega
    disjoint_right_ball := Set.disjoint_left.mpr fun u hu hb => by
      have h0 := (hlbl0 u).mpr ((hnotA_iff u).mpr hb)
      have : mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = (1 - o) + 1 := hu
      omega
    disjoint_left_right := Set.disjoint_left.mpr fun u huL huR => by
      have h1 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = o + 1 := huL
      have h2 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) = (1 - o) + 1 := huR
      have := hval.2.2.1; omega
    union_eq_compl := by
      ext u
      simp only [Set.mem_union, Set.mem_compl_iff, L, R, Set.mem_ofPred_eq, ← hnotA_iff, ← hlbl0 u]
      have hle := hlbl_le u
      have ho := hval.2.2.1
      omega
    connected_left := hconn_side o hval.2.2.1
    connected_right := hconn_side (1 - o) (by have := hval.2.2.1; omega)
    no_adj_left_right := fun x hxL y hyR hadj => by
      have hxA := hmemA (by omega) hxL
      have hyA := hmemA (by omega) hyR
      have hr : (H.induce ((Finset.univ.filter fun u => p < H.dist v u) : Set (Fin c.s))).Reachable
          ⟨x, hxA⟩ ⟨y, hyA⟩ := Adj.reachable hadj
      have heq := (hreach x hxA y hyA).mpr hr
      have h1 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + x.1) = o + 1 := hxL
      have h2 : mem (c.compLblBase + (v.1 * c.s + p) * c.s + y.1) = (1 - o) + 1 := hyR
      have := hval.2.2.1; omega }

@[simp] theorem decodeSlot_center {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem : ℕ → ℕ} (hH : H.Connected) (hrho_lt : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem) {v : Fin c.s} {p o : ℕ}
    (hval : IsValidSlot c rho mem v p o) :
    (decodeSlot hH hrho_lt htbl hval).center = v := by
  unfold decodeSlot; rfl

@[simp] theorem decodeSlot_radius {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem : ℕ → ℕ} (hH : H.Connected) (hrho_lt : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem) {v : Fin c.s} {p o : ℕ}
    (hval : IsValidSlot c rho mem v p o) :
    (decodeSlot hH hrho_lt htbl hval).radius = p := by
  unfold decodeSlot; rfl

/-- Surjectivity: every `σ : OrientedState H` is `decodeSlot` of a unique `(σ.center, σ.radius, o)`
(for `σ` non-radial, `o` is unique; for radial, `o = 0` works). -/
theorem exists_slot_decodeSlot_eq {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem : ℕ → ℕ} (hH : H.Connected) (hrho_lt : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem) (σ : OrientedState H) :
    ∃ o : ℕ, ∃ hval : IsValidSlot c rho mem σ.center σ.radius o,
      decodeSlot hH hrho_lt htbl hval = σ := by
  have hp_le : σ.radius ≤ rho := by rw [htbl.1]; exact σ.radius_le_graphRadius
  have hp_lt : σ.radius < c.s := lt_of_le_of_lt hp_le hrho_lt
  set A : Finset (Fin c.s) := Finset.univ.filter fun u => σ.radius < H.dist σ.center u
  have hA_eq : (A : Set (Fin c.s)) = (closedBall H σ.center σ.radius)ᶜ := by
    ext u; simp [A, mem_closedBall_iff_dist hH]
  obtain ⟨⟨f, hf⟩, hpost⟩ := htbl.2.2.2.1 σ.center σ.radius σ.radius_pos hp_lt
  -- Every vertex in `σ.leftSide` has the same `f`-value, and similarly for `σ.rightSide`,
  -- so `(A.image f).card ≤ 2`, giving `kappa ≤ 2`.
  have hkap_le2 : mem (c.kappaBase + σ.center.1 * c.s + σ.radius) ≤ 2 := by
    rw [hf.card_eq]
    have hconst : ∀ (S : Set (Fin c.s)), S ⊆ (A : Set (Fin c.s)) →
        (S.Nonempty → (H.induce S).Connected) →
        ∃ t : Finset ℕ, t.card ≤ 1 ∧ ∀ x ∈ S, f x ∈ t := by
      intro S hSA hconn
      by_cases hne : S.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        refine ⟨{f x0}, by simp, fun x hx => ?_⟩
        rw [Finset.mem_singleton]
        have hrS : (H.induce S).Reachable ⟨x, hx⟩ ⟨x0, hx0⟩ := (hconn ⟨x0, hx0⟩) ⟨x, hx⟩ ⟨x0, hx0⟩
        obtain ⟨w⟩ := hrS
        have hrA : (H.induce (A : Set (Fin c.s))).Reachable ⟨x, hSA hx⟩ ⟨x0, hSA hx0⟩ :=
          ⟨w.map ({ toFun := fun z => ⟨z.1, hSA z.2⟩, map_rel' := fun h => h } :
            H.induce S →g H.induce (A : Set (Fin c.s)))⟩
        exact (hf.eq_iff_reachable x (hSA hx) x0 (hSA hx0)).mpr hrA
      · exact ⟨∅, by simp, fun x hx => absurd ⟨x, hx⟩ hne⟩
    have hLA : σ.leftSide ⊆ (A : Set (Fin c.s)) := by
      rw [hA_eq, ← σ.union_eq_compl]; exact Set.subset_union_left
    have hRA : σ.rightSide ⊆ (A : Set (Fin c.s)) := by
      rw [hA_eq, ← σ.union_eq_compl]; exact Set.subset_union_right
    obtain ⟨tL, htL, hL⟩ := hconst σ.leftSide hLA σ.connected_left
    obtain ⟨tR, htR, hR⟩ := hconst σ.rightSide hRA σ.connected_right
    have hsub : A.image f ⊆ tL ∪ tR := by
      intro y hy
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
      have hxU : x ∈ σ.leftSide ∪ σ.rightSide := by
        rw [σ.union_eq_compl, ← hA_eq]; exact hxA
      rcases hxU with hxL | hxR
      · exact Finset.mem_union_left _ (hL x hxL)
      · exact Finset.mem_union_right _ (hR x hxR)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le tL tR).trans (by omega))
  obtain ⟨hlbl_le, hlbl0, hsz, hreach, h0, h1, h2⟩ := hpost hkap_le2
  -- Now determine `o ∈ {0, 1}` matching `(σ.leftSide, σ.rightSide)`.
  have hside_const : ∀ (S : Set (Fin c.s)), S ⊆ (A : Set (Fin c.s)) →
      (S.Nonempty → (H.induce S).Connected) →
      ∀ x ∈ S, ∀ y ∈ S,
        mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + x.1) =
          mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + y.1) := by
    intro S hSA hconn x hx y hy
    obtain ⟨w⟩ := (hconn ⟨x, hx⟩) ⟨x, hx⟩ ⟨y, hy⟩
    have hrA : (H.induce (A : Set (Fin c.s))).Reachable ⟨x, hSA hx⟩ ⟨y, hSA hy⟩ :=
      ⟨w.map ({ toFun := fun z => ⟨z.1, hSA z.2⟩, map_rel' := fun h => h } :
        H.induce S →g H.induce (A : Set (Fin c.s)))⟩
    exact (hreach x (hSA hx) y (hSA hy)).mpr hrA
  have hLA : σ.leftSide ⊆ (A : Set (Fin c.s)) := by
    rw [hA_eq, ← σ.union_eq_compl]; exact Set.subset_union_left
  have hRA : σ.rightSide ⊆ (A : Set (Fin c.s)) := by
    rw [hA_eq, ← σ.union_eq_compl]; exact Set.subset_union_right
  have hno_cross : ∀ x ∈ σ.leftSide, ∀ y ∈ σ.rightSide,
      mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + x.1) ≠
        mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + y.1) := by
    intro x hxL y hyR heq
    obtain ⟨w⟩ := (hreach x (hLA hxL) y (hRA hyR)).mp heq
    -- A walk in `H[A]` starting in `σ.leftSide` stays in `σ.leftSide` by `no_adj_left_right`.
    have hstay : ∀ {p q : (A : Set (Fin c.s))} (qW : (H.induce (A : Set (Fin c.s))).Walk p q),
        p.1 ∈ σ.leftSide → q.1 ∈ σ.leftSide := by
      intro p q qW
      induction qW with
      | nil => exact id
      | @cons a b d hadj tail ih =>
        intro haL
        have hbU : b.1 ∈ σ.leftSide ∪ σ.rightSide := by
          rw [σ.union_eq_compl, ← hA_eq]; exact b.2
        rcases hbU with hbL | hbR
        · exact ih hbL
        · exact absurd hadj (σ.no_adj_left_right a.1 haL b.1 hbR)
    exact Set.disjoint_left.mp σ.disjoint_left_right (hstay w hxL) hyR
  by_cases hLne : σ.leftSide.Nonempty
  · obtain ⟨x0, hx0⟩ := hLne
    have hlx0_ne0 : mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + x0.1) ≠ 0 :=
      (hlbl0 x0).not.mpr (not_not.mpr (hLA hx0))
    have hlx0_le2 := hlbl_le x0
    let o := mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + x0.1) - 1
    have hval : IsValidSlot c rho mem σ.center σ.radius o :=
      ⟨σ.radius_pos, hp_le, by omega, hkap_le2⟩
    refine ⟨o, hval, ?_⟩
    ext u
    · rfl
    · rfl
    · simp only [decodeSlot, Set.mem_ofPred_eq]
      constructor
      · intro hu_lbl
        have huA : u ∈ A := by
          by_contra hna; have := (hlbl0 u).mpr hna; omega
        have huU : u ∈ σ.leftSide ∪ σ.rightSide := by
          rw [σ.union_eq_compl, ← hA_eq]; exact huA
        rcases huU with huL | huR
        · exact huL
        · exact absurd (by omega) (hno_cross x0 hx0 u huR)
      · intro huL
        have := hside_const σ.leftSide hLA σ.connected_left u huL x0 hx0
        omega
    · simp only [decodeSlot, Set.mem_ofPred_eq]
      constructor
      · intro hu_lbl
        have huA : u ∈ A := by
          by_contra hna; have := (hlbl0 u).mpr hna; omega
        have huU : u ∈ σ.leftSide ∪ σ.rightSide := by
          rw [σ.union_eq_compl, ← hA_eq]; exact huA
        rcases huU with huL | huR
        · have := hside_const σ.leftSide hLA σ.connected_left u huL x0 hx0; omega
        · exact huR
      · intro huR
        have hu0 : mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + u.1) ≠ 0 :=
          (hlbl0 u).not.mpr (not_not.mpr (hRA huR))
        have hule := hlbl_le u
        have hne := hno_cross x0 hx0 u huR
        omega
  · rw [Set.not_nonempty_iff_eq_empty] at hLne
    by_cases hRne : σ.rightSide.Nonempty
    · obtain ⟨y0, hy0⟩ := hRne
      have hly0_ne0 : mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + y0.1) ≠ 0 :=
        (hlbl0 y0).not.mpr (not_not.mpr (hRA hy0))
      have hly0_le2 := hlbl_le y0
      let o := 2 - mem (c.compLblBase + (σ.center.1 * c.s + σ.radius) * c.s + y0.1)
      have hval : IsValidSlot c rho mem σ.center σ.radius o :=
        ⟨σ.radius_pos, hp_le, by omega, hkap_le2⟩
      refine ⟨o, hval, ?_⟩
      ext u
      · rfl
      · rfl
      · simp only [decodeSlot, Set.mem_ofPred_eq, hLne, Set.mem_empty_iff_false, iff_false]
        intro hu_lbl
        have huA : u ∈ A := by
          by_contra hna; have := (hlbl0 u).mpr hna; omega
        have huR : u ∈ σ.rightSide := by
          have : u ∈ σ.leftSide ∪ σ.rightSide := by rw [σ.union_eq_compl, ← hA_eq]; exact huA
          simpa [hLne] using this
        have := hside_const σ.rightSide hRA σ.connected_right u huR y0 hy0
        omega
      · simp only [decodeSlot, Set.mem_ofPred_eq]
        constructor
        · intro hu_lbl
          have huA : u ∈ A := by
            by_contra hna; have := (hlbl0 u).mpr hna; omega
          have : u ∈ σ.leftSide ∪ σ.rightSide := by rw [σ.union_eq_compl, ← hA_eq]; exact huA
          simpa [hLne] using this
        · intro huR
          have := hside_const σ.rightSide hRA σ.connected_right u huR y0 hy0
          omega
    · rw [Set.not_nonempty_iff_eq_empty] at hRne
      have hval : IsValidSlot c rho mem σ.center σ.radius 0 :=
        ⟨σ.radius_pos, hp_le, by omega, hkap_le2⟩
      refine ⟨0, hval, ?_⟩
      have hA_emp : ∀ u : Fin c.s, u ∉ A := fun u hu => by
        have : u ∈ σ.leftSide ∪ σ.rightSide := by rw [σ.union_eq_compl, ← hA_eq]; exact hu
        simp [hLne, hRne] at this
      ext u
      · rfl
      · rfl
      · simp only [decodeSlot, Set.mem_ofPred_eq, hLne, Set.mem_empty_iff_false, iff_false]
        rw [(hlbl0 u).mpr (hA_emp u)]; omega
      · simp only [decodeSlot, Set.mem_ofPred_eq, hRne, Set.mem_empty_iff_false, iff_false]
        rw [(hlbl0 u).mpr (hA_emp u)]; omega

/-- Exact slot-level characterization of source, sink, leftSize, and `stateDigraph` arcs from the
memory tables under `HoldsCompAndReq`. -/
theorem decodeSlot_properties {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem : ℕ → ℕ} (hH : H.Connected) (hrho_lt : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem) {v : Fin c.s} {p o : ℕ}
    (hval : IsValidSlot c rho mem v p o) :
    let σ := decodeSlot hH hrho_lt htbl hval
    (σ.IsSource ↔ mem (c.compSzBase + (v.1 * c.s + p) * 2 + o) = 0) ∧
    (σ.IsSink ↔ mem (c.compSzBase + (v.1 * c.s + p) * 2 + (1 - o)) = 0) ∧
    (Nat.card σ.leftSide = mem (c.compSzBase + (v.1 * c.s + p) * 2 + o)) := by
  classical
  have hp_lt : p < c.s := lt_of_le_of_lt hval.2.1 hrho_lt
  obtain ⟨_, hpost⟩ := htbl.2.2.2.1 v p hval.1 hp_lt
  obtain ⟨_, _, hsz, _, _, _, _⟩ := hpost hval.2.2.2
  have hcardL : Nat.card (decodeSlot hH hrho_lt htbl hval).leftSide =
      mem (c.compSzBase + (v.1 * c.s + p) * 2 + o) := by
    rw [hsz o hval.2.2.1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext u; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]; rfl
  have hcardR : Nat.card (decodeSlot hH hrho_lt htbl hval).rightSide =
      mem (c.compSzBase + (v.1 * c.s + p) * 2 + (1 - o)) := by
    rw [hsz (1 - o) (by have := hval.2.2.1; omega), Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext u; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]; rfl
  refine ⟨?_, ?_, hcardL⟩
  · rw [OrientedState.isSource_iff, ← hcardL, Set.eq_empty_iff_forall_notMem]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff, isEmpty_subtype]
  · rw [OrientedState.isSink_iff, ← hcardR, Set.eq_empty_iff_forall_notMem]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff, isEmpty_subtype]

/-- Exact arc characterization in `stateDigraph H` using the `PathCtx` tables `dist`, `kappa`,
`compLbl`, and `req` (Section 4.6 conditions (i)–(iv)). -/
theorem decodeSlot_adj_iff {c : PathCtx} {H : SimpleGraph (Fin c.s)} {rho : ℕ}
    {mem : ℕ → ℕ} (hH : H.Connected) (hrho_lt : rho < c.s)
    (htbl : HoldsCompAndReq H rho mem)
    {v : Fin c.s} {p o : ℕ} (hv : IsValidSlot c rho mem v p o)
    {w : Fin c.s} {q o' : ℕ} (hw : IsValidSlot c rho mem w q o') :
    (stateDigraph H).Adj (decodeSlot hH hrho_lt htbl hv) (decodeSlot hH hrho_lt htbl hw) ↔
      mem (c.distBase + v.1 * c.s + w.1) = p + q + 1 ∧
      mem (c.compLblBase + (v.1 * c.s + p) * c.s + w.1) = (1 - o) + 1 ∧
      mem (c.compLblBase + (w.1 * c.s + q) * c.s + v.1) = o' + 1 ∧
      mem (c.reqBase + ((v.1 * c.s + p) * 2 + (1 - o)) * c.s + w.1) ≤ q ∧
      mem (c.reqBase + ((w.1 * c.s + q) * 2 + o') * c.s + v.1) ≤ p := by
  set σ := decodeSlot hH hrho_lt htbl hv
  set τ := decodeSlot hH hrho_lt htbl hw
  have hdist_vw : mem (c.distBase + v.1 * c.s + w.1) = H.dist v w := htbl.2.1 v w
  have hreqR : mem (c.reqBase + ((v.1 * c.s + p) * 2 + (1 - o)) * c.s + w.1) =
      reqValue H v p σ.rightSide w :=
    htbl.2.2.2.2 v w p hv.1 hv.2.1 hv.2.2.2 (1 - o) (by have := hv.2.2.1; omega)
  have hreqL : mem (c.reqBase + ((w.1 * c.s + q) * 2 + o') * c.s + v.1) =
      reqValue H w q τ.leftSide v :=
    htbl.2.2.2.2 w v q hw.1 hw.2.1 hw.2.2.2 o' hw.2.2.1
  have hball_σ : σ.ball = closedBall H v p := Set.ext fun _ => σ.mem_ball_iff
  have hball_τ : τ.ball = closedBall H w q := Set.ext fun _ => τ.mem_ball_iff
  have hFR : σ.rightFrontier = openNeighborhood H (closedBall H v p) ∩ σ.rightSide :=
    Set.ext fun _ => by rw [σ.mem_rightFrontier_iff, hball_σ]; rfl
  have hFL : τ.leftFrontier = openNeighborhood H (closedBall H w q) ∩ τ.leftSide :=
    Set.ext fun _ => by rw [τ.mem_leftFrontier_iff, hball_τ]; rfl
  rw [stateDigraph_adj_iff, hdist_vw, hreqR, hreqL,
    ← frontier_subset_closedBall_iff_reqValue_le hH,
    ← frontier_subset_closedBall_iff_reqValue_le hH,
    hball_σ, hball_τ, hFR, hFL]
  have hwR : w ∈ σ.rightSide ↔ mem (c.compLblBase + (v.1 * c.s + p) * c.s + w.1) = (1 - o) + 1 :=
    Iff.rfl
  have hvL : v ∈ τ.leftSide ↔ mem (c.compLblBase + (w.1 * c.s + q) * c.s + v.1) = o' + 1 :=
    Iff.rfl
  constructor
  · rintro ⟨_, hd, ⟨hw', hv'⟩, hfR, hfL⟩
    exact ⟨hd, hwR.mp hw', hvL.mp hv', hfR, hfL⟩
  · rintro ⟨hd, hwR', hvL', hfR, hfL⟩
    have hw' : w ∈ σ.rightSide := hwR.mpr hwR'
    have hv' : v ∈ τ.leftSide := hvL.mpr hvL'
    exact ⟨⟨⟨w, hw'⟩, ⟨v, hv'⟩⟩, hd, ⟨hw', hv'⟩, hfR, hfL⟩

end OrientedStateBridge

end Papers.arxiv_2605_20526
