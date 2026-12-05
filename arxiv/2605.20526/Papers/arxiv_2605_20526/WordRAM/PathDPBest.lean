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

public import Papers.arxiv_2605_20526.WordRAM.PathDP
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Phase 4 Word-RAM dynamic programming: best-sink selection, reconstruction, and `dpProg`

Completes Phase 4 of Algorithm 1 (`Fast-Path-Broadcast`) from Sections 4.5–4.6 of Kleitos
Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`):
minimum-cost sink selection (`dpBestSinkProg`), predecessor-pointer broadcast reconstruction
(`dpReconstructProg`), and the assembled `dpProg`, with semantic step lemmas, `Basis.exact`
realization, `O(s^3)` memory-operation bound, and width-`w` history validity.

## Main definitions

* `dpBestSinkProg`: selects the minimum-cost sink state across all valid slots.
* `dpReconstructProg`: writes the broadcast powers into `[c.outBase, c.outBase + c.s)`.
* `dpProg`: full Phase 4 `Memory.Prog`.

## Main results

* `dpProg_realizesBounded`: `Basis.exact` realization with `O(s^2)` local work.
* `memoryCost_dpProg_le`: `O(s^3)` amortized memory-operation bound (`≤ 23 s^3 + 14 s^2 + 3 s`).
* `validHistory_dpProg`: width-`w` history validity for all of Phase 4.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section Phase4BestPrograms

/-- Update `(bestCost, bestIdx)` against sink candidate slot `(v, p, o)`. -/
@[expose] def dpBestSlot
    (d : (PathCtx × ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2.1
  let o := d.1.2.2.2
  let bc := d.2.1
  let bi := d.2.2
  let rsz ← Memory.read (c.compSzBase + (v * c.s + p) * 2 + (1 - o))
  if rsz = 0 then
    let dv ← Memory.read (c.dpDistBase + (v * c.s + p) * 2 + o)
    if dv < bc then
      pure (dv, (v * c.s + p) * 2 + o)
    else
      pure (bc, bi)
  else
    pure (bc, bi)

/-- Check both orientations `o = 0, 1` for `(v, p)` in best-sink selection. State is
`(p, bestCost, bestIdx)`. -/
@[expose] def dpBestPStep
    (d : (PathCtx × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let c := d.1.1
  let v := d.1.2
  let p := d.2.1
  let bc := d.2.2.1
  let bi := d.2.2.2
  let kap ← Memory.read (c.kappaBase + v * c.s + p)
  if kap ≤ 2 then
    let b1 ← dpBestSlot ((c, v, p, 0), (bc, bi))
    let b2 ← dpBestSlot ((c, v, p, 1), b1)
    pure (p + 1, b2.1, b2.2)
  else
    pure (p + 1, bc, bi)

/-- Scan all radii `p = 1, ..., rho` for center `v` in best-sink selection. State is
`(v, bestCost, bestIdx)`. -/
@[expose] def dpBestVStep
    (d : (PathCtx × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let c := d.1.1
  let rho := d.1.2
  let v := d.2.1
  let bc := d.2.2.1
  let bi := d.2.2.2
  let res ← iterate dpBestPStep (c, v) rho (1, bc, bi)
  pure (v + 1, res.2.1, res.2.2)

/-- Select a minimum-cost sink state across all valid slots, returning `(bestCost, bestIdx)`. -/
@[expose] def dpBestSinkProg (d : PathCtx × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1
  let rho := d.2
  let res ← iterate dpBestVStep (c, rho) c.s (0, c.s * c.s + 1, 2 * (c.s * c.s))
  pure (res.2.1, res.2.2)

/-- One predecessor-pointer reconstruction step: if `cur < 2 s^2`, decode `(v, p)` from `cur`,
write `out[v] := p`, and advance to `dpPred[cur]`. -/
@[expose] def dpReconStep (d : PathCtx × ℕ) : Memory.Prog ℕ := do
  let c := d.1
  let cur := d.2
  if cur < 2 * (c.s * c.s) then
    let vp := cur / 2
    let v := vp / c.s
    let p := vp % c.s
    Memory.write (c.outBase + v) p
    Memory.read (c.dpPredBase + cur)
  else
    pure cur

/-- Reconstruct the broadcast into `[c.outBase, c.outBase + c.s)` from sink index `bestIdx`. -/
@[expose] def dpReconstructProg (d : PathCtx × ℕ) : Memory.Prog Unit := do
  let c := d.1
  let bestIdx := d.2
  fillRangeProg ((c.outBase, 0), c.s)
  let _ ← iterate dpReconStep c c.s bestIdx
  pure ()

/-- **Phase 4 (`dpProg`)**: run source seeding, topological DP relaxation, minimum-cost sink
selection, and predecessor-pointer reconstruction, returning `bestCost`. -/
@[expose] def dpProg (d : PathCtx × ℕ) : Memory.Prog ℕ := do
  let c := d.1
  let rho := d.2
  dpInitProg (c, rho)
  dpRelaxProg (c, rho)
  let best ← dpBestSinkProg (c, rho)
  dpReconstructProg (c, best.2)
  pure best.1

end Phase4BestPrograms

section Phase4BestStepLemmas

theorem dpBestSlot_eval (c : PathCtx) (v p o bc bi : ℕ) (s : Memory.State) :
    let rsz := s.mem (c.compSzBase + (v * c.s + p) * 2 + (1 - o))
    let dv := s.mem (c.dpDistBase + (v * c.s + p) * 2 + o)
    (Memory.spec 0).clientResult s (dpBestSlot ((c, v, p, o), (bc, bi))) =
      (if rsz = 0 ∧ dv < bc then (dv, (v * c.s + p) * 2 + o) else (bc, bi)) ∧
    (Memory.spec 0).clientState s (dpBestSlot ((c, v, p, o), (bc, bi))) = s := by
  unfold dpBestSlot; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  by_cases h0 : s.mem (c.compSzBase + (v * c.s + p) * 2 + (1 - o)) = 0
  · simp only [h0, true_and, ↓reduceIte]
    rw [clientResult_bind_read, clientState_bind_read]
    split_ifs <;> rw [clientResult_pure, clientState_pure] <;> exact ⟨rfl, rfl⟩
  · simp only [h0, false_and, ↓reduceIte]
    rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

theorem dpBestPStep_state (c : PathCtx) (v p bc bi : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (dpBestPStep ((c, v), (p, bc, bi)))).1 = p + 1 ∧
    (Memory.spec 0).clientState s (dpBestPStep ((c, v), (p, bc, bi))) = s := by
  unfold dpBestPStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientResult_bind, clientState_bind, (dpBestSlot_eval c v p 0 bc bi s).2,
      clientResult_bind, clientState_bind, (dpBestSlot_eval c v p 1 _ _ s).2,
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem dpBestPStep_result (c : PathCtx) (v p bc bi : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpBestPStep ((c, v), (p, bc, bi))) =
      if s.mem (c.kappaBase + v * c.s + p) ≤ 2 then
        let b1 := (Memory.spec 0).clientResult s (dpBestSlot ((c, v, p, 0), (bc, bi)))
        let b2 := (Memory.spec 0).clientResult s (dpBestSlot ((c, v, p, 1), b1))
        (p + 1, b2.1, b2.2)
      else (p + 1, bc, bi) := by
  unfold dpBestPStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind, (dpBestSlot_eval c v p 0 bc bi s).2,
      clientResult_bind, clientResult_pure]
  · rw [clientResult_pure]

theorem dpBestVStep_state (c : PathCtx) (rho v bc bi : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (dpBestVStep ((c, rho), (v, bc, bi)))).1 = v + 1 ∧
    (Memory.spec 0).clientState s (dpBestVStep ((c, rho), (v, bc, bi))) = s := by
  have hloop := iterate_invariant_of dpBestPStep (c, v)
    (fun _ (_ : ℕ × ℕ × ℕ) t => t = s)
    (fun _ q t ht => by rw [(dpBestPStep_state c v q.1 q.2.1 q.2.2 t).2, ht])
    (n := rho) (a := (1, bc, bi)) (s := s) rfl
  unfold dpBestVStep; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, hloop⟩

theorem dpBestVStep_result (c : PathCtx) (rho v bc bi : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (iterate dpBestPStep (c, v) rho (1, bc, bi))
    (Memory.spec 0).clientResult s (dpBestVStep ((c, rho), (v, bc, bi))) =
      (v + 1, res.2.1, res.2.2) := by
  unfold dpBestVStep; dsimp only
  rw [clientResult_bind, clientResult_pure]

theorem dpBestSinkProg_eval (c : PathCtx) (rho : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s
      (iterate dpBestVStep (c, rho) c.s (0, c.s * c.s + 1, 2 * (c.s * c.s)))
    (Memory.spec 0).clientResult s (dpBestSinkProg (c, rho)) = (res.2.1, res.2.2) ∧
    (Memory.spec 0).clientState s (dpBestSinkProg (c, rho)) =
      (Memory.spec 0).clientState s
        (iterate dpBestVStep (c, rho) c.s (0, c.s * c.s + 1, 2 * (c.s * c.s))) := by
  unfold dpBestSinkProg; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem dpReconStep_eval (c : PathCtx) (cur : ℕ) (s : Memory.State) :
    if cur < 2 * (c.s * c.s) then
      let vp := cur / 2
      let v := vp / c.s
      let p := vp % c.s
      (Memory.spec 0).clientResult s (dpReconStep (c, cur)) =
        (Function.update s.mem (c.outBase + v) p) (c.dpPredBase + cur) ∧
      (Memory.spec 0).clientState s (dpReconStep (c, cur)) =
        ⟨Function.update s.mem (c.outBase + v) p, s.frontier⟩
    else
      (Memory.spec 0).clientResult s (dpReconStep (c, cur)) = cur ∧
      (Memory.spec 0).clientState s (dpReconStep (c, cur)) = s := by
  unfold dpReconStep; dsimp only
  split_ifs
  · rw [clientResult_bind_write, clientState_bind_write, clientResult_read, clientState_read]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]; exact ⟨rfl, rfl⟩

theorem dpReconstructProg_state (c : PathCtx) (bestIdx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpReconstructProg (c, bestIdx)) =
      (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillRangeProg ((c.outBase, 0), c.s)))
        (iterate dpReconStep c c.s bestIdx) := by
  unfold dpReconstructProg; dsimp only
  rw [clientState_bind, clientState_bind, clientState_pure]

theorem dpProg_eval (c : PathCtx) (rho : ℕ) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (dpInitProg (c, rho))
    let s2 := (Memory.spec 0).clientState s1 (dpRelaxProg (c, rho))
    let best := (Memory.spec 0).clientResult s2 (dpBestSinkProg (c, rho))
    let s3 := (Memory.spec 0).clientState s2 (dpBestSinkProg (c, rho))
    (Memory.spec 0).clientResult s (dpProg (c, rho)) = best.1 ∧
    (Memory.spec 0).clientState s (dpProg (c, rho)) =
      (Memory.spec 0).clientState s3 (dpReconstructProg (c, best.2)) := by
  unfold dpProg; dsimp only
  rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
    clientResult_pure, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_pure]
  exact ⟨rfl, rfl⟩

end Phase4BestStepLemmas

section Phase4BestRealizesBounded

private theorem dpBestSlot_realizesBounded :
    RealizesBounded .exact dpBestSlot
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2 < 2)
      (fun _ _ => 0) := by
  unfold dpBestSlot
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hp, ho⟩ := h
    first
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.compSz_lt_fr le_rfl hv hp (by omega))).trans (by omega)
       | exact (le_of_lt (PathCtx.dpDist_lt_fr le_rfl hv hp ho)).trans (by omega)
       | (have := List.mul_add_lt_sq hv hp; have := d.1.1.layout_spec; omega))

private theorem dpBestPStep_realizesBounded :
    RealizesBounded .exact dpBestPStep
      (WordEncoding.encode (α := (PathCtx × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpBestPStep
  realize [dpBestSlot_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hv, hp⟩ := h
    first
    | exact ⟨hdisj, hfit⟩
    | assumption
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.kappa_lt_fr le_rfl hv hp)).trans (by omega)
       | (have := d.1.1.layout_spec; omega))

private theorem dpBestVStep_realizesBounded :
    RealizesBounded .exact dpBestVStep
      (WordEncoding.encode (α := (PathCtx × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2.1 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpBestVStep
  realize [dpBestPStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hv⟩ := h
    first
    | (apply hfit.of_le; have := d.1.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (q : ℕ × ℕ × ℕ) _ => q.1 + rem = d.1.2 + 1) ?_ (by dsimp only; omega)
       intro rem q t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hv, by dsimp only; omega⟩, ?_⟩
       rw [(dpBestPStep_state d.1.1 d.2.1 q.1 q.2.1 q.2.2 t).1]; omega)

theorem dpBestSinkProg_realizesBounded :
    RealizesBounded .exact dpBestSinkProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s) := by
  unfold dpBestSinkProg
  realize [dpBestVStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho⟩ := h
    first
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le; have := d.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (q : ℕ × ℕ × ℕ) _ => q.1 + rem = d.1.s) ?_ (by dsimp only; omega)
       intro rem q t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, by dsimp only; omega⟩, ?_⟩
       rw [(dpBestVStep_state d.1 d.2 q.1 q.2.1 q.2.2 t).1]; omega)

private theorem dpReconStep_realizesBounded :
    RealizesBounded .exact dpReconStep (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1)
      (fun _ _ => 0) := by
  unfold dpReconStep
  realize
  all_goals
    obtain ⟨_, hfit⟩ := h
    first
    | omega
    | (intro h0; simp [h0] at hc)
    | (apply hfit.of_le; have := d.1.layout_spec; omega)
    | (apply hfit.of_le
       have := d.1.layout_spec
       have hs_pos : 0 < d.1.s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hc
       have hvp : d.2 / 2 < d.1.s * d.1.s := by omega
       have hv : d.2 / 2 / d.1.s < d.1.s := Nat.div_lt_of_lt_mul hvp
       omega)

theorem dpReconstructProg_realizesBounded :
    RealizesBounded .exact dpReconstructProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1)
      (fun d _ => d.1.s) := by
  unfold dpReconstructProg
  realize [fillRangeProg_realizesBounded, dpReconStep_realizesBounded]
  all_goals
    obtain ⟨hdisj, hfit⟩ := h
    first
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le; have := d.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun _ (_ : ℕ) _ => True) (fun _ _ _ _ => ⟨⟨hdisj, hfit⟩, trivial⟩) trivial)

/-- Phase 4 (`dpProg`) compiles to `Basis.exact` with frontier-bounded accesses and `O(s^2)` local
work. -/
theorem dpProg_realizesBounded :
    RealizesBounded .exact dpProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s * (d.1.s + 1) + 3 * d.1.s) := by
  unfold dpProg
  realize [dpInitProg_realizesBounded, dpRelaxProg_realizesBounded,
    dpBestSinkProg_realizesBounded, dpReconstructProg_realizesBounded]
  all_goals
    first
    | exact h.1
    | exact h.2
    | omega

end Phase4BestRealizesBounded

section Phase4BestCostAndValidity

private theorem memoryCost_dpBestSinkProg_le {c : PathCtx} {rho : ℕ} (hrho : rho < c.s)
    (s : Memory.State) :
    memoryCost (dpBestSinkProg (c, rho)) s ≤ 5 * (c.s * c.s) := by
  have hslot : ∀ v p o b t, memoryCost (dpBestSlot ((c, v, p, o), b)) t ≤ 2 :=
    fun _ _ _ _ _ => by
      unfold dpBestSlot; dsimp only
      refine (memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (k := 1)
          (memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le (k := 0) (memoryCost_pure _ _).le (memoryCost_pure _ _).le)
          ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  have hp : ∀ v q t, memoryCost (dpBestPStep ((c, v), q)) t ≤ 5 := fun v q t => by
    unfold dpBestPStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have h1 := hslot v q.1 0 (q.2.1, q.2.2) t
      have h2 := hslot v q.1 1
        ((Memory.spec 0).clientResult t (dpBestSlot ((c, v, q.1, 0), (q.2.1, q.2.2))))
        ((Memory.spec 0).clientState t (dpBestSlot ((c, v, q.1, 0), (q.2.1, q.2.2))))
      omega
    · rw [memoryCost_pure]; omega
  have hv : ∀ q t, memoryCost (dpBestVStep ((c, rho), q)) t ≤ 5 * c.s := fun q t => by
    unfold dpBestVStep
    exact (memoryCost_bind_le
      (memoryCost_iterate_le_of dpBestPStep 5 (c, q.1) (hp q.1) rho (1, q.2.1, q.2.2) t)
      fun _ _ => (memoryCost_pure _ _).le).trans (by nlinarith)
  unfold dpBestSinkProg; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact (memoryCost_iterate_le_of dpBestVStep (5 * c.s) (c, rho) hv c.s
    (0, c.s * c.s + 1, 2 * (c.s * c.s)) s).trans (by nlinarith)

private theorem memoryCost_dpReconstructProg_le (c : PathCtx) (bestIdx : ℕ) (s : Memory.State) :
    memoryCost (dpReconstructProg (c, bestIdx)) s ≤ 3 * c.s := by
  have hstep : ∀ cur t, memoryCost (dpReconStep (c, cur)) t ≤ 2 := fun cur t => by
    unfold dpReconStep; dsimp only
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_read]
    · rw [memoryCost_pure]; omega
  unfold dpReconstructProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
  set s0 := (Memory.spec 0).clientState s (fillRangeProg ((c.outBase, 0), c.s))
  have h1 := memoryCost_fillRangeProg_le c.outBase 0 c.s s
  have h2 := memoryCost_iterate_le_of dpReconStep 2 c hstep c.s bestIdx s0
  omega

/-- **O(s^3) memory cost of Phase 4 (`dpProg`)**: at most `23 s^3 + 14 s^2 + 3 s`. -/
theorem memoryCost_dpProg_le {c : PathCtx} {rho : ℕ} (hrho : rho < c.s) (s : Memory.State) :
    memoryCost (dpProg (c, rho)) s ≤ 23 * (c.s * c.s * c.s) + 14 * (c.s * c.s) + 3 * c.s := by
  unfold dpProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
    memoryCost_pure, Nat.add_zero]
  set s1 := (Memory.spec 0).clientState s (dpInitProg (c, rho))
  set s2 := (Memory.spec 0).clientState s1 (dpRelaxProg (c, rho))
  set s3 := (Memory.spec 0).clientState s2 (dpBestSinkProg (c, rho))
  set best := (Memory.spec 0).clientResult s2 (dpBestSinkProg (c, rho))
  have h1 := memoryCost_dpInitProg_le hrho s
  have h2 := memoryCost_dpRelaxProg_le hrho s1
  have h3 := memoryCost_dpBestSinkProg_le hrho s2
  have h4 := memoryCost_dpReconstructProg_le c best.2 s3
  omega

/-- Valid history for Phase 4 (`dpProg`) under `PathCtxFits w c` and `rho < c.s`. -/
theorem validHistory_dpProg {w rho : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c) (hrho : rho < c.s)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dpProg (c, rho))) := by
  have hlo := c.layout_spec
  have hfit_s : Fits w c.s := hfit.2.of_le (by omega)
  have hv_best : ∀ t, Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (dpBestSinkProg (c, rho))) := by
    intro t hwft hfrt
    have hvh_p : ∀ (v rem p bc bi : ℕ), v < c.s → p + rem = rho + 1 →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate dpBestPStep (c, v) rem (p, bc, bi))) := by
      intro v rem; induction rem with
      | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
      | succ r ih =>
        intro p bc bi hv hsum; have hp_lt : p < c.s := by omega
        have hst : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (dpBestPStep ((c, v), (p, bc, bi)))) := by
          have hv_bs : ∀ (o : ℕ) (ho : o < 2) (a b : ℕ),
              (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (dpBestSlot ((c, v, p, o), (a, b)))) := by
            intro o ho a b; unfold dpBestSlot; dsimp only
            refine validHistory_read_bind (c.compSz_lt_fr hfrt hv hp_lt (by omega)) ?_
            split_ifs
            · refine validHistory_read_bind (c.dpDist_lt_fr hfrt hv hp_lt ho) ?_
              split_ifs <;> exact validHistory_pure _ _ _
            · exact validHistory_pure _ _ _
          unfold dpBestPStep; dsimp only
          refine validHistory_read_bind (c.kappa_lt_fr hfrt hv hp_lt) ?_
          split_ifs
          · refine validHistory_bind_step (hv_bs 0 (by omega) bc bi) ?_
            rw [clientState_width, (dpBestSlot_eval c v p 0 bc bi t).2]
            exact validHistory_bind_step (hv_bs 1 (by omega) _ _) (validHistory_pure _ _ _)
          · exact validHistory_pure _ _ _
        refine validHistory_bind_step hst ?_
        rw [clientResult_width, clientState_width, (dpBestPStep_state c v p bc bi t).2]
        set r1 := (Memory.spec 0).clientResult t (dpBestPStep ((c, v), (p, bc, bi)))
        have h1 := (dpBestPStep_state c v p bc bi t).1
        have hprod : (r1.1, r1.2.1, r1.2.2) = r1 := by rcases r1 with ⟨_, _, _⟩; rfl
        rw [← hprod]; exact ih r1.1 r1.2.1 r1.2.2 hv (by rw [h1]; omega)
    have hvh_v : ∀ (rem v bc bi : ℕ), v + rem = c.s →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate dpBestVStep (c, rho) rem (v, bc, bi))) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _; exact validHistory_pure _ _ _
      | succ r ih =>
        intro v bc bi hsum
        have hst : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (dpBestVStep ((c, rho), (v, bc, bi)))) := by
          unfold dpBestVStep; dsimp only
          exact validHistory_bind_step (hvh_p v rho 1 bc bi (by omega) (by omega))
            (validHistory_pure _ _ _)
        refine validHistory_bind_step hst ?_
        rw [clientResult_width, clientState_width, (dpBestVStep_state c rho v bc bi t).2]
        set r1 := (Memory.spec 0).clientResult t (dpBestVStep ((c, rho), (v, bc, bi)))
        have h1 := (dpBestVStep_state c rho v bc bi t).1
        have hprod : (r1.1, r1.2.1, r1.2.2) = r1 := by rcases r1 with ⟨_, _, _⟩; rfl
        rw [← hprod]; exact ih r1.1 r1.2.1 r1.2.2 (by rw [h1]; omega)
    unfold dpBestSinkProg; dsimp only
    exact validHistory_bind_step (hvh_v c.s 0 _ _ (Nat.zero_add _)) (validHistory_pure _ _ _)
  have hv_recon : ∀ (bestIdx : ℕ) (t : Memory.State),
      Memory.WellFormed w t → c.wsBase + pathScratch c.s ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (dpReconstructProg (c, bestIdx))) := by
    intro bestIdx t hwft hfrt
    unfold dpReconstructProg; dsimp only
    have hv_fill := validHistory_fillRangeProg (base := c.outBase) (val := 0) (len := c.s)
      hwft (by rw [PathCtx.outBase_add_s]; exact hfrt) (fits_zero w)
    refine validHistory_bind_step hv_fill ?_
    rw [clientState_width]
    set t0 := (Memory.spec 0).clientState t (fillRangeProg ((c.outBase, 0), c.s))
    have hfr0 : c.wsBase + pathScratch c.s ≤ t0.frontier :=
      hfrt.trans (Memory.frontier_le_clientState (w := 0) _ _)
    have hvh_rec : ∀ (rem cur : ℕ) (u : Memory.State),
        Memory.WellFormed w u → c.wsBase + pathScratch c.s ≤ u.frontier →
        (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (iterate dpReconStep c rem cur)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _; exact validHistory_pure _ _ _
      | succ r ih =>
        intro cur u hwfu hfru
        have hst : (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (dpReconStep (c, cur))) := by
          unfold dpReconStep; dsimp only
          split_ifs with hlt
          · have hs_pos : 0 < c.s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
            have hvp : cur / 2 < c.s * c.s := by omega
            have hv : cur / 2 / c.s < c.s := Nat.div_lt_of_lt_mul hvp
            have hp : cur / 2 % c.s < c.s := Nat.mod_lt _ hs_pos
            have hpred_lt : c.dpPredBase + cur < u.frontier := by omega
            exact validHistory_write_bind (c.out_lt_fr hfru hv)
              (hfit_s.of_le (by omega)) (validHistory_read hpred_lt)
          · exact validHistory_pure _ _ _
        refine validHistory_bind_step hst ?_
        rw [clientResult_width, clientState_width]
        exact ih _ _ (wellFormed_clientState hwfu hst)
          (hfru.trans (Memory.frontier_le_clientState (w := 0) _ _))
    exact validHistory_bind_step
      (hvh_rec c.s bestIdx t0 (wellFormed_clientState hwft hv_fill) hfr0)
      (validHistory_pure _ _ _)
  unfold dpProg; dsimp only
  have hv1 := validHistory_dpInitProg hwf hfit hrho hfr
  refine validHistory_bind_step hv1 ?_; rw [clientState_width]
  set s1 := (Memory.spec 0).clientState s (dpInitProg (c, rho))
  have hw1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
  have hfr1 : c.wsBase + pathScratch c.s ≤ s1.frontier :=
    hfr.trans (Memory.frontier_le_clientState (w := 0) _ _)
  have hv2 := validHistory_dpRelaxProg hw1 hfit hrho hfr1
  refine validHistory_bind_step hv2 ?_; rw [clientState_width]
  set s2 := (Memory.spec 0).clientState s1 (dpRelaxProg (c, rho))
  have hw2 : Memory.WellFormed w s2 := wellFormed_clientState hw1 hv2
  have hfr2 : c.wsBase + pathScratch c.s ≤ s2.frontier :=
    hfr1.trans (Memory.frontier_le_clientState (w := 0) _ _)
  have hv3 := hv_best s2 hw2 hfr2
  refine validHistory_bind_step hv3 ?_; rw [clientResult_width, clientState_width]
  set s3 := (Memory.spec 0).clientState s2 (dpBestSinkProg (c, rho))
  have hw3 : Memory.WellFormed w s3 := wellFormed_clientState hw2 hv3
  have hfr3 : c.wsBase + pathScratch c.s ≤ s3.frontier :=
    hfr2.trans (Memory.frontier_le_clientState (w := 0) _ _)
  exact validHistory_bind_step (hv_recon _ s3 hw3 hfr3) (validHistory_pure _ _ _)

end Phase4BestCostAndValidity

end Papers.arxiv_2605_20526
