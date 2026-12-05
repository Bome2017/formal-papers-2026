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

public import Papers.arxiv_2605_20526.WordRAM.GeneralResidual
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`Fast-Optimal-Broadcast`): peeling loop, $O(n^5)$ cost, and history validity

Defines the ball-peeling candidate update subroutines and outer search loop `generalCoreProg`
implementing Algorithm 2 (`Fast-Optimal-Broadcast`) from Section 5 of Kleitos Papadopoulos,
*An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`), together with
semantic evaluation lemmas, `RealizesBounded .exact`, unconditional `O(n^5)` `memoryCost`, and
unconditional width-`w` `ValidHistory` proofs.

## Main definitions

* `peelEmptyProg`, `peelSingletonProg`, `peelConnectedUpdate`, `peelConnectedProg`, `peelKStep`,
  `peelXStep`, `generalCoreProg`: Word-RAM implementation of Algorithm 2's peeling search.
* `peelKWork`, `generalWork`: uniform polynomial local-work bounds.

## Main results

* `generalCoreProg_realizesBounded`: `Basis.exact` realization with `O(n^4)` local work.
* `memoryCost_generalCoreProg_le`: unconditional `O(n^5)` memory-operation bound.
* `validHistory_generalCoreProg`: unconditional width-`w` history validity.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section PeelPrograms

/-- Empty-residual (`s = 0`) candidate update: `singleBroadcast x k` of cost `k`. -/
@[expose] def peelEmptyProg (d : (GeneralCtx × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let x := d.1.2.1
  let k := d.1.2.2
  let bestCost := d.2
  if k < bestCost then
    fillRangeProg ((c.bestOutBase, 0), c.n)
    Memory.write (c.bestOutBase + x) k
    pure k
  else
    pure bestCost

/-- Singleton-residual (`s = 1`) candidate update: `peelSingletonBroadcast x y k`
of cost `k + 1`. -/
@[expose] def peelSingletonProg (d : (GeneralCtx × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let x := d.1.2.1
  let k := d.1.2.2
  let bestCost := d.2
  let y ← Memory.read c.resVertBase
  if y < c.n ∧ k + 1 < bestCost then
    fillRangeProg ((c.bestOutBase, 0), c.n)
    Memory.write (c.bestOutBase + x) k
    Memory.write (c.bestOutBase + y) 1
    pure (k + 1)
  else
    pure bestCost

/-- Connected-residual inner update after connectivity is confirmed: run `pathCoreProg`, compute
the capped candidate cost, and update `bestOut` if strictly improved. -/
@[expose] def peelConnectedUpdate (d : (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let c := d.1.1
  let x := d.1.2.1
  let k := d.1.2.2
  let s := d.2.1
  let bestCost := d.2.2
  let _ ← pathCoreProg (c.subPathCtx s)
  let sumCap ← sumCappedProg (c, s)
  let cand := k + sumCap
  if cand < bestCost then
    fillRangeProg ((c.bestOutBase, 0), c.n)
    Memory.write (c.bestOutBase + x) k
    writeCappedProg (c, s)
    pure cand
  else
    pure bestCost

/-- Connected-residual (`2 ≤ s ≤ c.n`) candidate step: build induced adjacency matrix, test
connectivity via Floyd–Warshall, and delegate connected instances to `peelConnectedUpdate`. -/
@[expose] def peelConnectedProg (d : (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let c := d.1.1
  let x := d.1.2.1
  let k := d.1.2.2
  let s := d.2.1
  let bestCost := d.2.2
  buildResAdjProg (c, s)
  floydWarshallProg (c.subPathCtx s)
  let ok ← checkConnProg (c, s)
  if ok = 1 then
    peelConnectedUpdate ((c, x, k), (s, bestCost))
  else
    pure bestCost

/-- Inner `k`-loop step of Algorithm 2 for fixed peeled center `x`. -/
@[expose] def peelKStep (d : (GeneralCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let x := d.1.2
  let k := d.2.1
  let bestCost := d.2.2
  let s ← collectResProg (c, x, k)
  let newBest ←
    if s = 0 then peelEmptyProg ((c, x, k), bestCost)
    else if s = 1 then peelSingletonProg ((c, x, k), bestCost)
    else if s ≤ c.n then peelConnectedProg ((c, x, k), (s, bestCost))
    else pure bestCost
  pure (k + 1, newBest)

/-- Outer `x`-loop step of Algorithm 2: scan `k = 1, ..., rho`. -/
@[expose] def peelXStep (d : (GeneralCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let rho := d.1.2
  let x := d.2.1
  let bestCost := d.2.2
  let res ← iterate peelKStep (c, x) rho (1, bestCost)
  pure (x + 1, res.2)

/-- Core routine of Algorithm 2 (`Fast-Optimal-Broadcast`) inside a caller-allocated
`GeneralCtx`: computes APSP and radius of `G`, initializes `bestOut` to the radial broadcast
`singleBroadcast c0 rho`, and iterates over all `(x, k) ∈ V × {1, ..., rho}`. -/
@[expose] def generalCoreProg (c : GeneralCtx) : Memory.Prog ℕ := do
  floydWarshallProg c.topPathCtx
  let radRes ← eccRadProg c.topPathCtx
  let rho := radRes.1
  let c0 := radRes.2
  if rho < c.n ∧ c0 < c.n then
    fillRangeProg ((c.bestOutBase, 0), c.n)
    Memory.write (c.bestOutBase + c0) rho
    let res ← iterate peelXStep (c, rho) c.n (0, rho)
    pure res.2
  else
    pure 0

end PeelPrograms

section PeelEval

theorem peelEmptyProg_eval_lt (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hlt : k < bestCost) :
    let t1 := (Memory.spec 0).clientState t (fillRangeProg ((c.bestOutBase, 0), c.n))
    (Memory.spec 0).clientResult t (peelEmptyProg ((c, x, k), bestCost)) = k ∧
    (Memory.spec 0).clientState t (peelEmptyProg ((c, x, k), bestCost)) =
      ⟨Function.update t1.mem (c.bestOutBase + x) k, t1.frontier⟩ := by
  dsimp only [peelEmptyProg]
  simp only [hlt, ↓reduceIte]
  rw [clientResult_bind, clientResult_bind_write, clientResult_pure,
    clientState_bind, clientState_bind_write, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelEmptyProg_eval_ge (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hge : ¬ k < bestCost) :
    (Memory.spec 0).clientResult t (peelEmptyProg ((c, x, k), bestCost)) = bestCost ∧
    (Memory.spec 0).clientState t (peelEmptyProg ((c, x, k), bestCost)) = t := by
  dsimp only [peelEmptyProg]
  simp only [hge, ↓reduceIte]
  rw [clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelSingletonProg_eval_lt (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hy : t.mem c.resVertBase < c.n) (hlt : k + 1 < bestCost) :
    let t1 := (Memory.spec 0).clientState t (fillRangeProg ((c.bestOutBase, 0), c.n))
    (Memory.spec 0).clientResult t (peelSingletonProg ((c, x, k), bestCost)) = k + 1 ∧
    (Memory.spec 0).clientState t (peelSingletonProg ((c, x, k), bestCost)) =
      ⟨Function.update (Function.update t1.mem (c.bestOutBase + x) k)
        (c.bestOutBase + t.mem c.resVertBase) 1, t1.frontier⟩ := by
  dsimp only [peelSingletonProg]
  rw [clientResult_bind_read, clientState_bind_read]
  have hcond : t.mem c.resVertBase < c.n ∧ k + 1 < bestCost := ⟨hy, hlt⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [clientResult_bind, clientResult_bind_write, clientResult_bind_write, clientResult_pure,
    clientState_bind, clientState_bind_write, clientState_bind_write, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelSingletonProg_eval_not (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hnot : ¬ (t.mem c.resVertBase < c.n ∧ k + 1 < bestCost)) :
    (Memory.spec 0).clientResult t (peelSingletonProg ((c, x, k), bestCost)) = bestCost ∧
    (Memory.spec 0).clientState t (peelSingletonProg ((c, x, k), bestCost)) = t := by
  dsimp only [peelSingletonProg]
  rw [clientResult_bind_read, clientState_bind_read]
  simp only [hnot, ↓reduceIte]
  rw [clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelConnectedUpdate_eval_lt (c : GeneralCtx) (x k s bestCost : ℕ) (t : Memory.State)
    (hlt : k + (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState t (pathCoreProg (c.subPathCtx s)))
      (sumCappedProg (c, s)) < bestCost) :
    let t1 := (Memory.spec 0).clientState t (pathCoreProg (c.subPathCtx s))
    let sumCap := (Memory.spec 0).clientResult t1 (sumCappedProg (c, s))
    let t2 := (Memory.spec 0).clientState t1 (sumCappedProg (c, s))
    let t3 := (Memory.spec 0).clientState t2 (fillRangeProg ((c.bestOutBase, 0), c.n))
    let t4 : Memory.State := ⟨Function.update t3.mem (c.bestOutBase + x) k, t3.frontier⟩
    (Memory.spec 0).clientResult t (peelConnectedUpdate ((c, x, k), (s, bestCost))) = k + sumCap ∧
    (Memory.spec 0).clientState t (peelConnectedUpdate ((c, x, k), (s, bestCost))) =
      (Memory.spec 0).clientState t4 (writeCappedProg (c, s)) := by
  dsimp only [peelConnectedUpdate]
  rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind]
  simp only [hlt, ↓reduceIte]
  rw [clientResult_bind, clientResult_bind_write, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind_write, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelConnectedUpdate_eval_ge (c : GeneralCtx) (x k s bestCost : ℕ) (t : Memory.State)
    (hge : ¬ k + (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState t (pathCoreProg (c.subPathCtx s)))
      (sumCappedProg (c, s)) < bestCost) :
    let t1 := (Memory.spec 0).clientState t (pathCoreProg (c.subPathCtx s))
    let t2 := (Memory.spec 0).clientState t1 (sumCappedProg (c, s))
    (Memory.spec 0).clientResult t (peelConnectedUpdate ((c, x, k), (s, bestCost))) = bestCost ∧
    (Memory.spec 0).clientState t (peelConnectedUpdate ((c, x, k), (s, bestCost))) = t2 := by
  dsimp only [peelConnectedUpdate]
  rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind]
  simp only [hge, ↓reduceIte]
  rw [clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelConnectedProg_eval_conn (c : GeneralCtx) (x k s bestCost : ℕ) (t : Memory.State)
    (hok : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState t (buildResAdjProg (c, s)))
        (floydWarshallProg (c.subPathCtx s)))
      (checkConnProg (c, s)) = 1) :
    let t1 := (Memory.spec 0).clientState t (buildResAdjProg (c, s))
    let t2 := (Memory.spec 0).clientState t1 (floydWarshallProg (c.subPathCtx s))
    let t3 := (Memory.spec 0).clientState t2 (checkConnProg (c, s))
    (Memory.spec 0).clientResult t (peelConnectedProg ((c, x, k), (s, bestCost))) =
      (Memory.spec 0).clientResult t3 (peelConnectedUpdate ((c, x, k), (s, bestCost))) ∧
    (Memory.spec 0).clientState t (peelConnectedProg ((c, x, k), (s, bestCost))) =
      (Memory.spec 0).clientState t3 (peelConnectedUpdate ((c, x, k), (s, bestCost))) := by
  dsimp only [peelConnectedProg]
  rw [clientResult_bind, clientResult_bind, clientResult_bind,
    clientState_bind, clientState_bind, clientState_bind]
  simp only [hok, ↓reduceIte, and_self]

theorem peelConnectedProg_eval_not_conn (c : GeneralCtx) (x k s bestCost : ℕ) (t : Memory.State)
    (hok : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState t (buildResAdjProg (c, s)))
        (floydWarshallProg (c.subPathCtx s)))
      (checkConnProg (c, s)) ≠ 1) :
    let t1 := (Memory.spec 0).clientState t (buildResAdjProg (c, s))
    let t2 := (Memory.spec 0).clientState t1 (floydWarshallProg (c.subPathCtx s))
    let t3 := (Memory.spec 0).clientState t2 (checkConnProg (c, s))
    (Memory.spec 0).clientResult t (peelConnectedProg ((c, x, k), (s, bestCost))) = bestCost ∧
    (Memory.spec 0).clientState t (peelConnectedProg ((c, x, k), (s, bestCost))) = t3 := by
  dsimp only [peelConnectedProg]
  rw [clientResult_bind, clientResult_bind, clientResult_bind,
    clientState_bind, clientState_bind, clientState_bind]
  simp only [hok, ↓reduceIte]
  rw [clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelKStep_eval_zero (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hs0 : (Memory.spec 0).clientResult t (collectResProg (c, x, k)) = 0) :
    let t0 := (Memory.spec 0).clientState t (collectResProg (c, x, k))
    (Memory.spec 0).clientResult t (peelKStep ((c, x), (k, bestCost))) =
      (k + 1, (Memory.spec 0).clientResult t0 (peelEmptyProg ((c, x, k), bestCost))) ∧
    (Memory.spec 0).clientState t (peelKStep ((c, x), (k, bestCost))) =
      (Memory.spec 0).clientState t0 (peelEmptyProg ((c, x, k), bestCost)) := by
  dsimp only [peelKStep]
  rw [clientResult_bind, clientState_bind, hs0]
  simp only [↓reduceIte]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelKStep_eval_one (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hs1 : (Memory.spec 0).clientResult t (collectResProg (c, x, k)) = 1) :
    let t0 := (Memory.spec 0).clientState t (collectResProg (c, x, k))
    (Memory.spec 0).clientResult t (peelKStep ((c, x), (k, bestCost))) =
      (k + 1, (Memory.spec 0).clientResult t0 (peelSingletonProg ((c, x, k), bestCost))) ∧
    (Memory.spec 0).clientState t (peelKStep ((c, x), (k, bestCost))) =
      (Memory.spec 0).clientState t0 (peelSingletonProg ((c, x, k), bestCost)) := by
  dsimp only [peelKStep]
  rw [clientResult_bind, clientState_bind, hs1]
  have h10 : (1 : ℕ) ≠ 0 := by omega
  simp only [h10, ↓reduceIte]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelKStep_eval_ge_two (c : GeneralCtx) (x k bestCost : ℕ) (t : Memory.State)
    (hs2 : 2 ≤ (Memory.spec 0).clientResult t (collectResProg (c, x, k)))
    (hsn : (Memory.spec 0).clientResult t (collectResProg (c, x, k)) ≤ c.n) :
    let s := (Memory.spec 0).clientResult t (collectResProg (c, x, k))
    let t0 := (Memory.spec 0).clientState t (collectResProg (c, x, k))
    (Memory.spec 0).clientResult t (peelKStep ((c, x), (k, bestCost))) =
      (k + 1, (Memory.spec 0).clientResult t0 (peelConnectedProg ((c, x, k), (s, bestCost)))) ∧
    (Memory.spec 0).clientState t (peelKStep ((c, x), (k, bestCost))) =
      (Memory.spec 0).clientState t0 (peelConnectedProg ((c, x, k), (s, bestCost))) := by
  dsimp only [peelKStep]
  rw [clientResult_bind, clientState_bind]
  have hne0 : (Memory.spec 0).clientResult t (collectResProg (c, x, k)) ≠ 0 := by omega
  have hne1 : (Memory.spec 0).clientResult t (collectResProg (c, x, k)) ≠ 1 := by omega
  simp only [hne0, hne1, hsn, ↓reduceIte]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelXStep_eval (c : GeneralCtx) (rho x bestCost : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (peelXStep ((c, rho), (x, bestCost))) =
      (x + 1, ((Memory.spec 0).clientResult t (iterate peelKStep (c, x) rho (1, bestCost))).2) ∧
    (Memory.spec 0).clientState t (peelXStep ((c, rho), (x, bestCost))) =
      (Memory.spec 0).clientState t (iterate peelKStep (c, x) rho (1, bestCost)) := by
  dsimp only [peelXStep]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem generalCoreProg_eval_ok (c : GeneralCtx) (s : Memory.State)
    (hguard :
      ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx))
        (eccRadProg c.topPathCtx)).1 < c.n ∧
      ((Memory.spec 0).clientResult
        ((Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx))
        (eccRadProg c.topPathCtx)).2 < c.n) :
    let s1 := (Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx)
    let radRes := (Memory.spec 0).clientResult s1 (eccRadProg c.topPathCtx)
    let s2 := (Memory.spec 0).clientState s1 (eccRadProg c.topPathCtx)
    let s3 := (Memory.spec 0).clientState s2 (fillRangeProg ((c.bestOutBase, 0), c.n))
    let s4 : Memory.State :=
      ⟨Function.update s3.mem (c.bestOutBase + radRes.2) radRes.1, s3.frontier⟩
    (Memory.spec 0).clientResult s (generalCoreProg c) =
      ((Memory.spec 0).clientResult s4 (iterate peelXStep (c, radRes.1) c.n (0, radRes.1))).2 ∧
    (Memory.spec 0).clientState s (generalCoreProg c) =
      (Memory.spec 0).clientState s4 (iterate peelXStep (c, radRes.1) c.n (0, radRes.1)) := by
  dsimp only [generalCoreProg]
  rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind]
  simp only [hguard, and_self, ↓reduceIte]
  rw [clientResult_bind, clientResult_bind_write, clientResult_bind, clientResult_pure,
    clientState_bind, clientState_bind_write, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem peelKStep_result_fst (c : GeneralCtx) (x k bestCost : ℕ) (st : Memory.State) :
    ((Memory.spec 0).clientResult st (peelKStep ((c, x), (k, bestCost)))).1 = k + 1 := by
  dsimp only [peelKStep]; rw [clientResult_bind]
  split_ifs <;> rw [clientResult_bind, clientResult_pure]

theorem peelXStep_result_fst (c : GeneralCtx) (rho x bestCost : ℕ) (st : Memory.State) :
    ((Memory.spec 0).clientResult st (peelXStep ((c, rho), (x, bestCost)))).1 = x + 1 :=
  congrArg Prod.fst (peelXStep_eval c rho x bestCost st).1

end PeelEval

section PeelRealization

/-- Uniform `O(n^2)` work bound for `peelConnectedProg` and `peelKStep`. -/
abbrev peelKWork (n : ℕ) : ℕ := 4 * (n * (n + 1)) + 8 * n

/-- Uniform `O(n^4)` local work bound for `generalCoreProg` and `fastOptimalBroadcastProg`. -/
abbrev generalWork (n : ℕ) : ℕ := 5 * (n + 1) ^ 4

/-- Exact formula for `generalWork n`. -/
theorem generalWork_eq (n : ℕ) : generalWork n = 5 * (n + 1) ^ 4 := rfl

theorem peelEmptyProg_realizesBounded :
    RealizesBounded .exact peelEmptyProg
      (WordEncoding.encode (α := (GeneralCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.n) (fun _ _ => 0) := by
  unfold peelEmptyProg
  realize [fillRangeProg_realizesBounded]
  all_goals
    obtain ⟨⟨_, hfit⟩, hx⟩ := h
    have hglay := d.1.1.layout_spec
    apply hfit.of_le; omega

theorem peelSingletonProg_realizesBounded :
    RealizesBounded .exact peelSingletonProg
      (WordEncoding.encode (α := (GeneralCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.n ∧ d.1.2.2 < d.1.1.n)
      (fun _ _ => 0) := by
  unfold peelSingletonProg
  realize [fillRangeProg_realizesBounded]
  all_goals
    obtain ⟨⟨_, hfit⟩, hx, hk⟩ := h
    have hglay := d.1.1.layout_spec
    apply hfit.of_le; omega

theorem peelConnectedUpdate_realizesBounded :
    RealizesBounded .exact peelConnectedUpdate
      (WordEncoding.encode (α := (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.n ∧ d.1.2.2 < d.1.1.n ∧
        d.2.1 ≤ d.1.1.n)
      (fun d _ => 3 * (d.1.1.n * (d.1.1.n + 1)) + 6 * d.1.1.n) := by
  unfold peelConnectedUpdate
  realize [pathCoreProg_realizesBounded, sumCappedProg_realizesBounded,
    fillRangeProg_realizesBounded, writeCappedProg_realizesBounded]
  all_goals
    obtain ⟨hfit, hx, hk, hsn⟩ := h
    have hglay := d.1.1.layout_spec
    first
    | exact hfit
    | exact hsn
    | exact GeneralCtx.subPathCtx_fits hfit hsn
    | (have hsum := sumCappedProg_result_le d.1.1 d.2.1
         ((Memory.spec 0).clientState s (pathCoreProg (d.1.1.subPathCtx d.2.1)))
       have hmul : d.2.1 * d.1.1.n ≤ d.1.1.n * d.1.1.n := Nat.mul_le_mul_right d.1.1.n hsn
       apply hfit.2.of_le; omega)
    | (have h1 : d.2.1 * (d.2.1 + 1) ≤ d.1.1.n * (d.1.1.n + 1) :=
         Nat.mul_le_mul hsn (Nat.add_le_add_right hsn 1)
       omega)

theorem peelConnectedProg_realizesBounded :
    RealizesBounded .exact peelConnectedProg
      (WordEncoding.encode (α := (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.n ∧ d.1.2.2 < d.1.1.n ∧
        d.2.1 ≤ d.1.1.n)
      (fun d _ => peelKWork d.1.1.n) := by
  unfold peelConnectedProg
  realize [buildResAdjProg_realizesBounded, floydWarshallProg_realizesBounded,
    checkConnProg_realizesBounded, peelConnectedUpdate_realizesBounded]
  all_goals
    obtain ⟨hfit, hx, hk, hsn⟩ := h
    have hglay := d.1.1.layout_spec
    first
    | exact hfit
    | exact hx
    | exact hk
    | exact hsn
    | exact GeneralCtx.subPathCtx_fits hfit hsn
    | (apply hfit.2.of_le; omega)
    | (have h1 : d.2.1 * (d.2.1 + 1) ≤ d.1.1.n * (d.1.1.n + 1) :=
         Nat.mul_le_mul hsn (Nat.add_le_add_right hsn 1)
       dsimp only [peelKWork]
       split_ifs <;> omega)

theorem peelKStep_realizesBounded :
    RealizesBounded .exact peelKStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2 < d.1.1.n ∧ d.2.1 < d.1.1.n)
      (fun d _ => peelKWork d.1.1.n) := by
  unfold peelKStep
  realize [collectResProg_realizesBounded, peelEmptyProg_realizesBounded,
    peelSingletonProg_realizesBounded, peelConnectedProg_realizesBounded]
  all_goals
    obtain ⟨hfit, hx, hk⟩ := h
    have hglay := d.1.1.layout_spec
    first
    | exact hfit
    | exact hx
    | exact hk
    | omega
    | (apply hfit.2.of_le; omega)
    | (split_ifs <;> omega)

theorem peelXStep_realizesBounded :
    RealizesBounded .exact peelXStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2 < d.1.1.n ∧ d.2.1 < d.1.1.n)
      (fun d _ => d.1.1.n * (peelKWork d.1.1.n + 1)) := by
  unfold peelXStep
  realize [peelKStep_realizesBounded]
  · have hglay := d.1.1.layout_spec; apply h.1.2.of_le; omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.1.2 + 1) ?_
      (show (1, d.2.2).1 + d.1.2 = d.1.2 + 1 by dsimp only; omega)
    intro rem p t hsum
    refine ⟨⟨h.1, h.2.2, by dsimp only; omega⟩, ?_⟩
    rw [peelKStep_result_fst]; omega
  · have hglay := d.1.1.layout_spec; apply h.1.2.of_le; omega
  · have h1 := iterationWork_le_of peelKStep (fun _ _ => peelKWork d.1.1.n)
      (peelKWork d.1.1.n) (d.1.1, d.2.1) (fun _ _ => le_rfl) d.1.2 (1, d.2.2) s
    have h2 : d.1.2 * (peelKWork d.1.1.n + 1) ≤ d.1.1.n * (peelKWork d.1.1.n + 1) :=
      Nat.mul_le_mul_right _ (le_of_lt h.2.1)
    exact h1.trans h2

theorem generalCoreProg_realizesBounded :
    RealizesBounded .exact generalCoreProg
      (WordEncoding.encode (α := GeneralCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => GeneralCtxFits w c)
      (fun c _ => generalWork c.n) := by
  unfold generalCoreProg
  realize [floydWarshallProg_realizesBounded, eccRadProg_realizesBounded,
    fillRangeProg_realizesBounded, peelXStep_realizesBounded]
  all_goals
    have hglay := d.layout_spec
    first
    | exact GeneralCtx.topPathCtx_fits h
    | (apply h.2.of_le; omega)
    | (refine iterationSafe_of_stepInv _ _ w _ (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.n) ?_
         (Nat.zero_add _)
       intro rem p t hsum
       refine ⟨⟨h, by assumption, by dsimp only; omega⟩, ?_⟩
       rw [peelXStep_result_fst]; omega)
    | (dsimp only [generalWork, peelKWork]
       have hexp : (d.n + 1) ^ 4 = d.n ^ 4 + 4 * d.n ^ 3 + 6 * d.n ^ 2 + 4 * d.n + 1 := by ring
       have hq : d.n * (d.n + 1) = d.n ^ 2 + d.n := by ring
       split_ifs
       · refine (Nat.add_le_add_left (Nat.add_le_add_left
           (iterationWork_le_of peelXStep _ (d.n * (peelKWork d.n + 1)) _
             (fun _ _ => le_rfl) d.n _ _) _) _).trans ?_
         dsimp only [peelKWork]
         have hpoly : d.n * (d.n * (4 * (d.n * (d.n + 1)) + 8 * d.n + 1) + 1) =
             4 * d.n ^ 4 + 12 * d.n ^ 3 + d.n ^ 2 + d.n := by ring
         nlinarith
       · omega
       · omega)

end PeelRealization

section PeelMemoryCost

theorem memoryCost_peelKStep_le (c : GeneralCtx) (x k bestCost : ℕ) (st : Memory.State) :
    memoryCost (peelKStep ((c, x), (k, bestCost))) st ≤
      46 * (c.n * c.n * c.n) + 33 * (c.n * c.n) + 15 * c.n + 3 := by
  have hpe : ∀ bc t, memoryCost (peelEmptyProg ((c, x, k), bc)) t ≤ c.n + 1 := fun bc t => by
    unfold peelEmptyProg; dsimp only
    refine memoryCost_ite_le (k := c.n + 1) ?_ ((memoryCost_pure _ _).le.trans (Nat.zero_le _))
    exact (memoryCost_bind_le (memoryCost_fillRangeProg_le _ _ _ t) fun _ u =>
      memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  have hps : ∀ bc t, memoryCost (peelSingletonProg ((c, x, k), bc)) t ≤ c.n + 3 := fun bc t => by
    unfold peelSingletonProg; dsimp only
    refine (memoryCost_read_bind_le fun _ u => memoryCost_ite_le (k := c.n + 2) ?_
      ((memoryCost_pure _ _).le.trans (Nat.zero_le _))).trans (by omega)
    exact (memoryCost_bind_le (memoryCost_fillRangeProg_le _ _ _ u) fun _ v =>
      memoryCost_write_bind_le fun _ _ =>
        memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  have hpc : ∀ s bc t, s ≤ c.n → memoryCost (peelConnectedProg ((c, x, k), (s, bc))) t ≤
      46 * (c.n * c.n * c.n) + 33 * (c.n * c.n) + 13 * c.n + 1 := fun s bc t hsn => by
    have h2 : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
    have h3 : s * s * s ≤ c.n * c.n * c.n := Nat.mul_le_mul h2 hsn
    have hsub := c.subPathCtx_spec s
    have hupd : ∀ u, memoryCost (peelConnectedUpdate ((c, x, k), (s, bc))) u ≤
        42 * (c.n * c.n * c.n) + 27 * (c.n * c.n) + 12 * c.n + 1 := fun u => by
      unfold peelConnectedUpdate; dsimp only
      refine (memoryCost_bind_le (memoryCost_pathCoreProg_le (c.subPathCtx s) u) fun _ v =>
        memoryCost_bind_le (memoryCost_sumCappedProg_le c s v) fun _ w =>
        memoryCost_ite_le (k := 5 * c.n + 1)
          ((memoryCost_bind_le (memoryCost_fillRangeProg_le _ _ _ w) fun _ z =>
            memoryCost_write_bind_le fun _ z' =>
              memoryCost_bind_le (memoryCost_writeCappedProg_le c s z') fun _ _ =>
                (memoryCost_pure _ _).le).trans (by omega))
          ((memoryCost_pure _ _).le.trans (Nat.zero_le _))).trans (by
        rw [hsub.1]; omega)
    unfold peelConnectedProg; dsimp only
    refine (memoryCost_bind_le (memoryCost_buildResAdjProg_le c s t) fun _ u =>
      memoryCost_bind_le (memoryCost_floydWarshallProg_le (c.subPathCtx s) u) fun _ v =>
      memoryCost_bind_le (memoryCost_checkConnProg_le c s v) fun _ w =>
      memoryCost_ite_le (hupd w) ((memoryCost_pure _ _).le.trans (Nat.zero_le _))).trans (by
      rw [hsub.1]; omega)
  unfold peelKStep; dsimp only
  refine (memoryCost_bind_le (memoryCost_collectResProg_le c x k st)
    (k₂ := 46 * (c.n * c.n * c.n) + 33 * (c.n * c.n) + 13 * c.n + 3) fun s u => ?_).trans (by omega)
  split_ifs with h0 h1 hle
  · exact (memoryCost_bind_le (hpe bestCost u) fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  · exact (memoryCost_bind_le (hps bestCost u) fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  · exact (memoryCost_bind_le (hpc s bestCost u hle) fun _ _ => (memoryCost_pure _ _).le).trans
      (by omega)
  · exact (memoryCost_bind_le (memoryCost_pure bestCost u).le
      fun _ _ => (memoryCost_pure _ _).le).trans (Nat.zero_le _)

/-- Unconditional `O(n^5)` memory-operation bound for `generalCoreProg`. -/
theorem memoryCost_generalCoreProg_le (c : GeneralCtx) (s : Memory.State) :
    memoryCost (generalCoreProg c) s ≤
      46 * c.n ^ 5 + 33 * c.n ^ 4 + 19 * c.n ^ 3 + 6 * c.n ^ 2 + 2 * c.n + 1 := by
  let B : ℕ := 46 * (c.n * c.n * c.n) + 33 * (c.n * c.n) + 15 * c.n + 3
  have hx_le : ∀ rho (p : ℕ × ℕ) t, rho < c.n →
      memoryCost (peelXStep ((c, rho), p)) t ≤ c.n * B := fun rho p t hrho => by
    unfold peelXStep; dsimp only
    refine (memoryCost_bind_le
      (memoryCost_iterate_le_of peelKStep B (c, p.1)
        (fun q u => memoryCost_peelKStep_le c p.1 q.1 q.2 u) rho (1, p.2) t)
      fun _ _ => (memoryCost_pure _ _).le).trans ?_
    have h2 : B * rho ≤ c.n * B := by
      rw [Nat.mul_comm B rho]; exact Nat.mul_le_mul_right B (le_of_lt hrho)
    omega
  unfold generalCoreProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind']
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx)
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c.topPathCtx)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c.topPathCtx)
  have hfw := memoryCost_floydWarshallProg_le c.topPathCtx s
  have hecc := memoryCost_eccRadProg_le c.topPathCtx s1
  have htop := c.topPathCtx_spec
  rw [htop.1] at hfw hecc
  have hpoly : (c.n * B) * c.n + 4 * (c.n * c.n * c.n) + 3 * (c.n * c.n) + 2 * c.n + 1 =
      46 * c.n ^ 5 + 33 * c.n ^ 4 + 19 * c.n ^ 3 + 6 * c.n ^ 2 + 2 * c.n + 1 := by
    dsimp only [B]; ring
  split_ifs with hguard
  · have htail : memoryCost (do
        fillRangeProg ((c.bestOutBase, 0), c.n)
        Memory.write (c.bestOutBase + radRes.2) radRes.1
        let res ← iterate peelXStep (c, radRes.1) c.n (0, radRes.1)
        pure res.2) s2 ≤ c.n + 1 + (c.n * B) * c.n := by
      refine (memoryCost_bind_le (memoryCost_fillRangeProg_le _ _ _ s2) fun _ u =>
        memoryCost_write_bind_le fun _ v =>
        memoryCost_bind_le (memoryCost_iterate_le_of peelXStep (c.n * B) (c, radRes.1)
          (fun q z => hx_le radRes.1 q z hguard.1) c.n (0, radRes.1) v)
          fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
    omega
  · rw [memoryCost_pure]
    have hpow2 : c.n * c.n = c.n ^ 2 := by ring
    have hpow3 : c.n * c.n * c.n = c.n ^ 3 := by ring
    omega

end PeelMemoryCost

section PeelValidHistory

/-- Unconditional width-`w` history validity for `generalCoreProg` under `GeneralCtxFits w c`. -/
theorem validHistory_generalCoreProg {w : ℕ} {c : GeneralCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : GeneralCtxFits w c)
    (hfr : c.wsBase + generalScratch c.n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (generalCoreProg c)) := by
  have hglay := c.layout_spec
  have hfit_n : Fits w c.n := hfit.2.of_le (by omega)
  have hbest_end : ∀ t : Memory.State, c.wsBase + generalScratch c.n ≤ t.frontier →
      c.bestOutBase + c.n ≤ t.frontier := fun t hfrt => by omega
  have hv_peelK : ∀ (x k bc : ℕ) (t : Memory.State), x < c.n → k < c.n →
      Memory.WellFormed w t → c.wsBase + generalScratch c.n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (peelKStep ((c, x), (k, bc)))) := by
    intro x k bc t hx hk hwft hfrt
    unfold peelKStep; dsimp only
    have hv0 := validHistory_collectResProg (x := x) (k := k) hwft hfit hx hfrt
    refine validHistory_bind_step hv0 ?_; rw [clientResult_width, clientState_width]
    set s0 := (Memory.spec 0).clientResult t (collectResProg (c, x, k))
    set t0 := (Memory.spec 0).clientState t (collectResProg (c, x, k))
    have hw0 := wellFormed_clientState hwft hv0
    have hfr0 : c.wsBase + generalScratch c.n ≤ t0.frontier :=
      hfrt.trans (Memory.frontier_le_clientState (w := 0) _ _)
    split_ifs with hs0 hs1 hsn
    · refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
      unfold peelEmptyProg; dsimp only
      split_ifs
      · have hvf := validHistory_fillRangeProg (base := c.bestOutBase) (val := 0) (len := c.n)
          hw0 (hbest_end t0 hfr0) (fits_zero w)
        refine validHistory_bind_step hvf ?_; rw [clientState_width]
        exact validHistory_write_bind
          (c.bestOut_lt_fr (hfr0.trans (Memory.frontier_le_clientState (w := 0) _ _)) hx)
          (hfit_n.of_le (by omega)) (validHistory_pure _ _ _)
      · exact validHistory_pure _ _ _
    · refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
      unfold peelSingletonProg; dsimp only
      have hrv0 : c.resVertBase < t0.frontier := by
        have hpos : 0 < c.n := by omega
        simpa using c.resVert_lt_fr hfr0 hpos
      refine validHistory_read_bind hrv0 ?_
      split_ifs with hguard
      · have hvf := validHistory_fillRangeProg (base := c.bestOutBase) (val := 0) (len := c.n)
          hw0 (hbest_end t0 hfr0) (fits_zero w)
        refine validHistory_bind_step hvf ?_; rw [clientState_width]
        have hfr1 : c.wsBase + generalScratch c.n ≤
            ((Memory.spec 0).clientState t0 (fillRangeProg ((c.bestOutBase, 0), c.n))).frontier :=
          hfr0.trans (Memory.frontier_le_clientState (w := 0) _ _)
        exact validHistory_write_bind (c.bestOut_lt_fr hfr1 hx) (hfit_n.of_le (by omega))
          (validHistory_write_bind (c.bestOut_lt_fr hfr1 hguard.1)
            (hfit_n.of_le (by omega)) (validHistory_pure _ _ _))
      · exact validHistory_pure _ _ _
    · refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
      unfold peelConnectedProg; dsimp only
      have hv1 := validHistory_buildResAdjProg hw0 hfit hsn hfr0
      refine validHistory_bind_step hv1 ?_; rw [clientState_width]
      set t1 := (Memory.spec 0).clientState t0 (buildResAdjProg (c, s0))
      have hw1 := wellFormed_clientState hw0 hv1
      have hfr1 : c.wsBase + generalScratch c.n ≤ t1.frontier :=
        hfr0.trans (Memory.frontier_le_clientState (w := 0) _ _)
      have hv2 := validHistory_floydWarshallProg hw1 (c.subPathCtx_fits hfit hsn)
        (c.subPath_fr_le hfr1 hsn)
      refine validHistory_bind_step hv2 ?_; rw [clientState_width]
      set t2 := (Memory.spec 0).clientState t1 (floydWarshallProg (c.subPathCtx s0))
      have hw2 := wellFormed_clientState hw1 hv2
      have hfr2 : c.wsBase + generalScratch c.n ≤ t2.frontier :=
        hfr1.trans (Memory.frontier_le_clientState (w := 0) _ _)
      have hv3 := validHistory_checkConnProg hw2 hsn hfr2
      refine validHistory_bind_step hv3 ?_; rw [clientResult_width, clientState_width]
      set t3 := (Memory.spec 0).clientState t2 (checkConnProg (c, s0))
      have hw3 := wellFormed_clientState hw2 hv3
      have hfr3 : c.wsBase + generalScratch c.n ≤ t3.frontier :=
        hfr2.trans (Memory.frontier_le_clientState (w := 0) _ _)
      split_ifs
      · unfold peelConnectedUpdate; dsimp only
        have hv4 := validHistory_pathCoreProg hw3 (c.subPathCtx_fits hfit hsn)
          (c.subPath_fr_le hfr3 hsn)
        refine validHistory_bind_step hv4 ?_; rw [clientState_width]
        set t4 := (Memory.spec 0).clientState t3 (pathCoreProg (c.subPathCtx s0))
        have hw4 := wellFormed_clientState hw3 hv4
        have hfr4 : c.wsBase + generalScratch c.n ≤ t4.frontier :=
          hfr3.trans (Memory.frontier_le_clientState (w := 0) _ _)
        have hv5 := validHistory_sumCappedProg hw4 hsn hfr4
        refine validHistory_bind_step hv5 ?_; rw [clientResult_width, clientState_width]
        set t5 := (Memory.spec 0).clientState t4 (sumCappedProg (c, s0))
        have hw5 := wellFormed_clientState hw4 hv5
        have hfr5 : c.wsBase + generalScratch c.n ≤ t5.frontier :=
          hfr4.trans (Memory.frontier_le_clientState (w := 0) _ _)
        split_ifs
        · have hv6 := validHistory_fillRangeProg (base := c.bestOutBase) (val := 0) (len := c.n)
            hw5 (hbest_end t5 hfr5) (fits_zero w)
          refine validHistory_bind_step hv6 ?_; rw [clientState_width]
          set t6 := (Memory.spec 0).clientState t5 (fillRangeProg ((c.bestOutBase, 0), c.n))
          have hw6 := wellFormed_clientState hw5 hv6
          have hfr6 : c.wsBase + generalScratch c.n ≤ t6.frontier :=
            hfr5.trans (Memory.frontier_le_clientState (w := 0) _ _)
          have hv7 := validHistory_write (v := k) (c.bestOut_lt_fr hfr6 hx)
            (hfit_n.of_le (by omega)) (s := t6)
          refine validHistory_bind_step hv7 ?_; rw [clientState_width]
          set t7 := (Memory.spec 0).clientState t6 (Memory.write (c.bestOutBase + x) k)
          have hw7 := wellFormed_clientState hw6 hv7
          have hfr7 : c.wsBase + generalScratch c.n ≤ t7.frontier :=
            hfr6.trans (Memory.frontier_le_clientState (w := 0) _ _)
          exact validHistory_bind_step (validHistory_writeCappedProg hw7 hsn hfr7)
            (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_bind_step (validHistory_pure _ _ _) (validHistory_pure _ _ _)
  unfold generalCoreProg; dsimp only
  have hv1 := validHistory_floydWarshallProg hwf (c.topPathCtx_fits hfit) (c.topPath_fr_le hfr)
  refine validHistory_bind_step hv1 ?_; rw [clientState_width]
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c.topPathCtx)
  have hw1 := wellFormed_clientState hwf hv1
  have hfr1 : c.wsBase + generalScratch c.n ≤ s1.frontier :=
    hfr.trans (Memory.frontier_le_clientState (w := 0) _ _)
  have hv2 := validHistory_eccRadProg hw1 (c.topPath_fr_le hfr1)
  refine validHistory_bind_step hv2 ?_; rw [clientResult_width, clientState_width]
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c.topPathCtx)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c.topPathCtx)
  have hw2 := wellFormed_clientState hw1 hv2
  have hfr2 : c.wsBase + generalScratch c.n ≤ s2.frontier :=
    hfr1.trans (Memory.frontier_le_clientState (w := 0) _ _)
  split_ifs with hguard
  · have hv3 := validHistory_fillRangeProg (base := c.bestOutBase) (val := 0) (len := c.n)
      hw2 (hbest_end s2 hfr2) (fits_zero w)
    refine validHistory_bind_step hv3 ?_; rw [clientState_width]
    set s3 := (Memory.spec 0).clientState s2 (fillRangeProg ((c.bestOutBase, 0), c.n))
    have hw3 := wellFormed_clientState hw2 hv3
    have hfr3 : c.wsBase + generalScratch c.n ≤ s3.frontier :=
      hfr2.trans (Memory.frontier_le_clientState (w := 0) _ _)
    have hv4 := validHistory_write (v := radRes.1) (c.bestOut_lt_fr hfr3 hguard.2)
      (hfit_n.of_le (by omega)) (s := s3)
    refine validHistory_bind_step hv4 ?_; rw [clientState_width]
    set s4 := (Memory.spec 0).clientState s3 (Memory.write (c.bestOutBase + radRes.2) radRes.1)
    have hw4 := wellFormed_clientState hw3 hv4
    have hfr4 : c.wsBase + generalScratch c.n ≤ s4.frontier :=
      hfr3.trans (Memory.frontier_le_clientState (w := 0) _ _)
    refine validHistory_bind_step
      (validHistory_iterate_fst
        (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + generalScratch c.n ≤ t.frontier)
        c.n 0 radRes.1 (fun x hx bc t ht => ⟨?_, peelXStep_result_fst c radRes.1 x bc t⟩)
        ⟨hw4, hfr4⟩)
      (validHistory_pure _ _ _)
    unfold peelXStep; dsimp only
    exact validHistory_bind_step
      (validHistory_iterate_fst
        (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + generalScratch c.n ≤ u.frontier)
        radRes.1 1 bc (fun k hk bc' u hu =>
          ⟨hv_peelK x k bc' u (by omega) (by omega) hu.1 hu.2,
           peelKStep_result_fst c x k bc' u⟩) ht)
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

end PeelValidHistory

end Papers.arxiv_2605_20526
