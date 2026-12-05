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

public import Papers.arxiv_2605_20526.WordRAM.ReqTable
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Phase 4 Word-RAM dynamic programming: source seeding and topological relaxation

Implements the initialization (`dpInitProg`) and layer-ordered topological relaxation
(`dpRelaxProg`) stages of Phase 4 of Algorithm 1 (`Fast-Path-Broadcast`) from Sections 4.5–4.6 of
Kleitos Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination*
(`arXiv:2605.20526`), together with their semantic step lemmas, `Basis.exact` realization,
`O(s^3)` amortized memory-operation bounds, and width-`w` history validity.

## Main definitions

* `dpInitProg`: initializes `dpDist := s^2 + 1`, `dpPred := 2 s^2`, and seeds all source states.
* `dpRelaxProg`: relaxes all arcs of `D(H)` in increasing topological order of `|L_σ| = 0..s-1`.

## Main results

* `dpInitProg_realizesBounded`, `dpRelaxProg_realizesBounded`: `Basis.exact` realization.
* `memoryCost_dpInitProg_le`, `memoryCost_dpRelaxProg_le`: `O(s^2)` and `O(s^3)` memory-op bounds.
* `validHistory_dpInitProg`, `validHistory_dpRelaxProg`: width-`w` history validity.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section Phase4InitRelaxPrograms

/-- Seed one slot `(v, p, o)`: if `compSz[v, p, o] = 0`, set `dpDist[v, p, o] := p`. -/
@[expose] def dpSeedSlot (d : (PathCtx × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2
  let o := d.2
  let sz ← Memory.read (c.compSzBase + (v * c.s + p) * 2 + o)
  if sz = 0 then
    Memory.write (c.dpDistBase + (v * c.s + p) * 2 + o) p
  else
    pure ()

/-- Seed one `(v, p)` pair (both orientations `o = 0, 1`): if `kappa[v, p] ≤ 2`, seed both
orientations. -/
@[expose] def dpSeedPStep (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let v := d.1.2
  let p := d.2
  let kap ← Memory.read (c.kappaBase + v * c.s + p)
  if kap ≤ 2 then
    dpSeedSlot ((c, v, p), 0)
    dpSeedSlot ((c, v, p), 1)
    pure (p + 1)
  else
    pure (p + 1)

/-- Seed all radii `p = 1, ..., rho` for one center `v`. -/
@[expose] def dpSeedVStep (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2
  let v := d.2
  let _ ← iterate dpSeedPStep (c, v) rho 1
  pure (v + 1)

/-- Initialize `dpDist := s^2 + 1` (infinity), `dpPred := 2 s^2` (none sentinel), and seed all
source states `(v, p, o)` with `dpDist[v, p, o] := p`. -/
@[expose] def dpInitProg (d : PathCtx × ℕ) : Memory.Prog Unit := do
  let c := d.1
  let rho := d.2
  fillRangeProg ((c.dpDistBase, c.s * c.s + 1), 2 * (c.s * c.s))
  fillRangeProg ((c.dpPredBase, 2 * (c.s * c.s)), 2 * (c.s * c.s))
  let _ ← iterate dpSeedVStep (c, rho) c.s 0
  pure ()

/-- Check requirement conditions (iv) for candidate arc `(v, p, o) → (w, q, o')` and perform the
DP relaxation write when `dcur + q < dpDist[w, q, o']`. -/
@[expose] def dpRelaxWrite
    (d : (PathCtx × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog Unit := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2.1
  let o := d.1.2.2.2.1
  let dcur := d.1.2.2.2.2
  let w := d.2.1
  let q := d.2.2.1
  let o' := d.2.2.2
  let r1 ← Memory.read (c.reqBase + ((v * c.s + p) * 2 + (1 - o)) * c.s + w)
  let r2 ← Memory.read (c.reqBase + ((w * c.s + q) * 2 + o') * c.s + v)
  if r1 ≤ q ∧ r2 ≤ p then
    let cand := dcur + q
    let old ← Memory.read (c.dpDistBase + (w * c.s + q) * 2 + o')
    if cand < old then
      Memory.write (c.dpDistBase + (w * c.s + q) * 2 + o') cand
      Memory.write (c.dpPredBase + (w * c.s + q) * 2 + o') ((v * c.s + p) * 2 + o)
    else
      pure ()
  else
    pure ()

/-- Inner check for candidate arc `(v, p, o) → (w, q, o')`: verify `kappa[w, q] ≤ 2` and
`compLbl[w, q, v] ∈ {1, 2}`, then delegate to `dpRelaxWrite`. -/
@[expose] def dpRelaxWInner
    (d : (PathCtx × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let c := d.1.1
  let v := d.1.2.1
  let p := d.1.2.2.1
  let o := d.1.2.2.2.1
  let dcur := d.1.2.2.2.2
  let w := d.2.1
  let q := d.2.2
  let kapw ← Memory.read (c.kappaBase + w * c.s + q)
  if kapw ≤ 2 then
    let lblv ← Memory.read (c.compLblBase + (w * c.s + q) * c.s + v)
    if 1 ≤ lblv ∧ lblv ≤ 2 then
      let o' := lblv - 1
      dpRelaxWrite ((c, v, p, o, dcur), (w, q, o'))
    else
      pure ()
  else
    pure ()

/-- Relax the unique candidate outgoing arc from slot `(v, p, o)` (at current distance `dcur`) to
center `w` in `O(1)` time (Section 4.6 conditions (i)–(iv)). -/
@[expose] def dpRelaxWStep
    (d : (PathCtx × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2.1
  let v := d.1.2.2.1
  let p := d.1.2.2.2.1
  let o := d.1.2.2.2.2.1
  let dcur := d.1.2.2.2.2.2
  let w := d.2
  let lbl ← Memory.read (c.compLblBase + (v * c.s + p) * c.s + w)
  if lbl = (1 - o) + 1 then
    let distvw ← Memory.read (c.distBase + v * c.s + w)
    if p + 2 ≤ distvw ∧ distvw ≤ p + rho + 1 then
      let q := distvw - p - 1
      dpRelaxWInner ((c, v, p, o, dcur), (w, q))
      pure (w + 1)
    else
      pure (w + 1)
  else
    pure (w + 1)

/-- Relax all outgoing arcs of slot `(v, p, o)` if it lies in topological layer `sz`
(`compSz[v, p, o] = sz`) and is currently reachable (`dpDist[v, p, o] ≤ s^2`). -/
@[expose] def dpRelaxSlot
    (d : (PathCtx × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let c := d.1.1
  let rho := d.1.2.1
  let sz := d.1.2.2.1
  let v := d.1.2.2.2.1
  let p := d.1.2.2.2.2
  let o := d.2
  let lsz ← Memory.read (c.compSzBase + (v * c.s + p) * 2 + o)
  if lsz = sz then
    let dcur ← Memory.read (c.dpDistBase + (v * c.s + p) * 2 + o)
    if dcur ≤ c.s * c.s then
      let _ ← iterate dpRelaxWStep (c, rho, v, p, o, dcur) c.s 0
      pure ()
    else
      pure ()
  else
    pure ()

/-- Relax both orientations `o = 0, 1` for `(v, p)` at layer `sz` when `kappa[v, p] ≤ 2`. -/
@[expose] def dpRelaxPStep (d : (PathCtx × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2.1
  let sz := d.1.2.2.1
  let v := d.1.2.2.2
  let p := d.2
  let kap ← Memory.read (c.kappaBase + v * c.s + p)
  if kap ≤ 2 then
    dpRelaxSlot ((c, rho, sz, v, p), 0)
    dpRelaxSlot ((c, rho, sz, v, p), 1)
    pure (p + 1)
  else
    pure (p + 1)

/-- Relax all radii `p = 1, ..., rho` for center `v` at layer `sz`. -/
@[expose] def dpRelaxVStep (d : (PathCtx × ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2.1
  let sz := d.1.2.2
  let v := d.2
  let _ ← iterate dpRelaxPStep (c, rho, sz, v) rho 1
  pure (v + 1)

/-- Relax all slots in topological layer `sz` (`|L_σ| = sz`). -/
@[expose] def dpRelaxSzStep (d : (PathCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let rho := d.1.2
  let sz := d.2
  let _ ← iterate dpRelaxVStep (c, rho, sz) c.s 0
  pure (sz + 1)

/-- Full topological DP relaxation over layers `sz = 0, ..., s - 1`. -/
@[expose] def dpRelaxProg (d : PathCtx × ℕ) : Memory.Prog Unit := do
  let c := d.1
  let rho := d.2
  let _ ← iterate dpRelaxSzStep (c, rho) c.s 0
  pure ()

end Phase4InitRelaxPrograms

section Phase4InitRelaxStepLemmas

theorem dpSeedSlot_eval (c : PathCtx) (v p o : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpSeedSlot ((c, v, p), o)) =
      if s.mem (c.compSzBase + (v * c.s + p) * 2 + o) = 0 then
        ⟨Function.update s.mem (c.dpDistBase + (v * c.s + p) * 2 + o) p, s.frontier⟩
      else s := by
  unfold dpSeedSlot; dsimp only
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_write]
  · rw [clientState_pure]

theorem dpSeedPStep_result (c : PathCtx) (v p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpSeedPStep ((c, v), p)) = p + 1 := by
  unfold dpSeedPStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind, clientResult_bind, clientResult_pure]
  · rw [clientResult_pure]

theorem dpSeedPStep_state (c : PathCtx) (v p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpSeedPStep ((c, v), p)) =
      if s.mem (c.kappaBase + v * c.s + p) ≤ 2 then
        (Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (dpSeedSlot ((c, v, p), 0)))
          (dpSeedSlot ((c, v, p), 1))
      else s := by
  unfold dpSeedPStep; dsimp only
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind, clientState_bind, clientState_pure]
  · rw [clientState_pure]

theorem dpSeedVStep_result (c : PathCtx) (rho v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpSeedVStep ((c, rho), v)) = v + 1 := by
  unfold dpSeedVStep; rw [clientResult_bind, clientResult_pure]

theorem dpSeedVStep_state (c : PathCtx) (rho v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpSeedVStep ((c, rho), v)) =
      (Memory.spec 0).clientState s (iterate dpSeedPStep (c, v) rho 1) := by
  unfold dpSeedVStep; rw [clientState_bind, clientState_pure]

theorem dpInitProg_state (c : PathCtx) (rho : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpInitProg (c, rho)) =
      (Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s
            (fillRangeProg ((c.dpDistBase, c.s * c.s + 1), 2 * (c.s * c.s))))
          (fillRangeProg ((c.dpPredBase, 2 * (c.s * c.s)), 2 * (c.s * c.s))))
        (iterate dpSeedVStep (c, rho) c.s 0) := by
  unfold dpInitProg; dsimp only
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_pure]

theorem dpRelaxWrite_state (c : PathCtx) (v p o dcur w q o' : ℕ) (s : Memory.State) :
    let r1 := s.mem (c.reqBase + ((v * c.s + p) * 2 + (1 - o)) * c.s + w)
    let r2 := s.mem (c.reqBase + ((w * c.s + q) * 2 + o') * c.s + v)
    let old := s.mem (c.dpDistBase + (w * c.s + q) * 2 + o')
    (Memory.spec 0).clientState s (dpRelaxWrite ((c, v, p, o, dcur), (w, q, o'))) =
      if r1 ≤ q ∧ r2 ≤ p then
        if dcur + q < old then
          ⟨Function.update
            (Function.update s.mem (c.dpDistBase + (w * c.s + q) * 2 + o') (dcur + q))
            (c.dpPredBase + (w * c.s + q) * 2 + o') ((v * c.s + p) * 2 + o), s.frontier⟩
        else s
      else s := by
  unfold dpRelaxWrite; dsimp only
  rw [clientState_bind_read, clientState_bind_read]
  by_cases hreq : s.mem (c.reqBase + ((v * c.s + p) * 2 + (1 - o)) * c.s + w) ≤ q ∧
      s.mem (c.reqBase + ((w * c.s + q) * 2 + o') * c.s + v) ≤ p
  · simp only [hreq, and_self, ↓reduceIte]
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_write]
    · rw [clientState_pure]
  · simp only [hreq, ↓reduceIte]; rw [clientState_pure]

theorem dpRelaxWInner_state (c : PathCtx) (v p o dcur w q : ℕ) (s : Memory.State) :
    let kapw := s.mem (c.kappaBase + w * c.s + q)
    let lblv := s.mem (c.compLblBase + (w * c.s + q) * c.s + v)
    (Memory.spec 0).clientState s (dpRelaxWInner ((c, v, p, o, dcur), (w, q))) =
      if kapw ≤ 2 then
        if 1 ≤ lblv ∧ lblv ≤ 2 then
          (Memory.spec 0).clientState s (dpRelaxWrite ((c, v, p, o, dcur), (w, q, lblv - 1)))
        else s
      else s := by
  unfold dpRelaxWInner; dsimp only
  rw [clientState_bind_read]
  by_cases hkap : s.mem (c.kappaBase + w * c.s + q) ≤ 2
  · simp only [hkap, ↓reduceIte]
    rw [clientState_bind_read]
    split_ifs
    · rfl
    · rw [clientState_pure]
  · simp only [hkap, ↓reduceIte]; rw [clientState_pure]

theorem dpRelaxWStep_result (c : PathCtx) (rho v p o dcur w : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpRelaxWStep ((c, rho, v, p, o, dcur), w)) = w + 1 := by
  unfold dpRelaxWStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind, clientResult_pure]
    · rw [clientResult_pure]
  · rw [clientResult_pure]

theorem dpRelaxWStep_state (c : PathCtx) (rho v p o dcur w : ℕ) (s : Memory.State) :
    let lbl := s.mem (c.compLblBase + (v * c.s + p) * c.s + w)
    let distvw := s.mem (c.distBase + v * c.s + w)
    (Memory.spec 0).clientState s (dpRelaxWStep ((c, rho, v, p, o, dcur), w)) =
      if lbl = (1 - o) + 1 then
        if p + 2 ≤ distvw ∧ distvw ≤ p + rho + 1 then
          (Memory.spec 0).clientState s (dpRelaxWInner ((c, v, p, o, dcur), (w, distvw - p - 1)))
        else s
      else s := by
  unfold dpRelaxWStep; dsimp only
  rw [clientState_bind_read]
  by_cases hlbl : s.mem (c.compLblBase + (v * c.s + p) * c.s + w) = (1 - o) + 1
  · simp only [hlbl, ↓reduceIte]
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind, clientState_pure]
    · rw [clientState_pure]
  · simp only [hlbl, ↓reduceIte]; rw [clientState_pure]

theorem dpRelaxSlot_state (c : PathCtx) (rho sz v p o : ℕ) (s : Memory.State) :
    let lsz := s.mem (c.compSzBase + (v * c.s + p) * 2 + o)
    let dcur := s.mem (c.dpDistBase + (v * c.s + p) * 2 + o)
    (Memory.spec 0).clientState s (dpRelaxSlot ((c, rho, sz, v, p), o)) =
      if lsz = sz then
        if dcur ≤ c.s * c.s then
          (Memory.spec 0).clientState s (iterate dpRelaxWStep (c, rho, v, p, o, dcur) c.s 0)
        else s
      else s := by
  unfold dpRelaxSlot; dsimp only
  rw [clientState_bind_read]
  by_cases hlsz : s.mem (c.compSzBase + (v * c.s + p) * 2 + o) = sz
  · simp only [hlsz, ↓reduceIte]
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind, clientState_pure]
    · rw [clientState_pure]
  · simp only [hlsz, ↓reduceIte]; rw [clientState_pure]

theorem dpRelaxPStep_result (c : PathCtx) (rho sz v p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpRelaxPStep ((c, rho, sz, v), p)) = p + 1 := by
  unfold dpRelaxPStep; dsimp only
  rw [clientResult_bind_read]; split_ifs
  · rw [clientResult_bind, clientResult_bind, clientResult_pure]
  · rw [clientResult_pure]

theorem dpRelaxPStep_state (c : PathCtx) (rho sz v p : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpRelaxPStep ((c, rho, sz, v), p)) =
      if s.mem (c.kappaBase + v * c.s + p) ≤ 2 then
        (Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (dpRelaxSlot ((c, rho, sz, v, p), 0)))
          (dpRelaxSlot ((c, rho, sz, v, p), 1))
      else s := by
  unfold dpRelaxPStep; dsimp only
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind, clientState_bind, clientState_pure]
  · rw [clientState_pure]

theorem dpRelaxVStep_result (c : PathCtx) (rho sz v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpRelaxVStep ((c, rho, sz), v)) = v + 1 := by
  unfold dpRelaxVStep; rw [clientResult_bind, clientResult_pure]

theorem dpRelaxVStep_state (c : PathCtx) (rho sz v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpRelaxVStep ((c, rho, sz), v)) =
      (Memory.spec 0).clientState s (iterate dpRelaxPStep (c, rho, sz, v) rho 1) := by
  unfold dpRelaxVStep; rw [clientState_bind, clientState_pure]

theorem dpRelaxSzStep_result (c : PathCtx) (rho sz : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dpRelaxSzStep ((c, rho), sz)) = sz + 1 := by
  unfold dpRelaxSzStep; rw [clientResult_bind, clientResult_pure]

theorem dpRelaxSzStep_state (c : PathCtx) (rho sz : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpRelaxSzStep ((c, rho), sz)) =
      (Memory.spec 0).clientState s (iterate dpRelaxVStep (c, rho, sz) c.s 0) := by
  unfold dpRelaxSzStep; rw [clientState_bind, clientState_pure]

theorem dpRelaxProg_state (c : PathCtx) (rho : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (dpRelaxProg (c, rho)) =
      (Memory.spec 0).clientState s (iterate dpRelaxSzStep (c, rho) c.s 0) := by
  unfold dpRelaxProg; rw [clientState_bind, clientState_pure]

end Phase4InitRelaxStepLemmas

section Phase4InitRelaxRealizesBounded

private theorem dpSeedSlot_realizesBounded :
    RealizesBounded .exact dpSeedSlot (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2 < d.1.1.s ∧ d.2 < 2)
      (fun _ _ => 0) := by
  unfold dpSeedSlot
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hp, ho⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (PathCtx.compSz_lt_fr le_rfl hv hp ho)).trans (by omega)
    | exact (le_of_lt (PathCtx.dpDist_lt_fr le_rfl hv hp ho)).trans (by omega)
    | (have := List.mul_add_lt_sq hv hp; have := d.1.1.layout_spec; omega)

private theorem dpSeedPStep_realizesBounded :
    RealizesBounded .exact dpSeedPStep (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpSeedPStep
  realize [dpSeedSlot_realizesBounded]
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

private theorem dpSeedVStep_realizesBounded :
    RealizesBounded .exact dpSeedVStep (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpSeedVStep
  realize [dpSeedPStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hv⟩ := h
    first
    | (apply hfit.of_le; have := d.1.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (p : ℕ) _ => p + rem = d.1.2 + 1) ?_ (by omega)
       intro rem p t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hv, by dsimp only; omega⟩, ?_⟩
       rw [dpSeedPStep_result]; omega)

theorem dpInitProg_realizesBounded :
    RealizesBounded .exact dpInitProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s) := by
  unfold dpInitProg
  realize [fillRangeProg_realizesBounded, dpSeedVStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho⟩ := h
    first
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le; have := d.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (v : ℕ) _ => v + rem = d.1.s) ?_ (Nat.zero_add _)
       intro rem v t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, by dsimp only; omega⟩, ?_⟩
       rw [dpSeedVStep_result]; omega)

private theorem dpRelaxWrite_realizesBounded :
    RealizesBounded .exact dpRelaxWrite
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2.1 < 2 ∧ d.1.2.2.2.2 ≤ d.1.1.s * d.1.1.s ∧ d.2.1 < d.1.1.s ∧
        d.2.2.1 < d.1.1.s ∧ d.2.2.2 < 2)
      (fun _ _ => 0) := by
  unfold dpRelaxWrite
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hv, hp, ho, hdcur, hw, hq, ho'⟩ := h
    first
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.req_lt_fr le_rfl hv hp (by omega) hw)).trans (by omega)
       | exact (le_of_lt (PathCtx.req_lt_fr le_rfl hw hq ho' hv)).trans (by omega)
       | exact (le_of_lt (PathCtx.dpDist_lt_fr le_rfl hw hq ho')).trans (by omega)
       | exact (le_of_lt (PathCtx.dpPred_lt_fr le_rfl hw hq ho')).trans (by omega)
       | (have h1 := List.mul_add_lt_sq hv hp
          have h2 := List.mul_add_lt_sq hw hq
          have h3 : ((d.1.2.1 * d.1.1.s + d.1.2.2.1) * 2 + (1 - d.1.2.2.2.1)) * d.1.1.s ≤
              2 * (d.1.1.s * d.1.1.s * d.1.1.s) := by
            have := Nat.mul_le_mul_right d.1.1.s (show (d.1.2.1 * d.1.1.s + d.1.2.2.1) * 2 +
              (1 - d.1.2.2.2.1) ≤ 2 * (d.1.1.s * d.1.1.s) by omega)
            rwa [Nat.mul_assoc] at this
          have h4 : ((d.2.1 * d.1.1.s + d.2.2.1) * 2 + d.2.2.2) * d.1.1.s ≤
              2 * (d.1.1.s * d.1.1.s * d.1.1.s) := by
            have := Nat.mul_le_mul_right d.1.1.s (show (d.2.1 * d.1.1.s + d.2.2.1) * 2 +
              d.2.2.2 ≤ 2 * (d.1.1.s * d.1.1.s) by omega)
            rwa [Nat.mul_assoc] at this
          have := d.1.1.layout_spec; omega))

private theorem dpRelaxWInner_realizesBounded :
    RealizesBounded .exact dpRelaxWInner
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2.1 < 2 ∧ d.1.2.2.2.2 ≤ d.1.1.s * d.1.1.s ∧ d.2.1 < d.1.1.s ∧ d.2.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpRelaxWInner
  realize [dpRelaxWrite_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hv, hp, ho, hdcur, hw, hq⟩ := h
    first
    | exact ⟨hdisj, hfit⟩
    | assumption
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.kappa_lt_fr le_rfl hw hq)).trans (by omega)
       | exact (le_of_lt (PathCtx.compLbl_lt_fr le_rfl hw hq hv)).trans (by omega)
       | (have h1 := List.mul_add_lt_sq hw hq
          have h2 : (d.2.1 * d.1.1.s + d.2.2) * d.1.1.s ≤ d.1.1.s * d.1.1.s * d.1.1.s :=
            Nat.mul_le_mul_right d.1.1.s (le_of_lt h1)
          have := d.1.1.layout_spec; omega))

private theorem dpRelaxWStep_realizesBounded :
    RealizesBounded .exact dpRelaxWStep
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2.1 < d.1.1.s ∧ d.1.2.2.2.2.1 < 2 ∧ d.1.2.2.2.2.2 ≤ d.1.1.s * d.1.1.s ∧
        d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpRelaxWStep
  realize [dpRelaxWInner_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hv, hp, ho, hdcur, hw⟩ := h
    first
    | exact ⟨hdisj, hfit⟩
    | assumption
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.compLbl_lt_fr le_rfl hv hp hw)).trans (by omega)
       | exact (le_of_lt (PathCtx.dist_lt_fr le_rfl hv hw)).trans (by omega)
       | (have h1 := List.mul_add_lt_sq hv hp
          have h2 : (d.1.2.2.1 * d.1.1.s + d.1.2.2.2.1) * d.1.1.s ≤ d.1.1.s * d.1.1.s * d.1.1.s :=
            Nat.mul_le_mul_right d.1.1.s (le_of_lt h1)
          have := d.1.1.layout_spec; omega))

private theorem dpRelaxSlot_realizesBounded :
    RealizesBounded .exact dpRelaxSlot
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2.1 < d.1.1.s ∧ d.1.2.2.2.2 < d.1.1.s ∧ d.2 < 2)
      (fun _ _ => 0) := by
  unfold dpRelaxSlot
  realize [dpRelaxWStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hsz, hv, hp, ho⟩ := h
    first
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.compSz_lt_fr le_rfl hv hp ho)).trans (by omega)
       | exact (le_of_lt (PathCtx.dpDist_lt_fr le_rfl hv hp ho)).trans (by omega)
       | (have := List.mul_add_lt_sq hv hp; have := d.1.1.layout_spec; omega))
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (wIdx : ℕ) _ => wIdx + rem = d.1.1.s) ?_ (Nat.zero_add _)
       intro rem wIdx t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, hv, hp, ho, by dsimp only; omega, by dsimp only; omega⟩,
         ?_⟩
       rw [dpRelaxWStep_result]; omega)

private theorem dpRelaxPStep_realizesBounded :
    RealizesBounded .exact dpRelaxPStep
      (WordEncoding.encode (α := (PathCtx × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧ d.1.2.2.1 < d.1.1.s ∧
        d.1.2.2.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpRelaxPStep
  realize [dpRelaxSlot_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hsz, hv, hp⟩ := h
    first
    | exact ⟨hdisj, hfit⟩
    | assumption
    | omega
    | (apply hfit.of_le
       first
       | exact (le_of_lt (PathCtx.kappa_lt_fr le_rfl hv hp)).trans (by omega)
       | (have := d.1.1.layout_spec; omega))

private theorem dpRelaxVStep_realizesBounded :
    RealizesBounded .exact dpRelaxVStep (WordEncoding.encode (α := (PathCtx × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.s ∧
        d.1.2.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun _ _ => 0) := by
  unfold dpRelaxVStep
  realize [dpRelaxPStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hsz, hv⟩ := h
    first
    | (apply hfit.of_le; have := d.1.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (p : ℕ) _ => p + rem = d.1.2.1 + 1) ?_ (by omega)
       intro rem p t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, hsz, hv, by dsimp only; omega⟩, ?_⟩
       rw [dpRelaxPStep_result]; omega)

private theorem dpRelaxSzStep_realizesBounded :
    RealizesBounded .exact dpRelaxSzStep (WordEncoding.encode (α := (PathCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => PathCtxFits w d.1.1 ∧ d.1.2 < d.1.1.s ∧ d.2 < d.1.1.s)
      (fun d _ => d.1.1.s) := by
  unfold dpRelaxSzStep
  realize [dpRelaxVStep_realizesBounded]
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hrho, hsz⟩ := h
    first
    | (simp only [iterationWork_zero]; omega)
    | (apply hfit.of_le; have := d.1.1.layout_spec; omega)
    | (refine iterationSafe_of_stepInv _ _ w _
        (fun rem (v : ℕ) _ => v + rem = d.1.1.s) ?_ (Nat.zero_add _)
       intro rem v t hsum
       refine ⟨⟨⟨hdisj, hfit⟩, hrho, hsz, by dsimp only; omega⟩, ?_⟩
       rw [dpRelaxVStep_result]; omega)

theorem dpRelaxProg_realizesBounded :
    RealizesBounded .exact dpRelaxProg (WordEncoding.encode (α := PathCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => PathCtxFits w d.1 ∧ d.2 < d.1.s)
      (fun d _ => d.1.s * (d.1.s + 1)) := by
  unfold dpRelaxProg
  realize [dpRelaxSzStep_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d
      (fun rem (sz : ℕ) _ => sz + rem = d.1.s ∧ PathCtxFits w d.1 ∧ d.2 < d.1.s)
      ?_ ⟨Nat.zero_add _, h.1, h.2⟩
    intro rem sz t ⟨hsum, hfit, hrho⟩
    refine ⟨⟨hfit, hrho, by dsimp only; omega⟩, ?_⟩
    rw [dpRelaxSzStep_result]; exact ⟨by omega, hfit, hrho⟩
  · exact iterationWork_le_of _ _ d.1.s _ (fun _ _ => le_rfl) _ _ _

end Phase4InitRelaxRealizesBounded

section Phase4InitRelaxCostAndValidity

/-- Number of `(v, p, o)` slots (`v < c.s`, `p < c.s`, `o < 2`) whose stored component size
`mem[compSzBase + (v * s + p) * 2 + o]` equals `sz`. -/
private def layerMatchCount (c : PathCtx) (mem : ℕ → ℕ) (sz : ℕ) : ℕ :=
  ∑ v ∈ Finset.range c.s, ∑ p ∈ Finset.range c.s,
    ((if mem (c.compSzBase + (v * c.s + p) * 2) = sz then 1 else 0) +
     (if mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz then 1 else 0))

private theorem sum_layerMatchCount_le (c : PathCtx) (mem : ℕ → ℕ) :
    ∑ sz ∈ Finset.range c.s, layerMatchCount c mem sz ≤ 2 * (c.s * c.s) := by
  unfold layerMatchCount
  rw [Finset.sum_comm]
  have h1 : ∀ v ∈ Finset.range c.s,
      ∑ sz ∈ Finset.range c.s, ∑ p ∈ Finset.range c.s,
        ((if mem (c.compSzBase + (v * c.s + p) * 2) = sz then 1 else 0) +
         (if mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz then 1 else 0)) ≤ 2 * c.s := by
    intro v _
    rw [Finset.sum_comm]
    have h2 : ∀ p ∈ Finset.range c.s,
        ∑ sz ∈ Finset.range c.s,
          ((if mem (c.compSzBase + (v * c.s + p) * 2) = sz then 1 else 0) +
           (if mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz then 1 else 0)) ≤ 2 := by
      intro p _
      rw [Finset.sum_add_distrib]
      have hsingle : ∀ a : ℕ, ∑ sz ∈ Finset.range c.s, (if a = sz then 1 else 0) ≤ 1 := by
        intro a
        by_cases ha : a ∈ Finset.range c.s
        · rw [Finset.sum_ite_eq _ a (fun _ => 1)]; simp only [ha, ↓reduceIte]; exact le_rfl
        · rw [Finset.sum_ite_eq _ a (fun _ => 1)]
          simp only [ha, ↓reduceIte]; exact Nat.zero_le 1
      exact Nat.add_le_add (hsingle _) (hsingle _)
    exact (Finset.sum_le_sum h2).trans (by simp [Nat.mul_comm])
  exact (Finset.sum_le_sum h1).trans (by simp; nlinarith)

private theorem dpRelaxWrite_frame {c : PathCtx} {v p o dcur w q o' : ℕ}
    (hw : w < c.s) (hq : q < c.s) (ho' : o' < 2) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxWrite ((c, v, p, o, dcur), (w, q, o')))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxWrite; dsimp only
  rw [clientState_bind_read, clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind_write, clientState_write]
      have h1 := List.mul_add_lt_sq hw hq
      have hlo := c.layout_spec
      refine ⟨rfl, fun a ha => ?_⟩
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩
  · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩

private theorem dpRelaxWInner_frame {c : PathCtx} {v p o dcur w q : ℕ}
    (hw : w < c.s) (hq : q < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxWInner ((c, v, p, o, dcur), (w, q)))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxWInner; dsimp only
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs with hlbl
    · exact dpRelaxWrite_frame hw hq (by omega) s
    · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩
  · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩

theorem dpRelaxWStep_frame {c : PathCtx} {rho v p o dcur w : ℕ}
    (hrho : rho < c.s) (hw : w < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxWStep ((c, rho, v, p, o, dcur), w))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxWStep; dsimp only
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs with hd
    · rw [clientState_bind, clientState_pure]
      exact dpRelaxWInner_frame hw (by omega) s
    · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩
  · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩

theorem dpRelaxSlot_frame {c : PathCtx} {rho sz v p o : ℕ} (hrho : rho < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxSlot ((c, rho, sz, v, p), o))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxSlot; dsimp only
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind_read]; split_ifs
    · rw [clientState_bind, clientState_pure]
      have hinv := iterate_invariant_of dpRelaxWStep
        (c, rho, v, p, o, s.mem (c.dpDistBase + (v * c.s + p) * 2 + o))
        (fun rem (w : ℕ) t => w + rem = c.s ∧ t.frontier = s.frontier ∧
          ∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → t.mem a = s.mem a)
        (fun rem w t ⟨hsum, hfr, hframe⟩ => by
          have hf := dpRelaxWStep_frame (v := v) (p := p) (o := o)
            (dcur := s.mem (c.dpDistBase + (v * c.s + p) * 2 + o)) hrho (by omega : w < c.s) t
          rw [dpRelaxWStep_result]
          exact ⟨by omega, hf.1.trans hfr, fun a ha => (hf.2 a ha).trans (hframe a ha)⟩)
        (n := c.s) (a := 0) (s := s) ⟨Nat.zero_add _, rfl, fun _ _ => rfl⟩
      exact ⟨hinv.2.1, hinv.2.2⟩
    · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩
  · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩

theorem dpRelaxPStep_frame {c : PathCtx} {rho sz v p : ℕ} (hrho : rho < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxPStep ((c, rho, sz, v), p))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxPStep; dsimp only
  rw [clientState_bind_read]; split_ifs
  · rw [clientState_bind, clientState_bind, clientState_pure]
    have h0 := dpRelaxSlot_frame (sz := sz) (v := v) (p := p) (o := 0) hrho s
    have h1 := dpRelaxSlot_frame (sz := sz) (v := v) (p := p) (o := 1) hrho
      ((Memory.spec 0).clientState s (dpRelaxSlot ((c, rho, sz, v, p), 0)))
    exact ⟨h1.1.trans h0.1, fun a ha => (h1.2 a ha).trans (h0.2 a ha)⟩
  · rw [clientState_pure]; exact ⟨rfl, fun _ _ => rfl⟩

theorem dpRelaxVStep_frame {c : PathCtx} {rho sz v : ℕ} (hrho : rho < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxVStep ((c, rho, sz), v))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxVStep; dsimp only
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of dpRelaxPStep (c, rho, sz, v)
    (fun _ (p : ℕ) t => t.frontier = s.frontier ∧
      ∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → t.mem a = s.mem a)
    (fun _ p t ⟨hfr, hframe⟩ => by
      have hf := dpRelaxPStep_frame (sz := sz) (v := v) (p := p) hrho t
      exact ⟨hf.1.trans hfr, fun a ha => (hf.2 a ha).trans (hframe a ha)⟩)
    (n := rho) (a := 1) (s := s) ⟨rfl, fun _ _ => rfl⟩
  exact hinv

theorem dpRelaxSzStep_frame {c : PathCtx} {rho sz : ℕ} (hrho : rho < c.s) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (dpRelaxSzStep ((c, rho), sz))
    s'.frontier = s.frontier ∧
      (∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → s'.mem a = s.mem a) := by
  unfold dpRelaxSzStep; dsimp only
  rw [clientState_bind, clientState_pure]
  have hinv := iterate_invariant_of dpRelaxVStep (c, rho, sz)
    (fun _ (v : ℕ) t => t.frontier = s.frontier ∧
      ∀ a, (a < c.dpDistBase ∨ c.outBase ≤ a) → t.mem a = s.mem a)
    (fun _ v t ⟨hfr, hframe⟩ => by
      have hf := dpRelaxVStep_frame (sz := sz) (v := v) hrho t
      exact ⟨hf.1.trans hfr, fun a ha => (hf.2 a ha).trans (hframe a ha)⟩)
    (n := c.s) (a := 0) (s := s) ⟨rfl, fun _ _ => rfl⟩
  exact hinv

private theorem memoryCost_dpRelaxWrite_le (c : PathCtx) (v p o dcur w q o' : ℕ)
    (s : Memory.State) :
    memoryCost (dpRelaxWrite ((c, v, p, o, dcur), (w, q, o'))) s ≤ 5 := by
  unfold dpRelaxWrite; dsimp only
  refine (memoryCost_read_bind_le fun _ _ =>
    (memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 3)
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le (k := 2)
            (memoryCost_write_bind_le fun _ _ => (memoryCost_write _ _ _).le)
            ((memoryCost_pure _ _).le.trans (Nat.zero_le 2)))
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 3)))).trans (by omega)

private theorem memoryCost_dpRelaxWInner_le (c : PathCtx) (v p o dcur w q : ℕ)
    (s : Memory.State) :
    memoryCost (dpRelaxWInner ((c, v, p, o, dcur), (w, q))) s ≤ 7 := by
  unfold dpRelaxWInner; dsimp only
  refine (memoryCost_read_bind_le fun _ _ =>
    memoryCost_ite_le (k := 6)
      (memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (k := 5)
          (memoryCost_dpRelaxWrite_le c v p o dcur w q _ _)
          ((memoryCost_pure _ _).le.trans (Nat.zero_le 5)))
      ((memoryCost_pure _ _).le.trans (Nat.zero_le 6))).trans (by omega)

private theorem memoryCost_dpRelaxWStep_le (c : PathCtx) (rho v p o dcur w : ℕ)
    (s : Memory.State) :
    memoryCost (dpRelaxWStep ((c, rho, v, p, o, dcur), w)) s ≤ 9 := by
  unfold dpRelaxWStep; dsimp only
  refine (memoryCost_read_bind_le fun _ _ =>
    memoryCost_ite_le (k := 8)
      (memoryCost_read_bind_le fun _ _ =>
        memoryCost_ite_le (k := 7)
          (memoryCost_bind_le (memoryCost_dpRelaxWInner_le c v p o dcur w _ _)
            fun _ _ => (memoryCost_pure _ _).le)
          ((memoryCost_pure _ _).le.trans (Nat.zero_le 7)))
      ((memoryCost_pure _ _).le.trans (Nat.zero_le 8))).trans (by omega)

private theorem memoryCost_dpRelaxSlot_le (c : PathCtx) (rho sz v p o : ℕ) (s : Memory.State) :
    memoryCost (dpRelaxSlot ((c, rho, sz, v, p), o)) s ≤
      2 + if s.mem (c.compSzBase + (v * c.s + p) * 2 + o) = sz then 9 * c.s else 0 := by
  unfold dpRelaxSlot; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs with hsz
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have h1 := memoryCost_iterate_le_of dpRelaxWStep 9
        (c, rho, v, p, o, s.mem (c.dpDistBase + (v * c.s + p) * 2 + o))
        (fun w t => memoryCost_dpRelaxWStep_le c rho v p o _ w t) c.s 0 s
      omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

theorem memoryCost_dpInitProg_le {c : PathCtx} {rho : ℕ} (hrho : rho < c.s)
    (s : Memory.State) :
    memoryCost (dpInitProg (c, rho)) s ≤ 9 * (c.s * c.s) := by
  have hsl : ∀ v p o t, memoryCost (dpSeedSlot ((c, v, p), o)) t ≤ 2 := fun _ _ _ _ => by
    unfold dpSeedSlot; dsimp only
    exact (memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 1) (memoryCost_write _ _ _).le
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  have hp : ∀ v p t, memoryCost (dpSeedPStep ((c, v), p)) t ≤ 5 := fun v p t => by
    unfold dpSeedPStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have h0 := hsl v p 0 t
      have h1 := hsl v p 1 ((Memory.spec 0).clientState t (dpSeedSlot ((c, v, p), 0)))
      omega
    · rw [memoryCost_pure]; omega
  have hv : ∀ v t, memoryCost (dpSeedVStep ((c, rho), v)) t ≤ 5 * c.s := fun v t => by
    unfold dpSeedVStep
    exact (memoryCost_bind_le
      (memoryCost_iterate_le_of dpSeedPStep 5 (c, v) (hp v) rho 1 t)
      fun _ _ => (memoryCost_pure _ _).le).trans (by nlinarith)
  unfold dpInitProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
  set s1 := (Memory.spec 0).clientState s
    (fillRangeProg ((c.dpDistBase, c.s * c.s + 1), 2 * (c.s * c.s)))
  set s2 := (Memory.spec 0).clientState s1
    (fillRangeProg ((c.dpPredBase, 2 * (c.s * c.s)), 2 * (c.s * c.s)))
  have h1 := memoryCost_fillRangeProg_le c.dpDistBase (c.s * c.s + 1) (2 * (c.s * c.s)) s
  have h2 := memoryCost_fillRangeProg_le c.dpPredBase (2 * (c.s * c.s)) (2 * (c.s * c.s)) s1
  have h3 := memoryCost_iterate_le_of dpSeedVStep (5 * c.s) (c, rho) hv c.s 0 s2
  nlinarith

theorem memoryCost_dpRelaxProg_le {c : PathCtx} {rho : ℕ} (hrho : rho < c.s)
    (s : Memory.State) :
    memoryCost (dpRelaxProg (c, rho)) s ≤ 23 * (c.s * c.s * c.s) := by
  have hcomp_lt : ∀ v < c.s, ∀ p < c.s, ∀ b < 2,
      c.compSzBase + (v * c.s + p) * 2 + b < c.dpDistBase := fun v hv p hp b hb => by
    have h1 := List.mul_add_lt_sq hv hp
    have := c.layout_spec; omega
  have hP_cost : ∀ (sz v : ℕ) (hv : v < c.s) (rem p : ℕ) (t : Memory.State),
      1 ≤ p → p + rem = rho + 1 →
      memoryCost (iterate dpRelaxPStep (c, rho, sz, v) rem p) t ≤
        5 * rem + 9 * c.s * ∑ k ∈ Finset.Ico p (p + rem),
          ((if t.mem (c.compSzBase + (v * c.s + k) * 2) = sz then 1 else 0) +
           (if t.mem (c.compSzBase + (v * c.s + k) * 2 + 1) = sz then 1 else 0)) := by
    intro sz v hv rem
    induction rem with
    | zero => intro p t _ _; simp [iterate]
    | succ r ih =>
      intro p t hp1 hsum
      have hp_lt : p < c.s := by omega
      change memoryCost (dpRelaxPStep ((c, rho, sz, v), p) >>=
        iterate dpRelaxPStep (c, rho, sz, v) r) t ≤ _
      rw [memoryCost_bind', dpRelaxPStep_result]
      have hstep : memoryCost (dpRelaxPStep ((c, rho, sz, v), p)) t ≤
          5 + 9 * c.s *
            ((if t.mem (c.compSzBase + (v * c.s + p) * 2) = sz then 1 else 0) +
             (if t.mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz then 1 else 0)) := by
        unfold dpRelaxPStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        by_cases hkap : t.mem (c.kappaBase + v * c.s + p) ≤ 2
        · simp only [hkap, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
          have hc0 := memoryCost_dpRelaxSlot_le c rho sz v p 0 t
          have hf0 := dpRelaxSlot_frame (sz := sz) (v := v) (p := p) (o := 0) hrho t
          have hc1 := memoryCost_dpRelaxSlot_le c rho sz v p 1
            ((Memory.spec 0).clientState t (dpRelaxSlot ((c, rho, sz, v, p), 0)))
          rw [hf0.2 _ (Or.inl (hcomp_lt v hv p hp_lt 1 (by omega)))] at hc1
          rw [Nat.add_zero] at hc0
          by_cases h0 : t.mem (c.compSzBase + (v * c.s + p) * 2) = sz <;>
            by_cases h1 : t.mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz <;>
            simp only [h0, h1, ↓reduceIte] at hc0 hc1 ⊢ <;> omega
        · simp only [hkap, ↓reduceIte]; rw [memoryCost_pure]; omega
      set t1 := (Memory.spec 0).clientState t (dpRelaxPStep ((c, rho, sz, v), p))
      have hf1 := dpRelaxPStep_frame (sz := sz) (v := v) (p := p) hrho t
      have hrec := ih (p + 1) t1 (by omega) (by omega)
      have hsum_eq : ∑ k ∈ Finset.Ico (p + 1) (p + 1 + r),
          ((if t1.mem (c.compSzBase + (v * c.s + k) * 2) = sz then 1 else 0) +
           (if t1.mem (c.compSzBase + (v * c.s + k) * 2 + 1) = sz then 1 else 0)) =
          ∑ k ∈ Finset.Ico (p + 1) (p + 1 + r),
          ((if t.mem (c.compSzBase + (v * c.s + k) * 2) = sz then 1 else 0) +
           (if t.mem (c.compSzBase + (v * c.s + k) * 2 + 1) = sz then 1 else 0)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < c.s := by simp only [Finset.mem_Ico] at hk; omega
        have h0 := hcomp_lt v hv k hk_lt 0 (by omega); rw [Nat.add_zero] at h0
        rw [hf1.2 _ (Or.inl h0), hf1.2 _ (Or.inl (hcomp_lt v hv k hk_lt 1 (by omega)))]
      rw [hsum_eq] at hrec
      have hico : Finset.Ico p (p + (r + 1)) = insert p (Finset.Ico (p + 1) (p + 1 + r)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.mul_add (9 * c.s)]
      omega
  have hV_cost : ∀ (sz : ℕ) (rem v : ℕ) (t : Memory.State), v + rem = c.s →
      memoryCost (iterate dpRelaxVStep (c, rho, sz) rem v) t ≤
        5 * rem * c.s + 9 * c.s * ∑ u ∈ Finset.Ico v (v + rem), ∑ p ∈ Finset.range c.s,
          ((if t.mem (c.compSzBase + (u * c.s + p) * 2) = sz then 1 else 0) +
           (if t.mem (c.compSzBase + (u * c.s + p) * 2 + 1) = sz then 1 else 0)) := by
    intro sz rem
    induction rem with
    | zero => intro v t _; simp [iterate]
    | succ r ih =>
      intro v t hsum
      have hv_lt : v < c.s := by omega
      change memoryCost (dpRelaxVStep ((c, rho, sz), v) >>=
        iterate dpRelaxVStep (c, rho, sz) r) t ≤ _
      rw [memoryCost_bind', dpRelaxVStep_result]
      have hst_cost : memoryCost (dpRelaxVStep ((c, rho, sz), v)) t ≤
          5 * c.s + 9 * c.s * ∑ p ∈ Finset.range c.s,
            ((if t.mem (c.compSzBase + (v * c.s + p) * 2) = sz then 1 else 0) +
             (if t.mem (c.compSzBase + (v * c.s + p) * 2 + 1) = sz then 1 else 0)) := by
        unfold dpRelaxVStep; dsimp only
        rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hp_c := hP_cost sz v hv_lt rho 1 t le_rfl (by omega)
        have hsub : Finset.Ico 1 (1 + rho) ⊆ Finset.range c.s := fun k hk => by
          simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        have hsum_le := Finset.sum_le_sum_of_subset hsub
          (f := fun k => (if t.mem (c.compSzBase + (v * c.s + k) * 2) = sz then 1 else 0) +
            (if t.mem (c.compSzBase + (v * c.s + k) * 2 + 1) = sz then 1 else 0))
        have hmul_le := Nat.mul_le_mul_left (9 * c.s) hsum_le
        omega
      set t1 := (Memory.spec 0).clientState t (dpRelaxVStep ((c, rho, sz), v))
      have hf1 := dpRelaxVStep_frame (sz := sz) (v := v) hrho t
      have hrec := ih (v + 1) t1 (by omega)
      have hsum_eq : ∑ u ∈ Finset.Ico (v + 1) (v + 1 + r), ∑ p ∈ Finset.range c.s,
          ((if t1.mem (c.compSzBase + (u * c.s + p) * 2) = sz then 1 else 0) +
           (if t1.mem (c.compSzBase + (u * c.s + p) * 2 + 1) = sz then 1 else 0)) =
          ∑ u ∈ Finset.Ico (v + 1) (v + 1 + r), ∑ p ∈ Finset.range c.s,
          ((if t.mem (c.compSzBase + (u * c.s + p) * 2) = sz then 1 else 0) +
           (if t.mem (c.compSzBase + (u * c.s + p) * 2 + 1) = sz then 1 else 0)) := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun p hp => ?_
        have hu_lt : u < c.s := by simp only [Finset.mem_Ico] at hu; omega
        have hp_lt : p < c.s := Finset.mem_range.mp hp
        have h0 := hcomp_lt u hu_lt p hp_lt 0 (by omega); rw [Nat.add_zero] at h0
        rw [hf1.2 _ (Or.inl h0), hf1.2 _ (Or.inl (hcomp_lt u hu_lt p hp_lt 1 (by omega)))]
      rw [hsum_eq] at hrec
      have hico : Finset.Ico v (v + (r + 1)) = insert v (Finset.Ico (v + 1) (v + 1 + r)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.mul_add (9 * c.s)]
      nlinarith
  have hSz_cost : ∀ (rem sz : ℕ) (t : Memory.State), sz + rem = c.s →
      memoryCost (iterate dpRelaxSzStep (c, rho) rem sz) t ≤
        5 * rem * (c.s * c.s) + 9 * c.s * ∑ k ∈ Finset.Ico sz (sz + rem),
          layerMatchCount c t.mem k := by
    intro rem
    induction rem with
    | zero => intro sz t _; simp [iterate]
    | succ r ih =>
      intro sz t hsum
      change memoryCost (dpRelaxSzStep ((c, rho), sz) >>=
        iterate dpRelaxSzStep (c, rho) r) t ≤ _
      rw [memoryCost_bind', dpRelaxSzStep_result]
      have hst_cost : memoryCost (dpRelaxSzStep ((c, rho), sz)) t ≤
          5 * (c.s * c.s) + 9 * c.s * layerMatchCount c t.mem sz := by
        unfold dpRelaxSzStep; dsimp only
        rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hvc := hV_cost sz c.s 0 t (Nat.zero_add _)
        have hico0 : Finset.Ico 0 (0 + c.s) = Finset.range c.s := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_range]; omega
        rw [hico0] at hvc; dsimp only [layerMatchCount]; nlinarith
      set t1 := (Memory.spec 0).clientState t (dpRelaxSzStep ((c, rho), sz))
      have hf1 := dpRelaxSzStep_frame (sz := sz) hrho t
      have hrec := ih (sz + 1) t1 (by omega)
      have hsum_eq : ∑ k ∈ Finset.Ico (sz + 1) (sz + 1 + r), layerMatchCount c t1.mem k =
          ∑ k ∈ Finset.Ico (sz + 1) (sz + 1 + r), layerMatchCount c t.mem k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold layerMatchCount
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun p hp => ?_
        have hu_lt := Finset.mem_range.mp hu; have hp_lt := Finset.mem_range.mp hp
        have h0 := hcomp_lt u hu_lt p hp_lt 0 (by omega); rw [Nat.add_zero] at h0
        rw [hf1.2 _ (Or.inl h0), hf1.2 _ (Or.inl (hcomp_lt u hu_lt p hp_lt 1 (by omega)))]
      rw [hsum_eq] at hrec
      have hico : Finset.Ico sz (sz + (r + 1)) = insert sz (Finset.Ico (sz + 1) (sz + 1 + r)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.mul_add (9 * c.s)]
      nlinarith
  unfold dpRelaxProg; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  have hall := hSz_cost c.s 0 s (Nat.zero_add _)
  have hico0 : Finset.Ico 0 (0 + c.s) = Finset.range c.s := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [hico0] at hall
  have hmul := Nat.mul_le_mul_left (9 * c.s) (sum_layerMatchCount_le c s.mem)
  nlinarith

/-- Valid history for `dpInitProg` under `PathCtxFits w c` and `rho < c.s`. -/
theorem validHistory_dpInitProg {w rho : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c) (hrho : rho < c.s)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dpInitProg (c, rho))) := by
  have hlo := c.layout_spec
  have hfit_s : Fits w c.s := hfit.2.of_le (by omega)
  have hfit_inf : Fits w (c.s * c.s + 1) := hfit.2.of_le (by omega)
  have hfit_pred : Fits w (2 * (c.s * c.s)) := hfit.2.of_le (by omega)
  unfold dpInitProg; dsimp only
  have hv1 := validHistory_fillRangeProg (base := c.dpDistBase) (val := c.s * c.s + 1)
    (len := 2 * (c.s * c.s)) hwf (by omega) hfit_inf
  refine validHistory_bind_step hv1 ?_
  rw [clientState_width]
  set s1 := (Memory.spec 0).clientState s
    (fillRangeProg ((c.dpDistBase, c.s * c.s + 1), 2 * (c.s * c.s)))
  have hfr1 : c.wsBase + pathScratch c.s ≤ s1.frontier := by
    rw [(fillRangeProg_spec _ _ _ s).1]; exact hfr
  have hv2 := validHistory_fillRangeProg (base := c.dpPredBase) (val := 2 * (c.s * c.s))
    (len := 2 * (c.s * c.s)) (s := s1) (wellFormed_clientState hwf hv1) (by omega) hfit_pred
  refine validHistory_bind_step hv2 ?_
  rw [clientState_width]
  set s2 := (Memory.spec 0).clientState s1
    (fillRangeProg ((c.dpPredBase, 2 * (c.s * c.s)), 2 * (c.s * c.s)))
  have hfr2 : c.wsBase + pathScratch c.s ≤ s2.frontier := by
    rw [(fillRangeProg_spec _ _ _ s1).1]; exact hfr1
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + pathScratch c.s ≤ t.frontier)
      c.s 0 (fun v hv t ht => ⟨?_, dpSeedVStep_result c rho v t⟩)
      ⟨wellFormed_clientState (wellFormed_clientState hwf hv1) hv2, hfr2⟩)
    (validHistory_pure _ _ _)
  unfold dpSeedVStep; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
      rho 1 (fun p hp u hu => ⟨?_, dpSeedPStep_result c v p u⟩) ht)
    (validHistory_pure _ _ _)
  have hp_lt : p < c.s := by omega
  have hv_ss : ∀ (o : ℕ) (ho : o < 2) (y : Memory.State),
      c.wsBase + pathScratch c.s ≤ y.frontier →
      (Memory.spec w).ValidHistory y
        ((Memory.spec w).clientHistory y (dpSeedSlot ((c, v, p), o))) :=
    fun o ho y hfry => by
      unfold dpSeedSlot; dsimp only
      refine validHistory_read_bind (c.compSz_lt_fr hfry (by omega) hp_lt ho) ?_
      split_ifs
      · exact validHistory_write (c.dpDist_lt_fr hfry (by omega) hp_lt ho)
          (hfit_s.of_le (by omega))
      · exact validHistory_pure _ _ _
  unfold dpSeedPStep; dsimp only
  refine validHistory_read_bind (c.kappa_lt_fr hu.2 (by omega) hp_lt) ?_
  split_ifs
  · refine validHistory_bind_step (hv_ss 0 (by omega) u hu.2) ?_
    rw [clientState_width]
    have hfr0 : c.wsBase + pathScratch c.s ≤
        ((Memory.spec 0).clientState u (dpSeedSlot ((c, v, p), 0))).frontier := by
      rw [dpSeedSlot_eval]; split_ifs <;> exact hu.2
    exact validHistory_bind_step (hv_ss 1 (by omega) _ hfr0) (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

/-- Valid history for `dpRelaxProg` under `PathCtxFits w c` and `rho < c.s`. -/
theorem validHistory_dpRelaxProg {w rho : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c) (hrho : rho < c.s)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dpRelaxProg (c, rho))) := by
  have hlo := c.layout_spec
  have hfit_pred : Fits w (2 * (c.s * c.s)) := hfit.2.of_le (by omega)
  have hfit_cand : ∀ a b, a ≤ c.s * c.s → b < c.s → Fits w (a + b) := fun a b ha hb =>
    hfit.2.of_le (by omega)
  unfold dpRelaxProg; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + pathScratch c.s ≤ u.frontier)
      c.s 0 (fun sz hsz u hu => ⟨?_, dpRelaxSzStep_result c rho sz u⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  unfold dpRelaxSzStep; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun m => Memory.WellFormed w m ∧ c.wsBase + pathScratch c.s ≤ m.frontier)
      c.s 0 (fun v hv m hm => ⟨?_, dpRelaxVStep_result c rho sz v m⟩) hu)
    (validHistory_pure _ _ _)
  unfold dpRelaxVStep; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun x => Memory.WellFormed w x ∧ c.wsBase + pathScratch c.s ≤ x.frontier)
      rho 1 (fun p hp x hx => ⟨?_, dpRelaxPStep_result c rho sz v p x⟩) hm)
    (validHistory_pure _ _ _)
  have hp_lt : p < c.s := by omega
  have hv_slot : ∀ (o : ℕ) (ho : o < 2) (y : Memory.State),
      Memory.WellFormed w y → c.wsBase + pathScratch c.s ≤ y.frontier →
      (Memory.spec w).ValidHistory y
        ((Memory.spec w).clientHistory y (dpRelaxSlot ((c, rho, sz, v, p), o))) := by
    intro o ho y hwfy hfry
    unfold dpRelaxSlot; dsimp only
    refine validHistory_read_bind (c.compSz_lt_fr hfry (by omega) hp_lt ho) ?_
    split_ifs
    · refine validHistory_read_bind (c.dpDist_lt_fr hfry (by omega) hp_lt ho) ?_
      split_ifs with hdcur
      · refine validHistory_bind_step
          (validHistory_iterate_nat
            (Inv := fun z => Memory.WellFormed w z ∧ c.wsBase + pathScratch c.s ≤ z.frontier)
            c.s 0 (fun wIdx hwIdx z hz => ⟨?_, dpRelaxWStep_result c rho v p o _ wIdx z⟩)
            ⟨hwfy, hfry⟩)
          (validHistory_pure _ _ _)
        unfold dpRelaxWStep; dsimp only
        have hw_lt : wIdx < c.s := by omega
        refine validHistory_read_bind (c.compLbl_lt_fr hz.2 (by omega) hp_lt hw_lt) ?_
        split_ifs
        · refine validHistory_read_bind (c.dist_lt_fr hz.2 (by omega) hw_lt) ?_
          split_ifs with hd
          · have hq_lt : z.mem (c.distBase + v * c.s + wIdx) - p - 1 < c.s := by omega
            refine validHistory_bind_step ?_ (validHistory_pure _ _ _)
            unfold dpRelaxWInner; dsimp only
            refine validHistory_read_bind (c.kappa_lt_fr hz.2 hw_lt hq_lt) ?_
            split_ifs
            · refine validHistory_read_bind (c.compLbl_lt_fr hz.2 hw_lt hq_lt (by omega)) ?_
              split_ifs with hl
              · have ho'_lt : z.mem (c.compLblBase + (wIdx * c.s +
                    (z.mem (c.distBase + v * c.s + wIdx) - p - 1)) * c.s + v) - 1 < 2 := by omega
                unfold dpRelaxWrite; dsimp only
                refine validHistory_read_bind
                  (c.req_lt_fr hz.2 (by omega) hp_lt (by omega) hw_lt) ?_
                refine validHistory_read_bind
                  (c.req_lt_fr hz.2 hw_lt hq_lt ho'_lt (by omega)) ?_
                split_ifs
                · refine validHistory_read_bind (c.dpDist_lt_fr hz.2 hw_lt hq_lt ho'_lt) ?_
                  split_ifs
                  · have hslot_lt : (v * c.s + p) * 2 + o < 2 * (c.s * c.s) := by
                      have := List.mul_add_lt_sq (by omega : v < c.s) hp_lt; omega
                    exact validHistory_write_bind (c.dpDist_lt_fr hz.2 hw_lt hq_lt ho'_lt)
                      (hfit_cand _ _ hdcur hq_lt)
                      (validHistory_write (c.dpPred_lt_fr hz.2 hw_lt hq_lt ho'_lt)
                        (hfit_pred.of_le (by omega)))
                  · exact validHistory_pure _ _ _
                · exact validHistory_pure _ _ _
              · exact validHistory_pure _ _ _
            · exact validHistory_pure _ _ _
          · exact validHistory_pure _ _ _
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  unfold dpRelaxPStep; dsimp only
  refine validHistory_read_bind (c.kappa_lt_fr hx.2 (by omega) hp_lt) ?_
  split_ifs
  · have hv0 := hv_slot 0 (by omega) x hx.1 hx.2
    refine validHistory_bind_step hv0 ?_
    rw [clientState_width]
    exact validHistory_bind_step
      (hv_slot 1 (by omega) _ (wellFormed_clientState hx.1 hv0)
        (hx.2.trans (Memory.frontier_le_clientState (w := 0) _ _)))
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

end Phase4InitRelaxCostAndValidity

end Papers.arxiv_2605_20526
