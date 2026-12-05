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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.UndirDFSPure
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Undirected Multigraph DFS (`undirDfsProg`)

Word-RAM implementation of the explicit-stack iterative undirected DFS (`UndirDFSPure`) over an
incidence CSR `UndirIncAt U incOffB incNbrB incEidB`, running in `O(n + m)` time and allocating
`7 * n + m` words (`stkVB`, `stkIdxB`, `tinB`, `toutB`, `parB`, `parEdgeB`, `preB`, `isTreeB`).

Reused by both Engine 3a (`ThreeECCProg`) and Step 3 of Engine 3c (`IsolatedSCCProg`).

## Main definitions

* `Papers.«arxiv-2605.13074».undirDfsSpace`: exact workspace allocation `7 * n + m`.
* `Papers.«arxiv-2605.13074».undirDfsProg`: linear-time undirected DFS `Memory.Prog`.

## Main results

* `Papers.«arxiv-2605.13074».undirDfsProg_spec`: produces a certified `DFSTree U` matching
  `tinB`, `toutB`, `parB`, `parEdgeB`, `preB`, and `isTreeB` in `O(n + m)` time.
* `Papers.«arxiv-2605.13074».undirDfsProg_realizes`: `Basis.exact` realization certificate with
  zero absorbed local work.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Workspace size allocated internally by `undirDfsProg`: `7 * n + m` words. -/
@[expose] def undirDfsSpace (n m : ℕ) : ℕ := 7 * n + m

/-! ### Explicit-stack DFS step and loop -/

/-- Single stack-machine step of the iterative undirected multigraph DFS. -/
def undirDfsStep :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) →
      Memory.Prog (ℕ × ℕ)
  | (((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
      ((parEdgeB, preB), (isTreeB, n))), (sp, timer)) => do
    let top := sp - 1
    let u ← Memory.read (stkVB + top)
    let idx ← Memory.read (stkIdxB + top)
    let j0 ← Memory.read (incOffB + u)
    let j1 ← Memory.read (incOffB + u + 1)
    let pos := j0 + idx
    if pos < j1 then
      let v ← Memory.read (incNbrB + pos)
      let e ← Memory.read (incEidB + pos)
      let tv ← Memory.read (tinB + v)
      Memory.write (stkIdxB + top) (idx + 1)
      if tv < n then
        pure (sp, timer)
      else
        Memory.write (tinB + v) timer
        Memory.write (parB + v) u
        Memory.write (parEdgeB + v) e
        Memory.write (preB + timer) v
        Memory.write (isTreeB + e) 1
        Memory.write (stkVB + sp) v
        Memory.write (stkIdxB + sp) 0
        pure (sp + 1, timer + 1)
    else
      Memory.write (toutB + u) timer
      pure (top, timer)

/-- Realization precondition for `undirDfsStep`. -/
@[expose] def undirDfsSafe (w : ℕ)
    (d : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
      ((parEdgeB, preB), (isTreeB, _n))), (sp, timer)) := d
  let top := sp - 1
  let u := s.mem (stkVB + top)
  let idx := s.mem (stkIdxB + top)
  let j0 := s.mem (incOffB + u)
  let j1 := s.mem (incOffB + u + 1)
  let pos := j0 + idx
  1 ≤ sp ∧ Fits w (stkVB + sp) ∧ Fits w (stkIdxB + sp) ∧ Fits w (incOffB + u + 1) ∧
  Fits w pos ∧ Fits w (toutB + u) ∧ Fits w (sp + 1) ∧ Fits w (timer + 1) ∧ Fits w 1 ∧
  (pos < j1 →
    let v := s.mem (incNbrB + pos)
    let e := s.mem (incEidB + pos)
    Fits w (incNbrB + pos) ∧ Fits w (incEidB + pos) ∧ Fits w (tinB + v) ∧
    Fits w (idx + 1) ∧ Fits w (parB + v) ∧ Fits w (parEdgeB + v) ∧
    Fits w (preB + timer) ∧ Fits w (isTreeB + e))

theorem undirDfsStep_realizes :
    Realizes .exact undirDfsStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) undirDfsSafe (fun _ _ => 0) := by
  unfold undirDfsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨ioB, inB⟩, ⟨ieB, svB⟩⟩, ⟨⟨siB, tiB⟩, ⟨toB, pB⟩⟩⟩,
      ⟨⟨peB, prB⟩, ⟨itB, n⟩⟩⟩, ⟨sp, tm⟩⟩
    dsimp only [undirDfsSafe] at *
    obtain ⟨hsp1, hsv, hsi, hio, hpos, hto, hsp', htm', hf1, hlt⟩ := h
    first
    | exact hsp1
    | exact hsv.of_le (by omega)
    | exact hsi.of_le (by omega)
    | exact hio.of_le (by omega)
    | exact hpos
    | exact hto
    | exact hsp'
    | exact htm'
    | exact (hlt (by assumption)).1
    | exact (hlt (by assumption)).2.1
    | exact (hlt (by assumption)).2.2.1
    | exact (hlt (by assumption)).2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.2)

theorem memoryCost_undirDfsStep_le
    (x : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (undirDfsStep x) s ∧ memoryCost (undirDfsStep x) s ≤ 15 := by
  rcases x with ⟨⟨⟨⟨⟨ioB, inB⟩, ⟨ieB, svB⟩⟩, ⟨⟨siB, tiB⟩, ⟨toB, pB⟩⟩⟩,
    ⟨⟨peB, prB⟩, ⟨itB, n⟩⟩⟩, ⟨sp, tm⟩⟩
  unfold undirDfsStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write]
    split_ifs
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega

/-- Iterated stack-machine loop performing undirected multigraph DFS. -/
@[expose] def undirDfsLoopProg :
    (((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) →
      Memory.Prog (ℕ × ℕ)
  | (env, steps) =>
    boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep env steps (1, 1)

theorem undirDfsLoopProg_realizes :
    Realizes .exact undirDfsLoopProg
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
        ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        Fits w 1 ∧
        whileSafe (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep undirDfsSafe w
          d.1 d.2 (1, 1) s)
      (fun _ _ => 0) := by
  unfold undirDfsLoopProg
  have hpos : ∀ x s, 1 ≤ memoryCost (undirDfsStep x) s := fun x s =>
    (memoryCost_undirDfsStep_le x s).1
  realize [undirDfsStep_realizes, hpos]
  · exact h.1
  · intro _
    rcases d with ⟨⟨⟨⟨⟨ioB, inB⟩, ⟨ieB, svB⟩⟩, ⟨⟨siB, tiB⟩, ⟨toB, pB⟩⟩⟩,
      ⟨⟨peB, prB⟩, ⟨itB, n⟩⟩⟩, steps⟩
    exact whileSafe_mono (s₁ := undirDfsSafe)
      (s₂ := fun w x s => undirDfsSafe w
        ((((((ioB, inB), (ieB, svB)), ((siB, tiB), (toB, pB))), ((peB, prB), (itB, n))),
          (x.2.1, x.2.2))) s) (fun _ _ hs => hs) h.2

/-! ### Memory correspondence invariant for `UDfsState` -/

/-- Exact memory encoding of a pure `UDfsState U` inside `[base, base + 7 * U.n + U.m)`. -/
@[expose] def UDfsMemAt (U : MultiGraph) (hn : 0 < U.n) (base : ℕ) (st : UDfsState U)
    (mem : ℕ → ℕ) : Prop :=
  let stkVB := base
  let stkIdxB := base + U.n
  let tinB := base + 2 * U.n
  let toutB := base + 3 * U.n
  let parB := base + 4 * U.n
  let parEdgeB := base + 5 * U.n
  let preB := base + 6 * U.n
  let isTreeB := base + 7 * U.n
  (∀ d (hd : d < st.stk.length),
    mem (stkVB + d) = (st.stk[st.stk.length - 1 - d]'(by omega)).1.val ∧
    mem (stkIdxB + d) = (st.stk[st.stk.length - 1 - d]'(by omega)).2) ∧
  (∀ v : Fin U.n, mem (tinB + v.val) = if v ∈ st.vis then st.tin v else U.n) ∧
  (∀ v ∈ st.finished, mem (toutB + v.val) = st.tout v) ∧
  (∀ v ∈ st.vis, mem (parB + v.val) = (st.par v).val) ∧
  (∀ v ∈ st.vis, v ≠ ⟨0, hn⟩ → mem (parEdgeB + v.val) = (st.parEdge v).val) ∧
  (∀ t (ht : t < st.pre.length), mem (preB + t) = (st.pre[t]'ht).val) ∧
  (∀ e : Fin U.m, mem (isTreeB + e.val) = if e ∈ st.treeEdges then 1 else 0)

private theorem udfsStep_nil_eq (U : MultiGraph) {st : UDfsState U} (h : st.stk = []) :
    udfsStep U st = st := by
  rw [udfsStep_of_nil h]

private theorem udfsStep_iter_nil (U : MultiGraph) :
    ∀ (k : ℕ) {st : UDfsState U}, st.stk = [] → (udfsStep U)^[k] st = st
  | 0, _, _ => rfl
  | k + 1, st, h => by
    rw [Function.iterate_succ_apply, udfsStep_nil_eq U h]
    exact udfsStep_iter_nil U k h

private theorem undirDfsLoop_spec (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    {w incOffB incNbrB incEidB base : ℕ}
    (hdo : incOffB + U.n + 1 ≤ base) (hdn : incNbrB + 2 * U.m ≤ base)
    (hde : incEidB + 2 * U.m ≤ base)
    (hfit : Fits w (base + 7 * U.n + U.m + 1))
    {s : Memory.State} (hfr : base + 7 * U.n + U.m ≤ s.frontier)
    (hinc : UndirIncAt U incOffB incNbrB incEidB s.mem)
    (hinit : UDfsMemAt U hn base (udfsInit U hn hm) s.mem) :
    let stkVB := base
    let stkIdxB := base + U.n
    let tinB := base + 2 * U.n
    let toutB := base + 3 * U.n
    let parB := base + 4 * U.n
    let parEdgeB := base + 5 * U.n
    let preB := base + 6 * U.n
    let isTreeB := base + 7 * U.n
    let env := ((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
      ((parEdgeB, preB), (isTreeB, U.n)))
    let prog := undirDfsLoopProg (env, U.n + 2 * U.m)
    let t := (Memory.spec 0).clientState s prog
    let stEnd := (udfsStep U)^[U.n + 2 * U.m] (udfsInit U hn hm)
    whileSafe (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep undirDfsSafe w
      env (U.n + 2 * U.m) (1, 1) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 15 * (U.n + 2 * U.m) ∧
    t.frontier = s.frontier ∧
    UDfsMemAt U hn base stEnd t.mem ∧
    (∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → t.mem a = s.mem a) := by
  let stkVB := base
  let stkIdxB := base + U.n
  let tinB := base + 2 * U.n
  let toutB := base + 3 * U.n
  let parB := base + 4 * U.n
  let parEdgeB := base + 5 * U.n
  let preB := base + 6 * U.n
  let isTreeB := base + 7 * U.n
  let env := ((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
    ((parEdgeB, preB), (isTreeB, U.n)))
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hgo : ∀ (rem : ℕ) (st : UDfsState U) (t : Memory.State),
      UDfsInv U hn st → ((udfsStep U)^[rem] st).stk = [] → t.frontier = s.frontier →
      UDfsMemAt U hn base st t.mem →
      (∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → t.mem a = s.mem a) →
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep env rem
        (st.stk.length, st.timer)
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep undirDfsSafe w
        env rem (st.stk.length, st.timer) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 15 * rem ∧
      tEnd.frontier = s.frontier ∧
      UDfsMemAt U hn base ((udfsStep U)^[rem] st) tEnd.mem ∧
      (∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro st t _ hfin hfr_t hmem hout
      change st.stk = [] at hfin
      refine ⟨by unfold whileSafe; dsimp only; rw [hfin]; simp, validHistory_pure _ _ _,
        by unfold boundedWhile; rw [memoryCost_pure],
        by unfold boundedWhile; rw [clientState_pure]; exact hfr_t,
        by unfold boundedWhile; rw [clientState_pure]; exact hmem,
        fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro st t hinv hfin hfr_t hmem hout
      cases hstk : st.stk with
      | nil =>
        have hsp0 : st.stk.length = 0 := by rw [hstk]; rfl
        have hnot : ¬((0 : ℕ) < st.stk.length) := by omega
        have hpeq : boundedWhile (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep env (rem + 1)
            (st.stk.length, st.timer) = pure (st.stk.length, st.timer) := by
          unfold boundedWhile; exact ite_eq_right hnot
        refine ⟨by unfold whileSafe; dsimp only; rw [← hstk, ite_eq_right hnot]; trivial,
          by rw [← hstk, hpeq]; exact validHistory_pure _ _ _,
          by rw [← hstk, hpeq, memoryCost_pure]; omega,
          by rw [← hstk, hpeq, clientState_pure]; exact hfr_t,
          by rw [← hstk, hpeq, clientState_pure, udfsStep_iter_nil U (rem + 1) hstk]; exact hmem,
          fun a ha => by rw [← hstk, hpeq, clientState_pure]; exact hout a ha⟩
      | cons hd rest =>
        rcases hd with ⟨u, idx⟩
        have hsp_pos : 0 < st.stk.length := by rw [hstk]; simp
        have hsp_le : st.stk.length ≤ U.n := by
          have h1 := List.toFinset_card_of_nodup hinv.stk_nodup
          have h2 : st.stkVerts.toFinset.card ≤ U.n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ st.stkVerts.toFinset
          rw [UDfsState.stkVerts_eq] at h1 h2; rw [List.length_map] at h1; omega
        have htm_le : st.timer ≤ U.n := hinv.timer_le
        have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ) => 0 < p.1)
          (body := undirDfsStep) (g := env) (n := rem) (a := (st.stk.length, st.timer)) hsp_pos
        have htop_lt : st.stk.length - 1 < st.stk.length := by omega
        have htop_mem := hmem.1 (st.stk.length - 1) htop_lt
        have htop_get : st.stk[st.stk.length - 1 - (st.stk.length - 1)]'(by omega) = (u, idx) := by
          simp [hstk]
        have hu_mem : t.mem (stkVB + (st.stk.length - 1)) = u.val := by
          have h1 := htop_mem.1; rw [htop_get] at h1; exact h1
        have hidx_mem : t.mem (stkIdxB + (st.stk.length - 1)) = idx := by
          have h1 := htop_mem.2; rw [htop_get] at h1; exact h1
        have hu_sub := hinv.stk_sub (u, idx) (by rw [hstk]; simp)
        have hidx_le : idx ≤ (undirAdj U u).length := hu_sub.2
        have hinc_t : UndirIncAt U incOffB incNbrB incEidB t.mem :=
          undirIncAt_of_eqOn hinc (fun a _ ha2 => hout a (Or.inl (by omega)))
            (fun a _ ha2 => hout a (Or.inl (by omega)))
            (fun a _ ha2 => hout a (Or.inl (by omega)))
        have hj0 : t.mem (incOffB + u.val) = undirOffset U u.val := hinc_t.1 u.val (le_of_lt u.isLt)
        have hj1 : t.mem (incOffB + u.val + 1) = undirOffset U (u.val + 1) := by
          have := hinc_t.1 (u.val + 1) (Nat.succ_le_of_lt u.isLt)
          simpa [Nat.add_assoc] using this
        have hoff_u := undirOffset_succ U u
        have hj1_le : undirOffset U (u.val + 1) ≤ 2 * U.m := by
          rw [← undirOffset_full U]; exact undirOffset_mono U (Nat.succ_le_of_lt u.isLt)
        have hmc1 : memoryCost (undirDfsStep (env, (st.stk.length, st.timer))) t ≤ 15 :=
          (memoryCost_undirDfsStep_le _ _).2
        have hpos_iff : undirOffset U u.val + idx < undirOffset U (u.val + 1) ↔
            idx < (undirAdj U u).length := by omega
        have hinv' : UDfsInv U hn (udfsStep U st) := udfsStep_preserves_inv hinv
        have hfin' : ((udfsStep U)^[rem] (udfsStep U st)).stk = [] := by
          rwa [← Function.iterate_succ_apply]
        have hsafe1 : undirDfsSafe w (env, (st.stk.length, st.timer)) t := by
          dsimp only [undirDfsSafe, env]; rw [hu_mem, hidx_mem, hj0, hj1]
          refine ⟨by omega, hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by have := u.isLt; omega), hfit.of_le (by omega),
            hfit.of_le (by have := u.isLt; omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hf1, fun hlt => ?_⟩
          have hidx_lt : idx < (undirAdj U u).length := hpos_iff.mp hlt
          have hnb := hinc_t.2 u idx hidx_lt
          rw [hnb.1, hnb.2]
          have hv_lt := ((undirAdj U u)[idx]'hidx_lt).1.isLt
          have he_lt := ((undirAdj U u)[idx]'hidx_lt).2.isLt
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega)⟩
        by_cases hlt : idx < (undirAdj U u).length
        · have hpos_lt : undirOffset U u.val + idx < undirOffset U (u.val + 1) := hpos_iff.mpr hlt
          set p := (undirAdj U u)[idx]'hlt
          set v := p.1; set e := p.2
          have hv_mem : t.mem (incNbrB + (undirOffset U u.val + idx)) = v.val :=
            (hinc_t.2 u idx hlt).1
          have he_mem : t.mem (incEidB + (undirOffset U u.val + idx)) = e.val :=
            (hinc_t.2 u idx hlt).2
          have htv_mem : t.mem (tinB + v.val) = if v ∈ st.vis then st.tin v else U.n := hmem.2.1 v
          by_cases hvis : v ∈ st.vis
          · have htv_lt : t.mem (tinB + v.val) < U.n := by
              rw [htv_mem, ite_eq_left hvis]
              exact lt_of_lt_of_le (hinv.tin_lt v hvis) hinv.timer_le
            have hst_next : udfsStep U st = { st with stk := (u, idx + 1) :: rest } := by
              rw [udfsStep_of_cons hstk, dite_eq_left hlt, ite_eq_left hvis]
            set t1 : Memory.State :=
              ⟨Function.update t.mem (stkIdxB + (st.stk.length - 1)) (idx + 1), t.frontier⟩
            have hres1 : (Memory.spec 0).clientResult t
                (undirDfsStep (env, (st.stk.length, st.timer))) =
                ((udfsStep U st).stk.length, (udfsStep U st).timer) := by
              unfold undirDfsStep
              rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hidx_mem,
                clientResult_bind_read, hj0, clientResult_bind_read, hj1, ite_eq_left hpos_lt,
                clientResult_bind_read, hv_mem, clientResult_bind_read, he_mem,
                clientResult_bind_read, clientResult_bind_write, ite_eq_left htv_lt,
                clientResult_pure, hst_next]; simp [hstk]
            have hst1 : (Memory.spec 0).clientState t
                (undirDfsStep (env, (st.stk.length, st.timer))) = t1 := by
              unfold undirDfsStep
              rw [clientState_bind_read, hu_mem, clientState_bind_read, hidx_mem,
                clientState_bind_read, hj0, clientState_bind_read, hj1, ite_eq_left hpos_lt,
                clientState_bind_read, hv_mem, clientState_bind_read, he_mem,
                clientState_bind_read, clientState_bind_write, ite_eq_left htv_lt,
                clientState_pure]
            have hvh1 : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t
                  (undirDfsStep (env, (st.stk.length, st.timer)))) := by
              unfold undirDfsStep
              refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
              refine validHistory_read_bind (by omega) ?_; rw [hidx_mem]
              refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj0]
              refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj1]
              rw [ite_eq_left hpos_lt]
              refine validHistory_read_bind (by omega) ?_; rw [hv_mem]
              refine validHistory_read_bind (by omega) ?_; rw [he_mem]
              refine validHistory_read_bind (by have := v.isLt; omega) ?_
              refine validHistory_write_bind (by omega) (hfit.of_le (by omega)) ?_
              rw [ite_eq_left htv_lt]; exact validHistory_pure _ _ _
            have hmem1 : UDfsMemAt U hn base (udfsStep U st) t1.mem := by
              rw [hst_next]
              have hfin_eq : ({ st with stk := (u, idx + 1) :: rest } : UDfsState U).finished =
                  st.finished := by
                have hsv : ({ st with stk := (u, idx + 1) :: rest } : UDfsState U).stkVerts =
                    st.stkVerts := by simp [UDfsState.stkVerts_eq, hstk]
                ext x; simp [UDfsState.finished_eq, hsv]
              refine ⟨fun d hd => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
                fun x hx hxr => ?_, fun q hq => ?_, fun e' => ?_⟩
              · dsimp only [t1]
                have hd' : d < st.stk.length := by simpa [hstk] using hd
                by_cases hdt : d = st.stk.length - 1
                · subst hdt
                  have h0 : ((u, idx + 1) :: rest).length - 1 - (st.stk.length - 1) = 0 := by
                    simp [hstk]
                  rw [Function.update_of_ne (by omega), Function.update_self]
                  simp only [h0, List.getElem_cons_zero]; exact ⟨hu_mem, trivial⟩
                · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  have h1 := hmem.1 d hd'
                  have hpos' : ∃ k, st.stk.length - 1 - d = k + 1 :=
                    ⟨st.stk.length - 1 - d - 1, by omega⟩
                  rcases hpos' with ⟨k, hk⟩
                  have hlen_eq : ((u, idx + 1) :: rest).length = st.stk.length := by simp [hstk]
                  have hget : ((u, idx + 1) :: rest)[((u, idx + 1) :: rest).length - 1 - d]'(by
                      omega) = st.stk[st.stk.length - 1 - d]'(by omega) := by
                    have hk' : ((u, idx + 1) :: rest).length - 1 - d = k + 1 := by omega
                    have hL : ((u, idx + 1) :: rest)[((u, idx + 1) :: rest).length - 1 - d]'(by
                        omega) =
                        rest[k]'(by simp only [hstk, List.length_cons] at hk ⊢; omega) := by
                      simp only [hk', List.getElem_cons_succ]
                    have hR : st.stk[st.stk.length - 1 - d]'(by omega) =
                        rest[k]'(by simp only [hstk, List.length_cons] at hk ⊢; omega) := by
                      simp only [hk]
                      simp only [hstk, List.getElem_cons_succ]
                    exact hL.trans hR.symm
                  rw [hget]; exact h1
              · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hmem.2.1 x
              · rw [hfin_eq] at hx; dsimp only [t1]
                rw [Function.update_of_ne (by omega)]; exact hmem.2.2.1 x hx
              · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hmem.2.2.2.1 x hx
              · dsimp only [t1]; rw [Function.update_of_ne (by omega)]
                exact hmem.2.2.2.2.1 x hx hxr
              · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hmem.2.2.2.2.2.1 q hq
              · dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hmem.2.2.2.2.2.2 e'
            have hout1 : ∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → t1.mem a = s.mem a :=
              fun a ha => by
                dsimp only [t1]
                rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]; exact hout a ha
            have hih := ih (udfsStep U st) t1 hinv' hfin' hfr_t hmem1 hout1
            refine ⟨by unfold whileSafe; dsimp only; rw [← hstk, ite_eq_left hsp_pos]
                       exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
              by rw [← hstk, hbw]; exact validHistory_bind_step hvh1
                   (by rw [hres1, hst1]; exact hih.2.1),
              by rw [← hstk, hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
              by rw [← hstk, hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
              by rw [← hstk, hbw, clientState_bind, hres1, hst1, Function.iterate_succ_apply]
                 exact hih.2.2.2.2.1,
              fun a ha => by rw [← hstk, hbw, clientState_bind, hres1, hst1]
                             exact hih.2.2.2.2.2 a ha⟩
          · have htv_eq : t.mem (tinB + v.val) = U.n := by rw [htv_mem, ite_eq_right hvis]
            have hnot_lt : ¬(t.mem (tinB + v.val) < U.n) := by omega
            have hsp_lt : st.stk.length < U.n := by
              have hv_ns : v ∉ st.stkVerts := fun hm => by
                obtain ⟨g, hg, hgv⟩ := List.mem_map.mp hm; exact hvis (hgv ▸ (hinv.stk_sub g hg).1)
              have hnd' : (v :: st.stkVerts).Nodup := List.nodup_cons.mpr ⟨hv_ns, hinv.stk_nodup⟩
              have h1 := List.toFinset_card_of_nodup hnd'
              have h2 : (v :: st.stkVerts).toFinset.card ≤ U.n := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (v :: st.stkVerts).toFinset
              rw [List.length_cons, UDfsState.stkVerts_eq] at h1
              rw [UDfsState.stkVerts_eq] at h2
              rw [List.length_map] at h1; omega
            have htm_lt : st.timer < U.n := by
              have h1 := Finset.card_insert_of_notMem hvis
              have h2 : (insert v st.vis).card ≤ U.n := by
                simpa [Fintype.card_fin] using Finset.card_le_univ (insert v st.vis)
              rw [hinv.vis_card] at h1; omega
            set st' : UDfsState U :=
              { stk := (v, 0) :: (u, idx + 1) :: rest
                timer := st.timer + 1
                vis := insert v st.vis
                tin := Function.update st.tin v st.timer
                tout := st.tout
                par := Function.update st.par v u
                parEdge := Function.update st.parEdge v e
                pre := st.pre ++ [v]
                treeEdges := insert e st.treeEdges }
            have hst_next : udfsStep U st = st' := by
              rw [udfsStep_of_cons hstk, dite_eq_left hlt, ite_eq_right hvis]
            set m1 := Function.update t.mem (stkIdxB + (st.stk.length - 1)) (idx + 1)
            set m2 := Function.update m1 (tinB + v.val) st.timer
            set m3 := Function.update m2 (parB + v.val) u.val
            set m4 := Function.update m3 (parEdgeB + v.val) e.val
            set m5 := Function.update m4 (preB + st.timer) v.val
            set m6 := Function.update m5 (isTreeB + e.val) 1
            set m7 := Function.update m6 (stkVB + st.stk.length) v.val
            set t1 : Memory.State := ⟨Function.update m7 (stkIdxB + st.stk.length) 0, t.frontier⟩
            have hres1 : (Memory.spec 0).clientResult t
                (undirDfsStep (env, (st.stk.length, st.timer))) = (st'.stk.length, st'.timer) := by
              unfold undirDfsStep
              rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hidx_mem,
                clientResult_bind_read, hj0, clientResult_bind_read, hj1, ite_eq_left hpos_lt,
                clientResult_bind_read, hv_mem, clientResult_bind_read, he_mem,
                clientResult_bind_read, clientResult_bind_write, ite_eq_right hnot_lt,
                clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write, clientResult_pure]; simp [st', hstk]
            have hst1 : (Memory.spec 0).clientState t
                (undirDfsStep (env, (st.stk.length, st.timer))) = t1 := by
              unfold undirDfsStep
              rw [clientState_bind_read, hu_mem, clientState_bind_read, hidx_mem,
                clientState_bind_read, hj0, clientState_bind_read, hj1, ite_eq_left hpos_lt,
                clientState_bind_read, hv_mem, clientState_bind_read, he_mem,
                clientState_bind_read, clientState_bind_write, ite_eq_right hnot_lt,
                clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_pure]
            have hvh1 : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t
                  (undirDfsStep (env, (st.stk.length, st.timer)))) := by
              unfold undirDfsStep
              refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
              refine validHistory_read_bind (by omega) ?_; rw [hidx_mem]
              refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj0]
              refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj1]
              rw [ite_eq_left hpos_lt]
              refine validHistory_read_bind (by omega) ?_; rw [hv_mem]
              refine validHistory_read_bind (by omega) ?_; rw [he_mem]
              refine validHistory_read_bind (by have := v.isLt; omega) ?_
              refine validHistory_write_bind (by omega) (hfit.of_le (by omega)) ?_
              rw [ite_eq_right hnot_lt]
              refine validHistory_write_bind (by dsimp only; have := v.isLt; omega)
                (hfit.of_le (by omega)) ?_
              refine validHistory_write_bind (by dsimp only; have := v.isLt; omega)
                (hfit.of_le (by have := u.isLt; omega)) ?_
              refine validHistory_write_bind (by dsimp only; have := v.isLt; omega)
                (hfit.of_le (by have := e.isLt; omega)) ?_
              refine validHistory_write_bind (by dsimp only; omega)
                (hfit.of_le (by have := v.isLt; omega)) ?_
              refine validHistory_write_bind (by dsimp only; have := e.isLt; omega) hf1 ?_
              refine validHistory_write_bind (by dsimp only; omega)
                (hfit.of_le (by have := v.isLt; omega)) ?_
              exact validHistory_write_bind (by dsimp only; omega) (fits_zero w)
                (validHistory_pure _ _ _)
            have hmem1 : UDfsMemAt U hn base st' t1.mem := by
              have hfin_eq : st'.finished = st.finished := by
                ext x
                simp only [st', UDfsState.finished_eq, UDfsState.stkVerts_eq, Finset.mem_filter,
                  Finset.mem_insert, List.map_cons, List.mem_cons, hstk]
                by_cases hxv : x = v
                · subst hxv; simp [hvis]
                · simp [hxv]
              have hlen_st' : st'.stk.length = st.stk.length + 1 := by simp [st', hstk]
              refine ⟨fun d hd => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
                fun x hx hxr => ?_, fun q hq => ?_, fun e' => ?_⟩
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1]
                by_cases hdeq : d = st.stk.length
                · subst hdeq
                  have h0 : st'.stk.length - 1 - st.stk.length = 0 := by omega
                  simp only [h0, st', List.getElem_cons_zero]
                  exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                    by rw [Function.update_self]⟩
                · have hd' : d < st.stk.length := by omega
                  by_cases hdt : d = st.stk.length - 1
                  · subst hdt
                    have h1 : st'.stk.length - 1 - (st.stk.length - 1) = 1 := by omega
                    simp only [h1, st', List.getElem_cons_succ, List.getElem_cons_zero]
                    exact ⟨by
                        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                        exact hu_mem,
                      by
                        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_self]⟩
                  · have hpos' : ∃ k, st.stk.length - 1 - d = k + 1 :=
                      ⟨st.stk.length - 1 - d - 1, by omega⟩
                    rcases hpos' with ⟨k, hk⟩
                    have hk2 : st'.stk.length - 1 - d = k + 2 := by omega
                    have h1 := hmem.1 d hd'
                    have hget1 : st.stk[st.stk.length - 1 - d]'(by omega) =
                        rest[k]'(by simp only [hstk, List.length_cons] at hk ⊢; omega) := by
                      simp only [hk]
                      simp only [hstk, List.getElem_cons_succ]
                    rw [hget1] at h1
                    simp only [hk2, st', List.getElem_cons_succ]
                    exact ⟨by
                        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                        exact h1.1,
                      by
                        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                        exact h1.2⟩
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st']
                rw [Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega)]
                by_cases hxv : x = v
                · subst hxv; rw [Function.update_self, ite_eq_left (Finset.mem_insert_self _ _),
                    Function.update_self]
                · rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
                    Function.update_of_ne (by have := x.isLt; omega), hmem.2.1 x,
                    Function.update_of_ne hxv]
                  by_cases hxm : x ∈ st.vis
                  · rw [ite_eq_left hxm, ite_eq_left (Finset.mem_insert_of_mem hxm)]
                  · rw [ite_eq_right hxm,
                      ite_eq_right (fun hm => (Finset.mem_insert.mp hm).elim hxv hxm)]
              · rw [hfin_eq] at hx; dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st']
                rw [Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega)]
                exact hmem.2.2.1 x hx
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st'] at hx ⊢
                rw [Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega)]
                rcases Finset.mem_insert.mp hx with rfl | hx_old
                · rw [Function.update_self, Function.update_self]
                · have hxv : x ≠ v := fun h => hvis (h ▸ hx_old)
                  rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
                    Function.update_of_ne (by have := x.isLt; omega),
                    Function.update_of_ne (by have := x.isLt; omega),
                    Function.update_of_ne hxv]
                  exact hmem.2.2.2.1 x hx_old
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st'] at hx ⊢
                rw [Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega),
                  Function.update_of_ne (by have := x.isLt; omega)]
                rcases Finset.mem_insert.mp hx with rfl | hx_old
                · rw [Function.update_self, Function.update_self]
                · have hxv : x ≠ v := fun h => hvis (h ▸ hx_old)
                  rw [Function.update_of_ne (fun h => hxv (Fin.ext (by omega))),
                    Function.update_of_ne (by have := x.isLt; omega),
                    Function.update_of_ne (by have := x.isLt; omega),
                    Function.update_of_ne (by have := x.isLt; omega),
                    Function.update_of_ne hxv]
                  exact hmem.2.2.2.2.1 x hx_old hxr
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st'] at hq ⊢
                rw [List.length_append, List.length_singleton, hinv.pre_len] at hq
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
                by_cases hql : q < st.pre.length
                · rw [List.getElem_append_left hql,
                    Function.update_of_ne (by rw [hinv.pre_len] at hql; omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact hmem.2.2.2.2.2.1 q hql
                · have hqe : q = st.timer := by rw [hinv.pre_len] at hql; omega
                  have hget : (st.pre ++ [v])[q]'(by
                      rw [List.length_append, List.length_singleton, hinv.pre_len]; omega) = v := by
                    rw [List.getElem_append_right (by rw [hinv.pre_len]; omega)]
                    simp [hinv.pre_len, hqe]
                  rw [hget, hqe, Function.update_self]
              · dsimp only [t1, m7, m6, m5, m4, m3, m2, m1, st']
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                by_cases hee : e' = e
                · subst hee; rw [Function.update_self, ite_eq_left (Finset.mem_insert_self _ _)]
                · rw [Function.update_of_ne (fun h => hee (Fin.ext (by omega))),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), hmem.2.2.2.2.2.2 e']
                  by_cases hm' : e' ∈ st.treeEdges
                  · rw [ite_eq_left hm', ite_eq_left (Finset.mem_insert_of_mem hm')]
                  · rw [ite_eq_right hm',
                      ite_eq_right (fun h => (Finset.mem_insert.mp h).elim hee hm')]
            have hout1 : ∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → t1.mem a = s.mem a :=
              fun a ha => by
                dsimp only [t1, m7, m6, m5, m4, m3, m2, m1]
                rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
                  Function.update_of_ne (by rcases ha with h | h <;> omega),
                  Function.update_of_ne (by have := e.isLt; rcases ha with h | h <;> omega),
                  Function.update_of_ne (by rcases ha with h | h <;> omega),
                  Function.update_of_ne (by have := v.isLt; rcases ha with h | h <;> omega),
                  Function.update_of_ne (by have := v.isLt; rcases ha with h | h <;> omega),
                  Function.update_of_ne (by have := v.isLt; rcases ha with h | h <;> omega),
                  Function.update_of_ne (by rcases ha with h | h <;> omega)]
                exact hout a ha
            have hih := ih st' t1 (hst_next ▸ hinv') (hst_next ▸ hfin') hfr_t hmem1 hout1
            refine ⟨by unfold whileSafe; dsimp only; rw [← hstk, ite_eq_left hsp_pos]
                       exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
              by rw [← hstk, hbw]; exact validHistory_bind_step hvh1
                   (by rw [hres1, hst1]; exact hih.2.1),
              by rw [← hstk, hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
              by rw [← hstk, hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
              by rw [← hstk, hbw, clientState_bind, hres1, hst1, Function.iterate_succ_apply,
                   hst_next]
                 exact hih.2.2.2.2.1,
              fun a ha => by rw [← hstk, hbw, clientState_bind, hres1, hst1]
                             exact hih.2.2.2.2.2 a ha⟩
        · have hnot_pos : ¬(undirOffset U u.val + idx < undirOffset U (u.val + 1)) := by omega
          set st' : UDfsState U :=
            { st with stk := rest, tout := Function.update st.tout u st.timer }
          have hst_next : udfsStep U st = st' := by
            rw [udfsStep_of_cons hstk, dite_eq_right hlt]
          set t1 : Memory.State := ⟨Function.update t.mem (toutB + u.val) st.timer, t.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t
              (undirDfsStep (env, (st.stk.length, st.timer))) = (st'.stk.length, st'.timer) := by
            unfold undirDfsStep
            rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hidx_mem,
              clientResult_bind_read, hj0, clientResult_bind_read, hj1, ite_eq_right hnot_pos,
              clientResult_bind_write, clientResult_pure]; simp [st', hstk]
          have hst1 : (Memory.spec 0).clientState t
              (undirDfsStep (env, (st.stk.length, st.timer))) = t1 := by
            unfold undirDfsStep
            rw [clientState_bind_read, hu_mem, clientState_bind_read, hidx_mem,
              clientState_bind_read, hj0, clientState_bind_read, hj1, ite_eq_right hnot_pos,
              clientState_bind_write, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (undirDfsStep (env, (st.stk.length, st.timer)))) := by
            unfold undirDfsStep
            refine validHistory_read_bind (by omega) ?_; rw [hu_mem]
            refine validHistory_read_bind (by omega) ?_; rw [hidx_mem]
            refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj0]
            refine validHistory_read_bind (by have := u.isLt; omega) ?_; rw [hj1]
            rw [ite_eq_right hnot_pos]
            exact validHistory_write_bind (by have := u.isLt; omega) (hfit.of_le (by omega))
              (validHistory_pure _ _ _)
          have hmem1 : UDfsMemAt U hn base st' t1.mem := by
            have hnd := hinv.stk_nodup
            rw [UDfsState.stkVerts_eq, hstk, List.map_cons, List.nodup_cons] at hnd
            have hfin_eq : st'.finished = insert u st.finished := by
              ext x
              simp only [st', UDfsState.finished_eq, Finset.mem_filter, Finset.mem_insert]
              rw [UDfsState.stkVerts_eq, UDfsState.stkVerts_eq, hstk]
              by_cases hxu : x = u
              · subst hxu; simp [hu_sub.1, hnd.1]
              · simp [hxu]
            refine ⟨fun d hd => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
              fun x hx hxr => ?_, fun q hq => ?_, fun e' => ?_⟩
            · dsimp only [t1, st'] at hd ⊢
              have hd' : d < st.stk.length := by rw [hstk]; simp; omega
              have h1 := hmem.1 d hd'
              have hidx_eq : st.stk.length - 1 - d = (rest.length - 1 - d) + 1 := by
                simp only [hstk, List.length_cons]; omega
              have hget1 : st.stk[st.stk.length - 1 - d]'(by omega) =
                  rest[rest.length - 1 - d]'(by omega) := by
                simp only [hidx_eq]
                simp only [hstk, List.getElem_cons_succ]
              rw [hget1] at h1
              exact ⟨by rw [Function.update_of_ne (by omega)]; exact h1.1,
                by rw [Function.update_of_ne (by omega)]; exact h1.2⟩
            · dsimp only [t1, st']; rw [Function.update_of_ne (by have := x.isLt; omega)]
              exact hmem.2.1 x
            · rw [hfin_eq] at hx; dsimp only [t1, st']
              rcases Finset.mem_insert.mp hx with rfl | hx_old
              · rw [Function.update_self, Function.update_self]
              · have hxu : x ≠ u := fun h => by
                  subst h; have h1 := (Finset.mem_filter.mp hx_old).2
                  rw [UDfsState.stkVerts_eq, hstk] at h1; simp at h1
                rw [Function.update_of_ne (fun h => hxu (Fin.ext (by omega))),
                  Function.update_of_ne hxu]
                exact hmem.2.2.1 x hx_old
            · dsimp only [t1, st']; rw [Function.update_of_ne (by have := x.isLt; omega)]
              exact hmem.2.2.2.1 x hx
            · dsimp only [t1, st']; rw [Function.update_of_ne (by have := x.isLt; omega)]
              exact hmem.2.2.2.2.1 x hx hxr
            · dsimp only [t1, st']; rw [Function.update_of_ne (by omega)]
              exact hmem.2.2.2.2.2.1 q hq
            · dsimp only [t1, st']; rw [Function.update_of_ne (by omega)]
              exact hmem.2.2.2.2.2.2 e'
          have hout1 : ∀ a, a < base ∨ base + 7 * U.n + U.m ≤ a → t1.mem a = s.mem a :=
            fun a ha => by
              dsimp only [t1]
              rw [Function.update_of_ne (by have := u.isLt; rcases ha with h | h <;> omega)]
              exact hout a ha
          have hih := ih st' t1 (hst_next ▸ hinv') (hst_next ▸ hfin') hfr_t hmem1 hout1
          refine ⟨by unfold whileSafe; dsimp only; rw [← hstk, ite_eq_left hsp_pos]
                     exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
            by rw [← hstk, hbw]; exact validHistory_bind_step hvh1
                 (by rw [hres1, hst1]; exact hih.2.1),
            by rw [← hstk, hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
            by rw [← hstk, hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [← hstk, hbw, clientState_bind, hres1, hst1, Function.iterate_succ_apply,
                 hst_next]
               exact hih.2.2.2.2.1,
            fun a ha => by rw [← hstk, hbw, clientState_bind, hres1, hst1]
                           exact hih.2.2.2.2.2 a ha⟩
  exact hgo (U.n + 2 * U.m) (udfsInit U hn hm) s (udfsInv_init U hn hm)
    (udfs_terminates_inv U hn hm).2 rfl hinit (fun _ _ => rfl)

/-! ### Top-level `undirDfsProg` -/

/-- Linear-time Word-RAM undirected DFS on incidence CSR `(incOffB, incNbrB, incEidB)`.
Allocates `7 * n + m` words starting at `base` and returns `base`, laying out:
`tinB = base + 2n`, `toutB = base + 3n`, `parB = base + 4n`, `parEdgeB = base + 5n`,
`preB = base + 6n`, `isTreeB = base + 7n`. -/
def undirDfsProg : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((incOffB, incNbrB, incEidB), (n, m)) => do
    let base ← Memory.allocDirty (n + n + n + n + n + n + n + m)
    let stkVB := base
    let stkIdxB := base + n
    let tinB := stkIdxB + n
    let toutB := tinB + n
    let parB := toutB + n
    let parEdgeB := parB + n
    let preB := parEdgeB + n
    let isTreeB := preB + n
    let _ ← fillRange ((tinB, n), n)
    let _ ← fillRange ((isTreeB, 0), m)
    Memory.write tinB 0
    Memory.write parB 0
    Memory.write parEdgeB 0
    Memory.write preB 0
    Memory.write stkVB 0
    Memory.write stkIdxB 0
    let _ ← undirDfsLoopProg
      (((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
        ((parEdgeB, preB), (isTreeB, n))), n + m + m)
    pure base

/-- Realization precondition for `undirDfsProg`. -/
@[expose] def undirDfsProgSafe (w : ℕ) (d : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((incOffB, incNbrB, incEidB), (n, m)) := d
  0 < n ∧ 0 < m ∧
  incOffB + n + 1 ≤ s.frontier ∧ incNbrB + 2 * m ≤ s.frontier ∧ incEidB + 2 * m ≤ s.frontier ∧
  Fits w (s.frontier + 7 * n + m + 1) ∧
  ∃ U : MultiGraph, U.n = n ∧ U.m = m ∧ UndirIncAt U incOffB incNbrB incEidB s.mem

private theorem undirDfsProg_internal (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    {w incOffB incNbrB incEidB : ℕ} {s : Memory.State}
    (hdo : incOffB + U.n + 1 ≤ s.frontier) (hdn : incNbrB + 2 * U.m ≤ s.frontier)
    (hde : incEidB + 2 * U.m ≤ s.frontier)
    (hfit : Fits w (s.frontier + 7 * U.n + U.m + 1))
    (hinc : UndirIncAt U incOffB incNbrB incEidB s.mem) :
    let base := s.frontier
    let stkVB := base
    let stkIdxB := base + U.n
    let tinB := stkIdxB + U.n
    let toutB := tinB + U.n
    let parB := toutB + U.n
    let parEdgeB := parB + U.n
    let preB := parEdgeB + U.n
    let isTreeB := preB + U.n
    let s0 : Memory.State := ⟨s.mem, base + (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.m)⟩
    let s1 := (Memory.spec 0).clientState s0 (fillRange ((tinB, U.n), U.n))
    let s2 := (Memory.spec 0).clientState s1 (fillRange ((isTreeB, 0), U.m))
    let m3 := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s2.mem tinB 0) parB 0) parEdgeB 0) preB 0)
      stkVB 0) stkIdxB 0
    let s3 : Memory.State := ⟨m3, s2.frontier⟩
    let env := ((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
      ((parEdgeB, preB), (isTreeB, U.n)))
    let prog := undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m))
    let t := (Memory.spec 0).clientState s prog
    whileSafe (fun _ (p : ℕ × ℕ) => 0 < p.1) undirDfsStep undirDfsSafe w
      env (U.n + U.m + U.m) (1, 1) s3 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 16 * U.n + 31 * U.m + 7 ∧
    (Memory.spec 0).clientResult s prog = base ∧
    t.frontier = base + 7 * U.n + U.m ∧
    UDfsMemAt U hn base ((udfsStep U)^[U.n + 2 * U.m] (udfsInit U hn hm)) t.mem ∧
    (∀ a < base, t.mem a = s.mem a) := by
  set base := s.frontier
  set stkVB := base
  set stkIdxB := base + U.n
  set tinB := stkIdxB + U.n
  set toutB := tinB + U.n
  set parB := toutB + U.n
  set parEdgeB := parB + U.n
  set preB := parEdgeB + U.n
  set isTreeB := preB + U.n
  set s0 : Memory.State := ⟨s.mem, base + (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.m)⟩
  have hfr0 : s0.frontier = base + 7 * U.n + U.m := by dsimp [s0]; omega
  have hv0 : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (Memory.allocDirty (U.n + U.n + U.n + U.n + U.n + U.n + U.n + U.m))) :=
    validHistory_allocDirty (hfit.of_le (by omega))
  set s1 := (Memory.spec 0).clientState s0 (fillRange ((tinB, U.n), U.n))
  have hf1 := fillRange_mem (base := tinB) (val := U.n) (len := U.n) s0
  have hv1 : (Memory.spec w).ValidHistory s0 ((Memory.spec w).clientHistory s0
      (fillRange ((tinB, U.n), U.n))) :=
    validHistory_fillRange (by rw [hfr0]; omega) (hfit.of_le (by omega))
  have hm1 := memoryCost_fillRange tinB U.n U.n s0
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((isTreeB, 0), U.m))
  have hf2 := fillRange_mem (base := isTreeB) (val := 0) (len := U.m) s1
  have hv2 : (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
      (fillRange ((isTreeB, 0), U.m))) :=
    validHistory_fillRange (by rw [hf1.1, hfr0]; omega) (fits_zero w)
  have hm2 := memoryCost_fillRange isTreeB 0 U.m s1
  have hfr2 : s2.frontier = base + 7 * U.n + U.m := by rw [hf2.1, hf1.1, hfr0]
  set m3 := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s2.mem tinB 0) parB 0) parEdgeB 0) preB 0)
    stkVB 0) stkIdxB 0
  set s3 : Memory.State := ⟨m3, s2.frontier⟩
  have hs3_lt : ∀ a < base, s3.mem a = s.mem a := fun a ha => by
    dsimp only [s3, m3]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hf2.2.2 a (Or.inl (by omega)), hf1.2.2 a (Or.inl (by omega))]
  have hinc3 : UndirIncAt U incOffB incNbrB incEidB s3.mem :=
    undirIncAt_of_eqOn hinc (fun a _ ha2 => hs3_lt a (by omega))
      (fun a _ ha2 => hs3_lt a (by omega)) (fun a _ ha2 => hs3_lt a (by omega))
  have hinit3 : UDfsMemAt U hn base (udfsInit U hn hm) s3.mem := by
    refine ⟨fun d hd => ?_, fun v => ?_, fun v hv => ?_, fun v hv => ?_,
      fun v hv hvr => ?_, fun q hq => ?_, fun e => ?_⟩
    · simp only [udfsInit_stk, List.length_singleton] at hd
      have hd0 : d = 0 := by omega
      subst hd0; simp only [s3, m3, udfsInit_stk]
      have h0 : base + 0 = stkVB := by omega
      have h1 : base + U.n + 0 = stkIdxB := by omega
      exact ⟨by rw [h0, Function.update_of_ne (by omega), Function.update_self]; rfl,
        by rw [h1, Function.update_self]; rfl⟩
    · dsimp only [s3, m3]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by have := v.isLt; omega),
        Function.update_of_ne (by have := v.isLt; omega),
        Function.update_of_ne (by have := v.isLt; omega)]
      by_cases hv0' : v = ⟨0, hn⟩
      · subst hv0'
        have hteq : base + 2 * U.n + 0 = tinB := by
          dsimp only [tinB, stkIdxB]; omega
        rw [hteq, Function.update_self]; simp [udfsInit_vis, udfsInit_tin]
      · have hne : base + 2 * U.n + v.val ≠ tinB := fun h =>
          hv0' (Fin.ext (by dsimp only [tinB, stkIdxB] at h ⊢; omega))
        have hlt_it : base + 2 * U.n + v.val < isTreeB := by
          have := v.isLt
          dsimp only [isTreeB, preB, parEdgeB, parB, toutB, tinB, stkIdxB]; omega
        rw [Function.update_of_ne hne, hf2.2.2 (base + 2 * U.n + v.val) (Or.inl hlt_it)]
        have hteq : base + 2 * U.n + v.val = tinB + v.val := by
          dsimp only [tinB, stkIdxB]; omega
        rw [hteq, hf1.2.1 v.val v.isLt, ite_eq_right (by simp [udfsInit_vis, hv0'])]
    · simp [udfsInit_vis, udfsInit_stk, UDfsState.finished_eq, UDfsState.stkVerts_eq] at hv
    · simp only [udfsInit_vis, Finset.mem_singleton] at hv; subst hv
      simp only [s3, m3, udfsInit_par]
      have hpeq : base + 4 * U.n + 0 = parB := by
        dsimp only [parB, toutB, tinB, stkIdxB]; omega
      rw [hpeq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · simp only [udfsInit_vis, Finset.mem_singleton] at hv; exact absurd hv hvr
    · simp only [udfsInit_pre, List.length_singleton] at hq
      have hq0 : q = 0 := by omega
      subst hq0; simp only [s3, m3, udfsInit_pre]
      have hpeq : base + 6 * U.n + 0 = preB := by
        dsimp only [preB, parEdgeB, parB, toutB, tinB, stkIdxB]; omega
      rw [hpeq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]; rfl
    · dsimp only [s3, m3]
      have heeq : base + 7 * U.n + e.val = isTreeB + e.val := by
        dsimp only [isTreeB, preB, parEdgeB, parB, toutB, tinB, stkIdxB]; omega
      rw [heeq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hf2.2.1 e.val e.isLt, ite_eq_right (by simp [udfsInit_treeEdges])]
  have hloop := undirDfsLoop_spec U hn hm hdo hdn hde hfit
    (by dsimp [s3, stkVB]; exact le_of_eq hfr2.symm) hinc3 hinit3
  have henv_eq : ((((incOffB, incNbrB), (incEidB, stkVB)), ((stkIdxB, tinB), (toutB, parB))),
      ((parEdgeB, preB), (isTreeB, U.n))) =
      ((((incOffB, incNbrB), (incEidB, base)),
        ((base + U.n, base + 2 * U.n), (base + 3 * U.n, base + 4 * U.n))),
      ((base + 5 * U.n, base + 6 * U.n), (base + 7 * U.n, U.n))) := by
    simp only [stkVB, stkIdxB, tinB, toutB, parB, parEdgeB, preB, isTreeB, Prod.mk.injEq,
      true_and, and_true]
    repeat' constructor <;> omega
  have hsteps_eq : U.n + U.m + U.m = U.n + 2 * U.m := by omega
  have hres_all : (Memory.spec 0).clientResult s
      (undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m))) = base := by
    unfold undirDfsProg
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty,
      clientResult_bind, clientResult_bind, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s
      (undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m))) =
      (Memory.spec 0).clientState s3
        (undirDfsLoopProg (((((incOffB, incNbrB), (incEidB, base)),
          ((base + U.n, base + 2 * U.n), (base + 3 * U.n, base + 4 * U.n))),
          ((base + 5 * U.n, base + 6 * U.n), (base + 7 * U.n, U.n))), U.n + 2 * U.m)) := by
    unfold undirDfsProg
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty,
      clientState_bind, clientState_bind, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind, clientState_pure, henv_eq, hsteps_eq]
  refine ⟨by rw [henv_eq, hsteps_eq]; exact hloop.1, ?_, ?_, hres_all,
    by rw [hst_all, hloop.2.2.2.1]; exact hfr2,
    by rw [hst_all]; exact hloop.2.2.2.2.1,
    fun a ha => by rw [hst_all, hloop.2.2.2.2.2 a (Or.inl ha)]; exact hs3_lt a ha⟩
  · unfold undirDfsProg
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, clientState_allocDirty]
    refine validHistory_bind_step hv1 (validHistory_bind_step hv2 ?_)
    refine validHistory_write_bind (by rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; rw [hfr2]; omega) (fits_zero w) ?_
    refine validHistory_bind_step (by rw [henv_eq, hsteps_eq]; exact hloop.2.1)
      (validHistory_pure _ _ _)
  · unfold undirDfsProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty]
    change 1 + memoryCost _ s0 ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost _ s0 + memoryCost _ s1) ≤ _
    rw [memoryCost_bind']; change 1 + (memoryCost _ s0 + (memoryCost _ s1 + memoryCost _ s2)) ≤ _
    rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_pure, henv_eq, hsteps_eq]
    have mcL := hloop.2.2.1
    dsimp only [stkVB] at mcL
    change 1 + (memoryCost (fillRange ((tinB, U.n), U.n)) s0 +
      (memoryCost (fillRange ((isTreeB, 0), U.m)) s1 +
        (1 + (1 + (1 + (1 + (1 + (1 + (memoryCost _ s3 + 0))))))))) ≤ _
    omega

theorem undirDfsProg_realizes :
    Realizes .exact undirDfsProg
      (WordEncoding.encode (α := (ℕ × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ)) undirDfsProgSafe (fun _ _ => 0) := by
  unfold undirDfsProg
  realize [fillRange_realizes, undirDfsLoopProg_realizes]
  all_goals (
    rcases d with ⟨⟨ioB, inB, ieB⟩, ⟨n, m⟩⟩
    dsimp only [undirDfsProgSafe] at h ⊢
    obtain ⟨hn, hm, hdo, hdn, hde, hfit, U, rfl, rfl, hinc⟩ := h
    have hi := undirDfsProg_internal U hn hm hdo hdn hde hfit hinc
    first
    | exact hfit.of_le (by omega)
    | exact hi.1)

/-- Full specification of `undirDfsProg` on any connected `MultiGraph U` (`0 < U.n`, `0 < U.m`):
runs in `O(n + m)` time, allocates `7 * n + m` words, preserves `< s.frontier`, and produces a
certified `DFSTree U` matching all six output arrays. -/
theorem undirDfsProg_spec (U : MultiGraph) (hn : 0 < U.n) (hm : 0 < U.m)
    (hconn : ∀ u v : Fin U.n, U.ReachWithout ∅ u v)
    {w incOffB incNbrB incEidB : ℕ} {s : Memory.State}
    (hdo : incOffB + U.n + 1 ≤ s.frontier) (hdn : incNbrB + 2 * U.m ≤ s.frontier)
    (hde : incEidB + 2 * U.m ≤ s.frontier)
    (hfit : Fits w (s.frontier + 7 * U.n + U.m + 1))
    (hinc : UndirIncAt U incOffB incNbrB incEidB s.mem) :
    let base := s.frontier
    let prog := undirDfsProg ((incOffB, incNbrB, incEidB), (U.n, U.m))
    let t := (Memory.spec 0).clientState s prog
    undirDfsProgSafe w ((incOffB, incNbrB, incEidB), (U.n, U.m)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 16 * U.n + 31 * U.m + 7 ∧
    (Memory.spec 0).clientResult s prog = base ∧
    t.frontier = base + 7 * U.n + U.m ∧
    (∃ T : DFSTree U,
      T.root = ⟨0, hn⟩ ∧
      (∀ v : Fin U.n, t.mem (base + 2 * U.n + v.val) = T.tin v) ∧
      (∀ v : Fin U.n, t.mem (base + 3 * U.n + v.val) = T.tout v) ∧
      (∀ v : Fin U.n, t.mem (base + 4 * U.n + v.val) = (T.parent v).val) ∧
      (∀ v : Fin U.n, v ≠ T.root → t.mem (base + 5 * U.n + v.val) = (T.parentEdge v).val) ∧
      (∀ i < U.n, ∃ v : Fin U.n, t.mem (base + 6 * U.n + i) = v.val ∧ T.tin v = i) ∧
      (∀ e : Fin U.m,
        (t.mem (base + 7 * U.n + e.val) = 1 ↔ T.IsTreeEdge e) ∧
        t.mem (base + 7 * U.n + e.val) ≤ 1)) ∧
    (∀ a < base, t.mem a = s.mem a) := by
  have hi := undirDfsProg_internal U hn hm hdo hdn hde hfit hinc
  obtain ⟨hinv, hemp⟩ := udfs_terminates_inv U hn hm
  set stEnd := (udfsStep U)^[U.n + 2 * U.m] (udfsInit U hn hm)
  let T : DFSTree U := dfsTreeOfUDfs hconn hinv hemp
  have hall_fin : ∀ v : Fin U.n, v ∈ stEnd.vis → v ∈ stEnd.finished := fun v hv => by
    simp [UDfsState.finished_eq, UDfsState.stkVerts_eq, hemp, hv]
  have hall_vis : ∀ v : Fin U.n, v ∈ stEnd.vis := by
    intro v
    have hr := hconn ⟨0, hn⟩ v
    induction hr with
    | refl => exact hinv.root_vis
    | tail _ hab ih =>
      obtain ⟨e, _, hjoins⟩ := hab
      exact (hinv.fin_adj_lt _ (hall_fin _ ih) (_, e) ((mem_undirAdj_iff U _ _ e).mpr hjoins)).1
  have hpre_len : stEnd.pre.length = U.n := by
    have hu : stEnd.vis = Finset.univ := by ext v; simp [hall_vis v]
    have h1 := hinv.vis_card; rw [hu, Finset.card_univ, Fintype.card_fin] at h1
    rw [hinv.pre_len, ← h1]
  have hmem := hi.2.2.2.2.2.1
  refine ⟨⟨hn, hm, hdo, hdn, hde, hfit, U, rfl, rfl, hinc⟩,
    hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_, hi.2.2.2.2.2.2⟩
  refine ⟨T, rfl,
    fun v => by rw [hmem.2.1 v, ite_eq_left (hall_vis v)]; rfl,
    fun v => hmem.2.2.1 v (hall_fin v (hall_vis v)),
    fun v => hmem.2.2.2.1 v (hall_vis v),
    fun v hv => hmem.2.2.2.2.1 v (hall_vis v) hv,
    fun i hi_lt => ?_,
    fun e => ?_⟩
  · have hi' : i < stEnd.pre.length := by omega
    refine ⟨stEnd.pre[i]'hi', hmem.2.2.2.2.2.1 i hi', ?_⟩
    set v := stEnd.pre[i]'hi'
    obtain ⟨hlt_v, hget_v⟩ := hinv.pre_get v (hall_vis v)
    have hnd_pre : stEnd.pre.Nodup := by
      have h1 : stEnd.pre.toFinset = Finset.univ := by
        ext x; simp [hinv.pre_mem x, hall_vis x]
      rw [← List.dedup_eq_self]
      exact List.Sublist.eq_of_length (List.dedup_sublist _)
        (by rw [← List.card_toFinset, h1, Finset.card_univ, Fintype.card_fin, hpre_len])
    have := (List.Nodup.getElem_inj_iff hnd_pre).mp hget_v
    exact this
  · rw [hmem.2.2.2.2.2.2 e]
    have hiff : e ∈ stEnd.treeEdges ↔ T.IsTreeEdge e := by
      rw [hinv.treeEdges_eq e]; rw [DFSTree.isTreeEdge_iff]
      exact ⟨fun ⟨v, _, h1, h2⟩ => ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, hall_vis v, h1, h2⟩⟩
    by_cases ht : e ∈ stEnd.treeEdges
    · rw [ite_eq_left ht]; exact ⟨by simp [hiff.mp ht], le_rfl⟩
    · rw [ite_eq_right ht]
      exact ⟨⟨fun h => by omega, fun h => absurd (hiff.mpr h) ht⟩, Nat.zero_le 1⟩

end Papers.arxiv_2605_13074
