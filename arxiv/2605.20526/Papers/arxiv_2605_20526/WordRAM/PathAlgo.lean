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

public import Papers.arxiv_2605_20526.WordRAM.PathDPSpec
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (`Fast-Path-Broadcast`): $O(s^3)$-time, $O(s^3)$-space Word-RAM solver

Stitches Phases 1–4 (`floydWarshallProg`, `eccRadProg`, `componentsProg`, `reqProg`, `dpProg`)
into the reusable core routine `pathCoreProg` and standalone Word-RAM program
`fastPathBroadcastProg`, proving **Theorem 1.1 / Theorem 4.6 (`thm:path`)** of Kleitos
Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination* (`arXiv:2605.20526`).

## Main definitions

* `pathCoreProg`: reusable Phases 1–4 `Memory.Prog` running inside a caller-allocated `PathCtx`.
* `fastPathBroadcastProg`: standalone Word-RAM `Unit → Memory.Prog ℕ` realizing Algorithm 1 on
  `encodeGraph H`.

## Main results

* `validHistory_pathCoreProg`: width-`w` history validity.
* `pathCoreProg_realizesBounded`, `memoryCost_pathCoreProg_le`, `pathCoreProg_spec`: `O(s^3)`
  time, `O(s^3)` workspace, and full optimality specification of `pathCoreProg`.
* `exists_fastPathBroadcast_program`: uniform, width-blind, randomness-free Word-RAM realization
  of Algorithm 1 (`Theorem 1.1` / `Theorem 4.6`).
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section PathCoreAndStandalone

/-- Reusable core routine of Algorithm 1 (`Fast-Path-Broadcast`): executes Phases 1–4 inside the
caller-allocated `PathCtx` workspace `[c.wsBase, c.wsBase + pathScratch c.s)`. -/
@[expose] def pathCoreProg (c : PathCtx) : Memory.Prog ℕ := do
  floydWarshallProg c
  let radRes ← eccRadProg c
  let rho := radRes.1
  if rho < c.s then
    componentsProg c
    reqProg (c, rho)
    dpProg (c, rho)
  else
    pure 0

/-- Standalone Word-RAM implementation of Algorithm 1 (`Fast-Path-Broadcast`) on `encodeGraph H`.
Reads `s = |V(H)|` from address `1`, bump-allocates `pathScratch s` dirty words (`O(s^3)` working
space), handles `s ≤ 1` directly by writing the zero broadcast and returning `0`, and runs
`pathCoreProg` for `2 ≤ s`. -/
@[expose] def fastPathBroadcastProg (_ : Unit) : Memory.Prog ℕ := do
  let s ← Memory.read 1
  let wsBase ← Memory.allocDirty (pathScratch s)
  let c : PathCtx := ⟨s, 2, wsBase⟩
  if 2 ≤ s then
    pathCoreProg c
  else
    fillRangeProg ((c.outBase, 0), s)
    pure 0

/-- `pathCoreProg` compiles to `Basis.exact` with frontier-bounded accesses and `O(s^2)` local
work under `PathCtxFits w c`. -/
theorem pathCoreProg_realizesBounded :
    RealizesBounded .exact pathCoreProg (WordEncoding.encode (α := PathCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w c _ => PathCtxFits w c)
      (fun c _ => 3 * (c.s * (c.s + 1)) + 6 * c.s) := by
  unfold pathCoreProg
  realize [floydWarshallProg_realizesBounded, eccRadProg_realizesBounded,
    componentsProg_realizesBounded, reqProg_realizesBounded, dpProg_realizesBounded]
  all_goals
    first
    | exact h
    | assumption
    | (split_ifs <;> omega)

/-- Unconditional `O(s^3)` memory-operation bound for `pathCoreProg`: at most
`42 s^3 + 27 s^2 + 4 s`. -/
theorem memoryCost_pathCoreProg_le (c : PathCtx) (s : Memory.State) :
    memoryCost (pathCoreProg c) s ≤ 42 * (c.s * c.s * c.s) + 27 * (c.s * c.s) + 4 * c.s := by
  unfold pathCoreProg; dsimp only
  rw [memoryCost_bind', memoryCost_bind']
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c)
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c)
  have h1 := memoryCost_floydWarshallProg_le c s
  have h2 := memoryCost_eccRadProg_le c s1
  by_cases hrho : radRes.1 < c.s
  · simp only [hrho, ↓reduceIte]
    rw [memoryCost_bind', memoryCost_bind']
    set s3 := (Memory.spec 0).clientState s2 (componentsProg c)
    set s4 := (Memory.spec 0).clientState s3 (reqProg (c, radRes.1))
    have h3 := memoryCost_componentsProg_le c s2
    have h4 := memoryCost_reqProg_le c radRes.1 s3
    have h5 := memoryCost_dpProg_le hrho s4
    omega
  · simp only [hrho, ↓reduceIte, memoryCost_pure]; omega

/-- Unconditional width-`w` history validity for `pathCoreProg` under `PathCtxFits w c`. -/
theorem validHistory_pathCoreProg {w : ℕ} {c : PathCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : PathCtxFits w c)
    (hfr : c.wsBase + pathScratch c.s ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (pathCoreProg c)) := by
  unfold pathCoreProg; dsimp only
  have hv1 := validHistory_floydWarshallProg hwf hfit hfr
  refine validHistory_bind_step hv1 ?_; rw [clientState_width]
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c)
  have hw1 : Memory.WellFormed w s1 := wellFormed_clientState hwf hv1
  have hfr1 : c.wsBase + pathScratch c.s ≤ s1.frontier :=
    hfr.trans (Memory.frontier_le_clientState (w := 0) _ _)
  have hv2 := validHistory_eccRadProg hw1 hfr1
  refine validHistory_bind_step hv2 ?_; rw [clientResult_width, clientState_width]
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c)
  have hw2 : Memory.WellFormed w s2 := wellFormed_clientState hw1 hv2
  have hfr2 : c.wsBase + pathScratch c.s ≤ s2.frontier :=
    hfr1.trans (Memory.frontier_le_clientState (w := 0) _ _)
  split_ifs with hrho
  · have hv3 := validHistory_componentsProg hw2 hfit hfr2
    refine validHistory_bind_step hv3 ?_; rw [clientState_width]
    set s3 := (Memory.spec 0).clientState s2 (componentsProg c)
    have hw3 : Memory.WellFormed w s3 := wellFormed_clientState hw2 hv3
    have hfr3 : c.wsBase + pathScratch c.s ≤ s3.frontier :=
      hfr2.trans (Memory.frontier_le_clientState (w := 0) _ _)
    have hv4 := validHistory_reqProg hw3 hrho hfr3
    refine validHistory_bind_step hv4 ?_; rw [clientState_width]
    set s4 := (Memory.spec 0).clientState s3 (reqProg (c, radRes.1))
    have hw4 : Memory.WellFormed w s4 := wellFormed_clientState hw3 hv4
    have hfr4 : c.wsBase + pathScratch c.s ≤ s4.frontier :=
      hfr3.trans (Memory.frontier_le_clientState (w := 0) _ _)
    exact validHistory_dpProg hw4 hfit hrho hfr4
  · exact validHistory_pure _ _ _

/-- **Full functional specification of `pathCoreProg`**: on any connected graph `H` on `Fin c.s`
(`2 ≤ c.s`) whose adjacency matrix sits at `c.adjBase` disjoint from `c.wsBase`, `pathCoreProg c`
returns `pathBroadcastDominationNumber H`, leaves an `IsOptimalPathBroadcast H` at
`[c.outBase, c.outBase + c.s)`, preserves `s.frontier`, and leaves all memory outside
`[c.wsBase, c.wsBase + pathScratch c.s)` untouched. -/
theorem pathCoreProg_spec {c : PathCtx} (H : SimpleGraph (Fin c.s)) [DecidableRel H.Adj]
    (hs2 : 2 ≤ c.s) (hH : H.Connected) (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    {s : Memory.State} (hadj : HoldsAdj H c.adjBase s.mem) :
    let res := (Memory.spec 0).clientResult s (pathCoreProg c)
    let s' := (Memory.spec 0).clientState s (pathCoreProg c)
    res = pathBroadcastDominationNumber H ∧
    IsOptimalPathBroadcast H (fun v : Fin c.s => s'.mem (c.outBase + v.1)) ∧
    s'.frontier = s.frontier ∧
    (∀ a, (a < c.wsBase ∨ c.wsBase + pathScratch c.s ≤ a) → s'.mem a = s.mem a) := by
  -- Phase 1a: Floyd–Warshall APSP.
  have hfw := floydWarshallProg_spec H hdisj hadj
  set s1 := (Memory.spec 0).clientState s (floydWarshallProg c)
  have hdist1 : ∀ u v : Fin c.s, s1.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v :=
    fun u v => (hfw.2.2 u v).2.2 (hH u v)
  -- Phase 1b: Eccentricities and radius.
  have hecc := eccRadProg_spec H hH hdist1
  set s2 := (Memory.spec 0).clientState s1 (eccRadProg c)
  set radRes := (Memory.spec 0).clientResult s1 (eccRadProg c)
  have hrho_eq : radRes.1 = graphRadius H := hecc.2.2.1
  have hrho_lt : radRes.1 < c.s := by
    rw [hrho_eq]
    have h1 := (graphRadius_le_diam hH).trans_lt (diam_lt_card hH)
    simpa [Fintype.card_fin] using h1
  have hlo := c.layout_spec
  have hadj2 : HoldsAdj H c.adjBase s2.mem := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    rw [hecc.2.2.2.2.2 _ (Or.inl (by omega)), hfw.2.1 _ (Or.inl (by omega))]
    exact hadj u v
  have hdist2 : ∀ u v : Fin c.s, s2.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    rw [hecc.2.2.2.2.2 _ (Or.inl (by omega))]
    exact hdist1 u v
  -- Phase 2: Components.
  have hcomp := componentsProg_spec H hH hdisj hadj2 hdist2
  set s3 := (Memory.spec 0).clientState s2 (componentsProg c)
  have hdist3 : ∀ u v : Fin c.s, s3.mem (c.distBase + u.1 * c.s + v.1) = H.dist u v := fun u v => by
    have hlt := List.mul_add_lt_sq u.2 v.2
    rw [hcomp.2.1 _ (Or.inl (by omega))]
    exact hdist2 u v
  -- Phase 3: Requirement table.
  have hreq := reqProg_spec H hH hrho_lt hdist3
  set s4 := (Memory.spec 0).clientState s3 (reqProg (c, radRes.1))
  -- Assemble `HoldsCompAndReq H radRes.1 s4.mem`.
  have hlt_req : ∀ a, a < c.reqBase → s4.mem a = s3.mem a := fun a ha => hreq.2.1 a (Or.inl ha)
  have htbl4 : HoldsCompAndReq H radRes.1 s4.mem := by
    refine ⟨hrho_eq, fun u v => ?_, fun v => ?_, fun v p hp1 hp2 => ?_,
      fun v w p hp1 hp2 hkp b hb => ?_⟩
    · have hlt := List.mul_add_lt_sq u.2 v.2
      rw [hlt_req _ (by omega)]
      exact hdist3 u v
    · rw [hlt_req _ (by omega), hcomp.2.1 _ (Or.inl (by omega))]
      exact hecc.2.1 v
    · have hlt_vp := List.mul_add_lt_sq v.2 hp2
      have hkap_eq : s4.mem (c.kappaBase + v.1 * c.s + p) = s3.mem (c.kappaBase + v.1 * c.s + p) :=
        hlt_req _ (by omega)
      have hlbl_eq : ∀ u : Fin c.s, s4.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) =
          s3.mem (c.compLblBase + (v.1 * c.s + p) * c.s + u.1) := fun u => by
        have h2 : (v.1 * c.s + p + 1) * c.s ≤ c.s * c.s * c.s := Nat.mul_le_mul_right c.s hlt_vp
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact hlt_req _ (by omega)
      have hsz_eq : ∀ b < 2, s4.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) =
          s3.mem (c.compSzBase + (v.1 * c.s + p) * 2 + b) := fun b hb =>
        hlt_req _ (by omega)
      obtain ⟨h1, h2⟩ := hcomp.2.2 v p hp1 hp2
      rw [hkap_eq]
      refine ⟨h1, fun hle => ?_⟩
      obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h2 hle
      have hsz0 := hsz_eq 0 (by omega); rw [Nat.add_zero] at hsz0
      refine ⟨fun u => by rw [hlbl_eq u]; exact ha u,
        fun u => by rw [hlbl_eq u]; exact hb u,
        fun b hbl => by rw [hsz_eq b hbl, hc b hbl]; congr 1; ext u; simp [hlbl_eq u],
        fun u hu y hy => by rw [hlbl_eq u, hlbl_eq y]; exact hd u hu y hy,
        fun h0 => by rw [hsz0, hsz_eq 1 (by omega)]; exact he h0,
        fun h1' => by rw [hsz0, hsz_eq 1 (by omega)]; exact hf h1',
        fun h2' => by rw [hsz0, hsz_eq 1 (by omega)]; exact hg h2'⟩
    · have hlt_vp := List.mul_add_lt_sq v.2 (lt_of_le_of_lt hp2 hrho_lt)
      have hkap_eq : s4.mem (c.kappaBase + v.1 * c.s + p) = s3.mem (c.kappaBase + v.1 * c.s + p) :=
        hlt_req _ (by omega)
      have hreq_eq := hreq.2.2 v w p hp1 hp2 (hkap_eq ▸ hkp) b hb
      rw [hreq_eq]; congr 1; ext u; simp only [Set.mem_ofPred_eq]
      have h2 : (v.1 * c.s + p + 1) * c.s ≤ c.s * c.s * c.s := Nat.mul_le_mul_right c.s hlt_vp
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [hlt_req _ (by omega)]
  -- Phase 4: Dynamic programming & reconstruction.
  have hdp := dpProg_spec hs2 hH hrho_lt htbl4
  -- Stitch `pathCoreProg` evaluation.
  dsimp only [pathCoreProg]
  rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind]
  dsimp only [radRes, s1] at hrho_lt
  simp only [hrho_lt, ↓reduceIte]
  rw [clientResult_bind, clientResult_bind, clientState_bind, clientState_bind]
  refine ⟨hdp.1, hdp.2.1,
    hdp.2.2.1.trans (hreq.1.trans (hcomp.1.trans (hecc.1.trans hfw.1))), fun a ha => ?_⟩
  have ha_dp : a < c.dpDistBase ∨ c.outBase + c.s ≤ a := by omega
  have ha_req : a < c.reqBase ∨ c.dpDistBase ≤ a := by omega
  have ha_comp : a < c.curCompBase ∨ c.reqBase ≤ a := by omega
  have ha_ecc : a < c.eccBase ∨ c.eccBase + c.s ≤ a := by omega
  have ha_fw : a < c.distBase ∨ c.distBase + c.s * c.s ≤ a := by omega
  exact (hdp.2.2.2 a ha_dp).trans ((hreq.2.1 a ha_req).trans
    ((hcomp.2.1 a ha_comp).trans ((hecc.2.2.2.2.2 a ha_ecc).trans (hfw.2.1 a ha_fw))))

/-- `fastPathBroadcastProg` compiles to `Basis.exact` with frontier-bounded accesses and `O(s^2)`
local work. -/
theorem fastPathBroadcastProg_realizesBounded :
    RealizesBounded .exact fastPathBroadcastProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        2 + s.mem 1 * s.mem 1 ≤ s.frontier ∧
        Fits w (s.frontier + pathScratch (s.mem 1) + 16))
      (fun _ s => 3 * (s.mem 1 * (s.mem 1 + 1)) + 6 * s.mem 1) := by
  unfold fastPathBroadcastProg
  realize [pathCoreProg_realizesBounded, fillRangeProg_realizesBounded]
  all_goals
    obtain ⟨hfr, hfit⟩ := h
    first
    | exact ⟨hfr, hfit⟩
    | (apply hfit.of_le
       have hlay := (PathCtx.mk (s.mem 1) 2 s.frontier).layout_spec
       dsimp only at hlay; omega)
    | (split_ifs <;> omega)

/-- **Theorem 1.1 / Theorem 4.6 (`thm:path`)**: There exists a single uniform, width-blind,
randomness-free Word-RAM program (`Program .standard R` and structured `Code .standard R`)
implementing Algorithm 1 (`Fast-Path-Broadcast`) that, for every connected unweighted graph `H`
on `Fin s` (`1 ≤ s`) and every word width `w` with `Fits w (pathWorkspace s + 16)`:
* runs in `O(s^3)` time (`steps + 1 ≤ C_time * (s + 1)^3`),
* uses `O(s^3)` space (`y.regs frontier = pathWorkspace s ≤ C_space * (s + 1)^3`) with every
  load and store strictly below `y.regs frontier` (`ExecBounded`),
* returns `0` with the zero broadcast when `s = 1` (convention `γ_path(K_1) = 0`), and
* returns `pathBroadcastDominationNumber H` with an `IsOptimalPathBroadcast H` at
  `fun v : Fin s => y.mem (pathOutAddr s v.1)` when `2 ≤ s`. -/
theorem exists_fastPathBroadcast_program :
    ∃ (r C_time C_space pc : ℕ) (code : Code .standard r) (prog : Program .standard r)
      (frontier : Fin r) (out : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (s w : ℕ) (H : SimpleGraph (Fin s)) [DecidableRel H.Adj],
        1 ≤ s → H.Connected → Fits w (pathWorkspace s + 16) →
        ∃ y steps res,
          ExecBounded w (y.regs frontier) code (Data.init (encodeGraph H)) y steps ∧
          Runs w prog (State.init (encodeGraph H)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          y.regs out = res ∧
          y.regs frontier = pathWorkspace s ∧
          y.regs frontier ≤ C_space * (s + 1) ^ 3 ∧
          steps + 1 ≤ C_time * (s + 1) ^ 3 ∧
          (s = 1 → res = 0 ∧ ∀ v : Fin s, y.mem (pathOutAddr s v.1) = 0) ∧
          (2 ≤ s → res = pathBroadcastDominationNumber H ∧
            IsOptimalPathBroadcast H (fun v : Fin s => y.mem (pathOutAddr s v.1))) := by
  obtain ⟨r, C, pc, code, prog, frontier, out, hnw, hrf, hrun⟩ :=
    exists_bounded_standard_program_of_realizesBounded fastPathBroadcastProg_realizesBounded
  refine ⟨r, C * 85 + 1, 16, pc, code, prog, frontier, out, hnw, hrf, ?_⟩
  intro s w H _ hs1 hH hw
  set words := encodeGraph H
  set s0 := Memory.State.init words
  have hmem1 : s0.mem 1 = s := init_mem_one_encodeGraph H
  have hfr0 : s0.frontier = 2 + s * s := init_frontier_encodeGraph H
  have hlen : words.length = 1 + s * s := length_encodeGraph H
  have hws := pathWorkspace_spec s
  have hw_len : Fits w (words.length + 1) := hw.of_le (by rw [hlen]; omega)
  have hin : InputFits w words := inputFits_encodeGraph H (hw.of_le (by omega))
  have hsafe : 2 + s0.mem 1 * s0.mem 1 ≤ s0.frontier ∧
      Fits w (s0.frontier + pathScratch (s0.mem 1) + 16) := by
    rw [hmem1, hfr0]; exact ⟨le_rfl, hw⟩
  have hwf0 : Memory.WellFormed w s0 := Memory.wellFormed_init hin hw_len
  have hvh : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (fastPathBroadcastProg ())) := by
    unfold fastPathBroadcastProg; dsimp only
    refine validHistory_read_bind (by rw [hfr0]; omega) ?_
    rw [hmem1]
    refine validHistory_allocDirty_bind (by rw [hfr0]; exact hw.of_le (by omega)) ?_
    rw [hfr0]
    set s1 : Memory.State := ⟨s0.mem, 2 + s * s + pathScratch s⟩
    have hwf1 : Memory.WellFormed w s1 := by
      have h0 := wellFormed_clientState hwf0 (validHistory_allocDirty (k := pathScratch s) (by
        rw [hfr0]; exact hw.of_le (by omega)))
      rwa [clientState_allocDirty, hfr0] at h0
    split_ifs with hs2
    · exact validHistory_pathCoreProg hwf1 ⟨le_rfl, hw⟩ le_rfl
    · refine validHistory_bind_step (validHistory_fillRangeProg hwf1
          (by rw [PathCtx.outBase_add_s]) (fits_zero w))
        (validHistory_pure _ _ _)
  obtain ⟨y, steps, hexec, hruns, hhalt, hout_reg, hmem_st, hsteps⟩ :=
    hrun w words hw_len hin hsafe hvh
  -- Evaluate `fastPathBroadcastProg ()` on `s0`.
  set s1 : Memory.State := ⟨s0.mem, 2 + s * s + pathScratch s⟩
  have hadj1 : HoldsAdj H 2 s1.mem := holdsAdj_init_encodeGraph H
  set res := (Memory.spec 0).clientResult s0 (fastPathBroadcastProg ())
  set sf := (Memory.spec 0).clientState s0 (fastPathBroadcastProg ())
  have hcost : memoryCost (fastPathBroadcastProg ()) s0 ≤
      42 * (s * s * s) + 27 * (s * s) + 4 * s + 2 := by
    unfold fastPathBroadcastProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hmem1,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, clientState_allocDirty,
      hfr0]
    split_ifs with hs2
    · have hc := memoryCost_pathCoreProg_le ⟨s, 2, 2 + s * s⟩ s1
      dsimp only [s1] at hc; omega
    · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have hf := memoryCost_fillRangeProg_le (PathCtx.mk s 2 (2 + s * s)).outBase 0 s s1
      dsimp only [s1] at hf; omega
  have hsteps_cub : steps + 1 ≤ (C * 85 + 1) * (s + 1) ^ 3 := by
    have hexp : (s + 1) ^ 3 = s * s * s + 3 * (s * s) + 3 * s + 1 := by ring
    have hwork_le : memoryCost (fastPathBroadcastProg ()) s0 +
        (3 * (s0.mem 1 * (s0.mem 1 + 1)) + 6 * s0.mem 1) + 1 ≤ 85 * (s + 1) ^ 3 := by
      rw [hmem1]; nlinarith
    have hmul : C * (memoryCost (fastPathBroadcastProg ()) s0 +
        (3 * (s0.mem 1 * (s0.mem 1 + 1)) + 6 * s0.mem 1) + 1) ≤ C * (85 * (s + 1) ^ 3) :=
      Nat.mul_le_mul_left C hwork_le
    nlinarith
  have hfr_eq : sf.frontier = pathWorkspace s := by
    dsimp only [sf, fastPathBroadcastProg]
    rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr0]
    split_ifs with hs2
    · exact (pathCoreProg_spec (c := ⟨s, 2, 2 + s * s⟩) (s := s1) H hs2 hH le_rfl hadj1).2.2.1
    · rw [clientState_bind, clientState_pure]
      exact (fillRangeProg_spec _ _ _ s1).1
  have hy_fr : y.regs frontier = pathWorkspace s := by
    have := congrArg Memory.State.frontier hmem_st
    simpa [memoryState] using this.trans hfr_eq
  have hy_mem : y.mem = sf.mem := by
    have := congrArg Memory.State.mem hmem_st
    simpa [memoryState] using this
  refine ⟨y, steps, res, hexec, hruns, hhalt, hout_reg, hy_fr,
    hy_fr.le.trans (pathWorkspace_le s), hsteps_cub, ?_, ?_⟩
  · intro hs_eq
    have hnot2 : ¬ 2 ≤ s := by omega
    have hres_eq : res = 0 := by
      dsimp only [res, fastPathBroadcastProg]
      rw [clientResult_bind_read, hmem1, clientResult_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hnot2, ↓reduceIte, clientResult_bind, clientResult_pure]
    refine ⟨hres_eq, fun v => ?_⟩
    rw [hy_mem]
    dsimp only [sf, fastPathBroadcastProg]
    rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
      clientState_allocDirty, hfr0]
    simp only [hnot2, ↓reduceIte]
    rw [clientState_bind, clientState_pure]
    exact (fillRangeProg_spec (PathCtx.mk s 2 (2 + s * s)).outBase 0 s s1).2.1 v.1 v.2
  · intro hs2
    have hpc := pathCoreProg_spec (c := ⟨s, 2, 2 + s * s⟩) (s := s1) H hs2 hH le_rfl hadj1
    have hres_eq : res = pathBroadcastDominationNumber H := by
      dsimp only [res, fastPathBroadcastProg]
      rw [clientResult_bind_read, hmem1, clientResult_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hs2, ↓reduceIte]
      exact hpc.1
    have hout_eq : (fun v : Fin s => y.mem (pathOutAddr s v.1)) =
        (fun v : Fin s => ((Memory.spec 0).clientState s1
          (pathCoreProg ⟨s, 2, 2 + s * s⟩)).mem ((PathCtx.mk s 2 (2 + s * s)).outBase + v.1)) := by
      funext v; rw [hy_mem]
      dsimp only [sf, fastPathBroadcastProg]
      rw [clientState_bind_read, hmem1, clientState_bind, clientResult_allocDirty,
        clientState_allocDirty, hfr0]
      simp only [hs2, ↓reduceIte]
      rfl
    rw [hout_eq]
    exact ⟨hres_eq, hpc.2.1⟩

end PathCoreAndStandalone

end Papers.arxiv_2605_20526
