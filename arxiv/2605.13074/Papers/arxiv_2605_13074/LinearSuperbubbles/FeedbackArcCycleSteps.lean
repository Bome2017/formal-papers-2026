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
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3b Word-RAM Steps (Passes 1–6): Cycle Extraction, Off-Cycle Graph, and Kahn Sort

Implements and certifies the first six `O(n + m)` Word-RAM passes of the linear-time size-1
feedback-arc algorithm (`FeedbackArcSpec`, `FeedbackArcPure`):

1. `buildNextArcProg`: scans the arc-pair buffer `pairB[0..2m-1]` to store one outgoing arc per
   vertex in `nextArcB[0..n-1]`.
2. `walkOrbitProg`: follows `nextArcB` from vertex `0` until the first repeated vertex, producing
   a `SimpleArcCycle M` (`simpleCycleOfOrbit`) stored in `orbVertB[cycStart..cycEnd-1]` and
   `orbArcB[cycStart..cycEnd-1]`.
3. `markCycleProg`: writes `cycIdx1 γ v` into `cycIdx1B[v]` and `e ∈ γ.arcSet` into
   `onCycArcB[e]`.
4. `emitOffPairsProg`: emits `offPairs M γ` into `offPairB` while accumulating exact in-degrees
   of `offGraph M γ` into `inDegB`.
5. `kahnInitProg` & `kahnProg`: runs Kahn's algorithm on the off-cycle CSR (`offOffB`, `offEdgeB`),
   producing either a full topological ordering `IsTopoOrderOff M γ Q` (`qTail = M.n`) or a
   nonempty closed positive-in-degree witness proving `¬Relation.Acyclic (M.EdgeOff γ.arcSet)`
   (`qTail < M.n`).

## Main definitions

* `Papers.«arxiv-2605.13074».MultiPairsAt`: flat arc-pair encoding of a `MultiDigraph`.
* `Papers.«arxiv-2605.13074».buildNextArcProg`, `Papers.«arxiv-2605.13074».walkOrbitProg`,
  `Papers.«arxiv-2605.13074».markCycleProg`, `Papers.«arxiv-2605.13074».emitOffPairsProg`,
  `Papers.«arxiv-2605.13074».kahnInitProg`, `Papers.«arxiv-2605.13074».kahnProg`: standalone
  loop wrappers certified over `Basis.exact`.

## Main results

* `Papers.«arxiv-2605.13074».buildNextArc_spec`, `Papers.«arxiv-2605.13074».walkOrbit_spec`,
  `Papers.«arxiv-2605.13074».markCycle_spec`, `Papers.«arxiv-2605.13074».emitOffPairs_spec`,
  `Papers.«arxiv-2605.13074».kahnInit_spec`, `Papers.«arxiv-2605.13074».kahn_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-- Flat arc-pair encoding of a `MultiDigraph`: arc `e` is stored as `(M.src e, M.dst e)` at
addresses `pairB + 2 * e` and `pairB + 2 * e + 1`. -/
@[expose] def MultiPairsAt (M : MultiDigraph) (pairB : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ e : Fin M.m, mem (pairB + e.val + e.val) = (M.src e).val ∧
    mem (pairB + e.val + e.val + 1) = (M.dst e).val

theorem multiPairsAt_of_pairsAt {M : MultiDigraph} {pairB : ℕ} {mem : ℕ → ℕ}
    (hp : PairsAt (List.ofFn fun e : Fin M.m => (M.src e, M.dst e)) pairB mem) :
    MultiPairsAt M pairB mem := fun e => by
  have h1 := hp e.val (by simp [e.isLt])
  simpa using h1

/-! ### Pass 1: Build `nextArcB[0..n-1]` -/

/-- Single arc step recording an arbitrary outgoing arc `nextArc[u]` per vertex. -/
def buildNextArcStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((pairB, nextArcB), e) => do
    let u ← Memory.read (pairB + e + e)
    Memory.write (nextArcB + u) e
    pure (e + 1)

/-- Realization precondition for `buildNextArcStep`. -/
@[expose] def buildNextArcSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((pairB, nextArcB), e) := d
  Fits w (pairB + e + e) ∧ Fits w (nextArcB + s.mem (pairB + e + e)) ∧ Fits w (e + 1)

theorem buildNextArcStep_realizes :
    Realizes .exact buildNextArcStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) buildNextArcSafe (fun _ _ => 0) := by
  unfold buildNextArcStep
  realize
  all_goals (
    rcases d with ⟨⟨pB, naB⟩, e⟩
    dsimp only [buildNextArcSafe] at h ⊢
    first | exact h.1.of_le (by omega) | exact h.2.1 | exact h.2.2)

/-- Iterated Word-RAM pass populating the outgoing arc table `nextArc`. -/
@[expose] def buildNextArcProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | (env, m) => iterate buildNextArcStep env m 0

theorem buildNextArcProg_realizes :
    Realizes .exact buildNextArcProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe buildNextArcStep buildNextArcSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold buildNextArcProg
  realize [buildNextArcStep_realizes]
  rcases d with ⟨env, m⟩
  refine iterationSafe_map (step := buildNextArcStep) (safe := buildNextArcSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem buildNextArc_spec (M : MultiDigraph) (hm : 0 < M.m)
    (hsc : ∀ u v : Fin M.n, Relation.ReflTransGen M.EdgeAll u v)
    {w pairB nextArcB : ℕ} (hdp : pairB + 2 * M.m ≤ nextArcB)
    (hfit : Fits w (nextArcB + M.n + M.m + 1))
    {s : Memory.State} (hfr : nextArcB + M.n ≤ s.frontier)
    (hpairs : MultiPairsAt M pairB s.mem) :
    let prog := buildNextArcProg ((pairB, nextArcB), M.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe buildNextArcStep buildNextArcSafe w (pairB, nextArcB) M.m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * M.m ∧
    t.frontier = s.frontier ∧
    (∃ nextArc : Fin M.n → Fin M.m,
      (∀ v : Fin M.n, M.src (nextArc v) = v) ∧
      (∀ v : Fin M.n, t.mem (nextArcB + v.val) = (nextArc v).val)) ∧
    (∀ a, a < nextArcB ∨ nextArcB + M.n ≤ a → t.mem a = s.mem a) := by
  have hgo : ∀ (rem e : ℕ) (t : Memory.State),
      e + rem = M.m → t.frontier = s.frontier →
      (∀ v : Fin M.n, (∃ idx : Fin M.m, idx.val < e ∧ M.src idx = v) →
        ∃ idx : Fin M.m, t.mem (nextArcB + v.val) = idx.val ∧ M.src idx = v) →
      (∀ a, a < nextArcB ∨ nextArcB + M.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate buildNextArcStep (pairB, nextArcB) rem e
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe buildNextArcStep buildNextArcSafe w (pairB, nextArcB) rem e t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin M.n, (∃ idx : Fin M.m, idx.val < M.m ∧ M.src idx = v) →
        ∃ idx : Fin M.m, tEnd.mem (nextArcB + v.val) = idx.val ∧ M.src idx = v) ∧
      (∀ a, a < nextArcB ∨ nextArcB + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t hsum hfr_t hna hout
      have he : e = M.m := by omega
      subst he
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun v hv => by unfold iterate; rw [clientState_pure]; exact hna v hv,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t hsum hfr_t hna hout
      have he_lt : e < M.m := by omega
      let eF : Fin M.m := ⟨e, he_lt⟩
      have hu_mem : t.mem (pairB + e + e) = (M.src eF).val :=
        (hout _ (Or.inl (by omega))).trans (hpairs eF).1
      set t1 : Memory.State := ⟨Function.update t.mem (nextArcB + (M.src eF).val) e, t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t
          (buildNextArcStep ((pairB, nextArcB), e)) = e + 1 := by
        unfold buildNextArcStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (buildNextArcStep ((pairB, nextArcB), e)) = t1 := by
        unfold buildNextArcStep
        rw [clientState_bind_read, hu_mem, clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildNextArcStep ((pairB, nextArcB), e))) := by
        unfold buildNextArcStep
        refine validHistory_read_bind (by omega) ?_
        rw [hu_mem]
        exact validHistory_write_bind (by have := (M.src eF).isLt; omega)
          (hfit.of_le (by omega)) (validHistory_pure _ _ _)
      have hmc1 : memoryCost (buildNextArcStep ((pairB, nextArcB), e)) t ≤ 2 := by
        unfold buildNextArcStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : buildNextArcSafe w ((pairB, nextArcB), e) t := by
        dsimp only [buildNextArcSafe]; rw [hu_mem]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := (M.src eF).isLt; omega),
          hfit.of_le (by omega)⟩
      have hna1 : ∀ v : Fin M.n, (∃ idx : Fin M.m, idx.val < e + 1 ∧ M.src idx = v) →
          ∃ idx : Fin M.m, t1.mem (nextArcB + v.val) = idx.val ∧ M.src idx = v := by
        intro v ⟨idx, hlt, hsrc⟩
        by_cases hv : v = M.src eF
        · subst hv; refine ⟨eF, ?_, rfl⟩; dsimp only [t1]; rw [Function.update_self]
        · have hne : nextArcB + v.val ≠ nextArcB + (M.src eF).val :=
            fun h => hv (Fin.ext (by omega))
          have hlt' : idx.val < e := by
            by_contra hge
            have heq : idx = eF := Fin.ext (by dsimp only [eF]; omega)
            exact hv (heq ▸ hsrc).symm
          obtain ⟨j, hj1, hj2⟩ := hna v ⟨idx, hlt', hsrc⟩
          exact ⟨j, by dsimp only [t1]; rw [Function.update_of_ne hne, hj1], hj2⟩
      have hout1 : ∀ a, a < nextArcB ∨ nextArcB + M.n ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1]
        rw [Function.update_of_ne (by have := (M.src eF).isLt; rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (e + 1) t1 (by omega) hfr_t hna1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  have hres := hgo M.m 0 s (Nat.zero_add _) rfl (fun _ ⟨_, h, _⟩ => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_, hres.2.2.2.2.2⟩
  classical
  have hall : ∀ v : Fin M.n, ∃ idx : Fin M.m,
      ((Memory.spec 0).clientState s (buildNextArcProg ((pairB, nextArcB), M.m))).mem
        (nextArcB + v.val) = idx.val ∧ M.src idx = v := fun v => by
    obtain ⟨e, he⟩ := forall_exists_src_of_stronglyConnected hm hsc v
    exact hres.2.2.2.2.1 v ⟨e, e.isLt, he⟩
  exact ⟨fun v => (hall v).choose, fun v => (hall v).choose_spec.2,
    fun v => (hall v).choose_spec.1⟩

/-! ### Pass 2: Deterministic orbit walk extracting a `SimpleArcCycle M` -/

/-- Single orbit step following `nextArc` until a repeated vertex closes a cycle. -/
def walkOrbitStep :
    (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), n), ((cur, stp), (_found, _cs))) => do
    let vp ← Memory.read (visitPosB + cur)
    if vp ≤ n then
      pure ((cur, stp), (1, vp))
    else
      Memory.write (visitPosB + cur) stp
      Memory.write (orbVertB + stp) cur
      let e ← Memory.read (nextArcB + cur)
      Memory.write (orbArcB + stp) e
      let nxt ← Memory.read (pairB + e + e + 1)
      pure ((nxt, stp + 1), (0, 0))

/-- Realization precondition for `walkOrbitStep`. -/
@[expose] def walkOrbitSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) : Prop :=
  let ((((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), _n), ((cur, stp), _)) := d
  let e := s.mem (nextArcB + cur)
  Fits w (visitPosB + cur) ∧ Fits w 1 ∧
  Fits w (orbVertB + stp) ∧ Fits w (nextArcB + cur) ∧ Fits w (orbArcB + stp) ∧
  Fits w (pairB + e + e + 1) ∧ Fits w (stp + 1) ∧
  nextArcB + cur ≠ visitPosB + cur ∧ nextArcB + cur ≠ orbVertB + stp

theorem walkOrbitStep_realizes :
    Realizes .exact walkOrbitStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) walkOrbitSafe (fun _ _ => 0) := by
  unfold walkOrbitStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨pB, naB⟩, ⟨vpB, ovB, oaB⟩⟩, n⟩, ⟨⟨cur, stp⟩, ⟨fnd, cs⟩⟩⟩
    dsimp only [walkOrbitSafe] at h ⊢
    obtain ⟨hvp, hf1, hov, hna, hoa, hpe, hsp, h1, h2⟩ := h
    first
    | exact hvp | exact hf1 | exact hov | exact hna | exact hoa | exact hsp
    | (rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact hpe.of_le (by omega)))

theorem memoryCost_walkOrbitStep_le
    (x : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (walkOrbitStep x) s ∧ memoryCost (walkOrbitStep x) s ≤ 6 := by
  rcases x with ⟨⟨⟨⟨pB, naB⟩, ⟨vpB, ovB, oaB⟩⟩, n⟩, ⟨⟨cur, stp⟩, ⟨fnd, cs⟩⟩⟩
  unfold walkOrbitStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_read, memoryCost_pure]; omega

/-- Iterated Word-RAM pass tracing a functional orbit to locate a simple cycle. -/
@[expose] def walkOrbitProg :
    (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (env, n) =>
    boundedWhile (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0)
      walkOrbitStep (env, n) (n + 1) ((0, 0), (0, 0))

theorem walkOrbitProg_realizes :
    Realizes .exact walkOrbitProg (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d s =>
        Fits w (d.2 + 1) ∧
        whileSafe (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0) walkOrbitStep walkOrbitSafe w
          d (d.2 + 1) ((0, 0), (0, 0)) s)
      (fun _ _ => 0) := by
  unfold walkOrbitProg
  have hpos : ∀ x s, 1 ≤ memoryCost (walkOrbitStep x) s := fun x s =>
    (memoryCost_walkOrbitStep_le x s).1
  realize [walkOrbitStep_realizes, hpos]
  intro _
  rcases d with ⟨⟨⟨pB, naB⟩, ⟨vpB, ovB, oaB⟩⟩, n⟩
  exact whileSafe_mono (s₁ := walkOrbitSafe)
    (s₂ := fun w x s => walkOrbitSafe w ((((pB, naB), (vpB, ovB, oaB)), n),
      (x.2.1.1, x.2.1.2), x.2.2.1, x.2.2.2) s) (fun _ _ hs => hs) h.2

theorem walkOrbit_spec (M : MultiDigraph) (hn : 0 < M.n)
    (nextArc : Fin M.n → Fin M.m) (hsrc : ∀ v : Fin M.n, M.src (nextArc v) = v)
    {w pairB nextArcB visitPosB orbVertB orbArcB : ℕ}
    (hdp : pairB + 2 * M.m ≤ nextArcB) (hdn : nextArcB + M.n ≤ visitPosB)
    (hdv : visitPosB + M.n ≤ orbVertB) (hdo : orbVertB + M.n ≤ orbArcB)
    (hfit : Fits w (orbArcB + M.n + 1))
    {s : Memory.State} (hfr : orbArcB + M.n ≤ s.frontier)
    (hpairs : MultiPairsAt M pairB s.mem)
    (hna : ∀ v : Fin M.n, s.mem (nextArcB + v.val) = (nextArc v).val)
    (hvp0 : ∀ v : Fin M.n, s.mem (visitPosB + v.val) = M.n + 1) :
    let env := (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), M.n)
    let prog := walkOrbitProg env
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    whileSafe (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0) walkOrbitStep walkOrbitSafe w
      env (M.n + 1) ((0, 0), (0, 0)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * M.n + 1 ∧
    t.frontier = s.frontier ∧
    (∃ (s0 t0 : ℕ) (γ : SimpleArcCycle M),
      s0 < t0 ∧ t0 ≤ M.n ∧ γ.len = t0 - s0 ∧ res.1.2 = t0 ∧ res.2.2 = s0 ∧
      (∀ i : Fin γ.len, t.mem (orbVertB + s0 + i.val) = (γ.verts i).val) ∧
      (∀ i : Fin γ.len, t.mem (orbArcB + s0 + i.val) = (γ.arcs i).val)) ∧
    (∀ a, a < visitPosB ∨ orbArcB + M.n ≤ a → t.mem a = s.mem a) := by
  let f : Fin M.n → Fin M.n := fun v => M.dst (nextArc v)
  let v0 : Fin M.n := ⟨0, hn⟩
  obtain ⟨t0, ht0_le, hdist, s0, hs0_lt, hrep⟩ := exists_orbit_repeat f v0
  let γ : SimpleArcCycle M := simpleCycleOfOrbit nextArc hsrc v0 hs0_lt hdist hrep
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  let env := (((pairB, nextArcB), (visitPosB, orbVertB, orbArcB)), M.n)
  have hbw_done : ∀ (rem : ℕ) (cur stp cs : ℕ) (t : Memory.State),
      let prog := boundedWhile (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0)
        walkOrbitStep env rem ((cur, stp), (1, cs))
      whileSafe (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0) walkOrbitStep walkOrbitSafe w
        env rem ((cur, stp), (1, cs)) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t = 0 ∧
      (Memory.spec 0).clientResult t prog = ((cur, stp), (1, cs)) ∧
      (Memory.spec 0).clientState t prog = t := by
    intro rem cur stp cs t
    cases rem with
    | zero =>
      refine ⟨by unfold whileSafe; dsimp only; omega, validHistory_pure _ _ _,
        by unfold boundedWhile; exact memoryCost_pure _ _,
        by unfold boundedWhile; exact clientResult_pure _ _,
        by unfold boundedWhile; exact clientState_pure _ _⟩
    | succ rem =>
      have hne : ¬(((cur, stp), (1, cs)).2.1 = 0) := by dsimp only; omega
      have hpeq : boundedWhile (fun _ (st : (ℕ × ℕ) × (ℕ × ℕ)) => st.2.1 = 0)
          walkOrbitStep env (rem + 1) ((cur, stp), (1, cs)) = pure ((cur, stp), (1, cs)) := by
        unfold boundedWhile; exact ite_eq_right hne
      refine ⟨by unfold whileSafe; rw [ite_eq_right hne]; trivial,
        by rw [hpeq]; exact validHistory_pure _ _ _,
        by rw [hpeq]; exact memoryCost_pure _ _,
        by rw [hpeq]; exact clientResult_pure _ _,
        by rw [hpeq]; exact clientState_pure _ _⟩
  have hgo : ∀ (rem stp : ℕ) (t : Memory.State),
      stp + rem = M.n + 1 → stp ≤ t0 → t.frontier = s.frontier →
      (∀ v : Fin M.n, t.mem (visitPosB + v.val) =
        if h : ∃ i < stp, orbitVert f v0 i = v then h.choose else M.n + 1) →
      (∀ i < stp, t.mem (visitPosB + (orbitVert f v0 i).val) = i) →
      (∀ i < stp, t.mem (orbVertB + i) = (orbitVert f v0 i).val) →
      (∀ i < stp, t.mem (orbArcB + i) = (nextArc (orbitVert f v0 i)).val) →
      (∀ a, a < visitPosB ∨ orbArcB + M.n ≤ a → t.mem a = s.mem a) →
      let st := (((orbitVert f v0 stp).val, stp), (0, 0))
      let prog := boundedWhile (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.2.1 = 0)
        walkOrbitStep env rem st
      let tEnd := (Memory.spec 0).clientState t prog
      whileSafe (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.2.1 = 0) walkOrbitStep walkOrbitSafe w
        env rem st t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * (t0 - stp) + 1 ∧
      tEnd.frontier = s.frontier ∧
      ((Memory.spec 0).clientResult t prog).1.2 = t0 ∧
      ((Memory.spec 0).clientResult t prog).2.2 = s0 ∧
      (∀ i < t0, tEnd.mem (orbVertB + i) = (orbitVert f v0 i).val) ∧
      (∀ i < t0, tEnd.mem (orbArcB + i) = (nextArc (orbitVert f v0 i)).val) ∧
      (∀ a, a < visitPosB ∨ orbArcB + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero => intro stp _ hsum hle; omega
    | succ rem ih =>
      intro stp t hsum hle hfr_t hvp_all hvp_hit hov_hit hoa_hit hout
      let curF : Fin M.n := orbitVert f v0 stp
      let st := ((curF.val, stp), (0, 0))
      have hcond : (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.2.1 = 0) env st := rfl
      have hbw := boundedWhile_succ_true
        (cond := fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.2.1 = 0)
        (body := walkOrbitStep) (g := env) (n := rem) (a := st) hcond
      by_cases hst_eq : stp = t0
      · subst hst_eq
        have hvp_cur : t.mem (visitPosB + curF.val) = s0 := by
          have : curF = orbitVert f v0 s0 := hrep.symm
          rw [this]; exact hvp_hit s0 hs0_lt
        have hs0_le : s0 ≤ M.n := by omega
        have hna_cur : t.mem (nextArcB + curF.val) = (nextArc curF).val :=
          (hout _ (Or.inl (by have := curF.isLt; omega))).trans (hna curF)
        have hres1 : (Memory.spec 0).clientResult t (walkOrbitStep (env, st)) =
            ((curF.val, stp), (1, s0)) := by
          unfold walkOrbitStep
          rw [clientResult_bind_read, hvp_cur, ite_eq_left hs0_le, clientResult_pure]
        have hst1 : (Memory.spec 0).clientState t (walkOrbitStep (env, st)) = t := by
          unfold walkOrbitStep
          rw [clientState_bind_read, hvp_cur, ite_eq_left hs0_le, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (walkOrbitStep (env, st))) := by
          unfold walkOrbitStep
          refine validHistory_read_bind (by rw [hfr_t]; have := curF.isLt; omega) ?_
          rw [hvp_cur, ite_eq_left hs0_le]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (walkOrbitStep (env, st)) t = 1 := by
          unfold walkOrbitStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hvp_cur, ite_eq_left hs0_le, memoryCost_pure]
        have hsafe1 : walkOrbitSafe w (env, st) t := by
          dsimp only [walkOrbitSafe, env, st]; rw [hna_cur]
          exact ⟨hfit.of_le (by have := curF.isLt; omega), hf1,
            hfit.of_le (by omega), hfit.of_le (by have := curF.isLt; omega),
            hfit.of_le (by omega), hfit.of_le (by have := (nextArc curF).isLt; omega),
            hfit.of_le (by omega),
            by have := curF.isLt; omega, by have := curF.isLt; omega⟩
        have hdn := hbw_done rem curF.val stp s0 t
        refine ⟨by unfold whileSafe; rw [ite_eq_left hcond]
                   exact ⟨hsafe1, by rw [hres1, hst1]; exact hdn.1⟩,
          by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hdn.2.1),
          by rw [hbw, memoryCost_bind', hres1, hst1, hdn.2.2.1]; omega,
          by rw [hbw, clientState_bind, hres1, hst1, hdn.2.2.2.2]; exact hfr_t,
          by rw [hbw, clientResult_bind, hres1, hst1, hdn.2.2.2.1],
          by rw [hbw, clientResult_bind, hres1, hst1, hdn.2.2.2.1],
          fun i hi => by rw [hbw, clientState_bind, hres1, hst1, hdn.2.2.2.2]; exact hov_hit i hi,
          fun i hi => by rw [hbw, clientState_bind, hres1, hst1, hdn.2.2.2.2]; exact hoa_hit i hi,
          fun a ha => by rw [hbw, clientState_bind, hres1, hst1, hdn.2.2.2.2]; exact hout a ha⟩
      · have hst_lt : stp < t0 := by omega
        have hnot_ex : ¬∃ i < stp, orbitVert f v0 i = curF := by
          rintro ⟨i, hi, heq⟩; exact hdist i stp hi hst_lt heq
        have hvp_cur : t.mem (visitPosB + curF.val) = M.n + 1 := by
          rw [hvp_all curF, dite_eq_right hnot_ex]
        have hnot_le : ¬(M.n + 1 ≤ M.n) := by omega
        let eF : Fin M.m := nextArc curF
        have hna_cur : t.mem (nextArcB + curF.val) = eF.val :=
          (hout _ (Or.inl (by have := curF.isLt; omega))).trans (hna curF)
        have hdst_cur : t.mem (pairB + eF.val + eF.val + 1) = (f curF).val :=
          (hout _ (Or.inl (by have := eF.isLt; omega))).trans (hpairs eF).2
        set m1 := Function.update t.mem (visitPosB + curF.val) stp
        set m2 := Function.update m1 (orbVertB + stp) curF.val
        set t1 : Memory.State := ⟨Function.update m2 (orbArcB + stp) eF.val, t.frontier⟩
        have hna_m2 : m2 (nextArcB + curF.val) = eF.val := by
          dsimp only [m2, m1]
          rw [Function.update_of_ne (by have := curF.isLt; omega),
            Function.update_of_ne (by have := curF.isLt; omega), hna_cur]
        have hdst_t1 : t1.mem (pairB + eF.val + eF.val + 1) = (f curF).val := by
          dsimp only [t1, m2, m1]
          rw [Function.update_of_ne (by have := eF.isLt; omega),
            Function.update_of_ne (by have := eF.isLt; omega),
            Function.update_of_ne (by have := eF.isLt; omega), hdst_cur]
        have hres1 : (Memory.spec 0).clientResult t (walkOrbitStep (env, st)) =
            (((orbitVert f v0 (stp + 1)).val, stp + 1), (0, 0)) := by
          unfold walkOrbitStep
          rw [clientResult_bind_read, hvp_cur, ite_eq_right hnot_le,
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_read]
          change ((Memory.spec 0).clientResult _ (do
            Memory.write (orbArcB + stp) (m2 (nextArcB + curF.val))
            let nxt ← Memory.read (pairB + m2 (nextArcB + curF.val) + m2 (nextArcB + curF.val) + 1)
            pure ((nxt, stp + 1), (0, 0)))) = _
          rw [hna_m2, clientResult_bind_write, clientResult_bind_read]
          change ((Memory.spec 0).clientResult t1 (pure ((t1.mem (pairB + eF.val + eF.val + 1),
            stp + 1), (0, 0)))) = _
          rw [hdst_t1, clientResult_pure]; rfl
        have hst1 : (Memory.spec 0).clientState t (walkOrbitStep (env, st)) = t1 := by
          unfold walkOrbitStep
          rw [clientState_bind_read, hvp_cur, ite_eq_right hnot_le,
            clientState_bind_write, clientState_bind_write, clientState_bind_read]
          change ((Memory.spec 0).clientState _ (do
            Memory.write (orbArcB + stp) (m2 (nextArcB + curF.val))
            let nxt ← Memory.read (pairB + m2 (nextArcB + curF.val) + m2 (nextArcB + curF.val) + 1)
            pure ((nxt, stp + 1), (0, 0)))) = t1
          rw [hna_m2, clientState_bind_write, clientState_bind_read, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (walkOrbitStep (env, st))) := by
          unfold walkOrbitStep
          refine validHistory_read_bind (by rw [hfr_t]; have := curF.isLt; omega) ?_
          rw [hvp_cur, ite_eq_right hnot_le]
          refine validHistory_write_bind (by rw [hfr_t]; have := curF.isLt; omega)
            (hfit.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; rw [hfr_t]; omega)
            (hfit.of_le (by have := curF.isLt; omega)) ?_
          refine validHistory_read_bind (by dsimp only; rw [hfr_t]; have := curF.isLt; omega) ?_
          change (Memory.spec w).ValidHistory ⟨m2, t.frontier⟩ ((Memory.spec w).clientHistory
            ⟨m2, t.frontier⟩ (do
              Memory.write (orbArcB + stp) (m2 (nextArcB + curF.val))
              let nxt ← Memory.read
                (pairB + m2 (nextArcB + curF.val) + m2 (nextArcB + curF.val) + 1)
              pure ((nxt, stp + 1), (0, 0))))
          rw [hna_m2]
          refine validHistory_write_bind (by dsimp only; rw [hfr_t]; omega)
            (hfit.of_le (by have := eF.isLt; omega)) ?_
          exact validHistory_read_bind (by dsimp only; rw [hfr_t]; have := eF.isLt; omega)
            (validHistory_pure _ _ _)
        have hmc1 : memoryCost (walkOrbitStep (env, st)) t ≤ 6 :=
          (memoryCost_walkOrbitStep_le _ _).2
        have hsafe1 : walkOrbitSafe w (env, st) t := by
          dsimp only [walkOrbitSafe, env, st]; rw [hna_cur]
          exact ⟨hfit.of_le (by have := curF.isLt; omega), hf1,
            hfit.of_le (by omega), hfit.of_le (by have := curF.isLt; omega),
            hfit.of_le (by omega), hfit.of_le (by have := eF.isLt; omega),
            hfit.of_le (by omega),
            by have := curF.isLt; omega, by have := curF.isLt; omega⟩
        have ht1_vp : ∀ v : Fin M.n, t1.mem (visitPosB + v.val) =
            if h : ∃ i < stp + 1, orbitVert f v0 i = v then h.choose else M.n + 1 := by
          intro v
          dsimp only [t1, m2, m1]
          rw [Function.update_of_ne (by have := v.isLt; omega),
            Function.update_of_ne (by have := v.isLt; omega)]
          by_cases hv : v = curF
          · subst hv
            rw [Function.update_self]
            have hex : ∃ i < stp + 1, orbitVert f v0 i = curF := ⟨stp, Nat.lt_succ_self _, rfl⟩
            rw [dite_eq_left hex]
            have hch := hex.choose_spec
            by_contra hne
            have hlt : hex.choose < stp := by omega
            exact hdist hex.choose stp hlt hst_lt hch.2
          · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))), hvp_all v]
            by_cases hex : ∃ i < stp, orbitVert f v0 i = v
            · have hex' : ∃ i < stp + 1, orbitVert f v0 i = v :=
                let ⟨i, hi, he⟩ := hex; ⟨i, by omega, he⟩
              rw [dite_eq_left hex, dite_eq_left hex']
              have h1 := hex.choose_spec; have h2 := hex'.choose_spec
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hdist _ _ hlt (by omega) (h1.2.trans h2.2.symm)
              · exact hdist _ _ hgt (by omega) (h2.2.trans h1.2.symm)
            · have hex' : ¬∃ i < stp + 1, orbitVert f v0 i = v := by
                rintro ⟨i, hi, he⟩
                by_cases hist : i = stp
                · subst hist; exact hv he.symm
                · exact hex ⟨i, by omega, he⟩
              rw [dite_eq_right hex, dite_eq_right hex']
        have ht1_vphit : ∀ i < stp + 1, t1.mem (visitPosB + (orbitVert f v0 i).val) = i := by
          intro i hi
          rw [ht1_vp]
          have hex : ∃ j < stp + 1, orbitVert f v0 j = orbitVert f v0 i := ⟨i, hi, rfl⟩
          rw [dite_eq_left hex]
          have hch := hex.choose_spec
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hdist _ _ hlt (by omega) hch.2
          · exact hdist _ _ hgt (by omega) hch.2.symm
        have ht1_ov : ∀ i < stp + 1, t1.mem (orbVertB + i) = (orbitVert f v0 i).val := by
          intro i hi; dsimp only [t1, m2, m1]
          rw [Function.update_of_ne (by omega)]
          by_cases his : i = stp
          · subst his; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega),
              Function.update_of_ne (by have := curF.isLt; omega)]
            exact hov_hit i (by omega)
        have ht1_oa : ∀ i < stp + 1, t1.mem (orbArcB + i) = (nextArc (orbitVert f v0 i)).val := by
          intro i hi; dsimp only [t1, m2, m1]
          by_cases his : i = stp
          · subst his; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by have := curF.isLt; omega)]
            exact hoa_hit i (by omega)
        have ht1_out : ∀ a, a < visitPosB ∨ orbArcB + M.n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1, m2, m1]
          rw [Function.update_of_ne (by rcases ha with h | h <;> omega),
            Function.update_of_ne (by rcases ha with h | h <;> omega),
            Function.update_of_ne (by have := curF.isLt; rcases ha with h | h <;> omega)]
          exact hout a ha
        have hih := ih (stp + 1) t1 (by omega) (by omega) hfr_t ht1_vp ht1_vphit ht1_ov ht1_oa
          ht1_out
        refine ⟨by unfold whileSafe; rw [ite_eq_left hcond]
                   exact ⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.1,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2⟩
  have hres := hgo (M.n + 1) 0 s (Nat.zero_add _) (Nat.zero_le _) rfl
    (fun v => by rw [dite_eq_right (by intro ⟨_, h, _⟩; omega)]; exact hvp0 v)
    (fun _ h => by omega) (fun _ h => by omega) (fun _ h => by omega) (fun _ _ => rfl)
  have hlen_γ : γ.len = t0 - s0 := rfl
  have hmc_all : memoryCost (walkOrbitProg env) s ≤ 6 * (t0 - 0) + 1 := hres.2.2.1
  refine ⟨hres.1, hres.2.1, le_trans hmc_all (by omega), hres.2.2.2.1,
    ⟨s0, t0, γ, hs0_lt, ht0_le, rfl, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
      fun i => by
        rw [Nat.add_assoc]; exact hres.2.2.2.2.2.2.1 (s0 + i.val) (by have := i.isLt; omega),
      fun i => by
        rw [Nat.add_assoc]; exact hres.2.2.2.2.2.2.2.1 (s0 + i.val) (by have := i.isLt; omega)⟩,
    hres.2.2.2.2.2.2.2.2⟩

/-! ### Pass 3: Mark cycle vertex indices `cycIdx1B` and cycle arc flags `onCycArcB` -/

/-- Single cycle step indexing cycle vertices and marking cycle arcs. -/
def markCycleStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), cycStart), i) => do
    let v ← Memory.read (orbVertB + cycStart + i)
    Memory.write (cycIdx1B + v) (i + 1)
    let e ← Memory.read (orbArcB + cycStart + i)
    Memory.write (onCycArcB + e) 1
    pure (i + 1)

/-- Realization precondition for `markCycleStep`. -/
@[expose] def markCycleSafe (w : ℕ) (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), cycStart), i) := d
  let v := s.mem (orbVertB + cycStart + i)
  let e := s.mem (orbArcB + cycStart + i)
  Fits w (orbVertB + cycStart + i) ∧ Fits w (cycIdx1B + v) ∧ Fits w (orbArcB + cycStart + i) ∧
  Fits w (onCycArcB + e) ∧ Fits w (i + 1) ∧ Fits w 1 ∧
  orbArcB + cycStart + i ≠ cycIdx1B + v

theorem markCycleStep_realizes :
    Realizes .exact markCycleStep (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) markCycleSafe (fun _ _ => 0) := by
  unfold markCycleStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨ovB, oaB⟩, ⟨ciB, onB⟩⟩, cs⟩, i⟩
    dsimp only [markCycleSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3.of_le (by omega) | exact h5 | exact h6
    | (rw [Function.update_of_ne h7]; exact h4))

/-- Iterated Word-RAM pass recording cycle vertex indices and cycle arc flags. -/
@[expose] def markCycleProg : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, len) => iterate markCycleStep env len 0

theorem markCycleProg_realizes :
    Realizes .exact markCycleProg (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe markCycleStep markCycleSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold markCycleProg
  realize [markCycleStep_realizes]
  rcases d with ⟨env, len⟩
  refine iterationSafe_map (step := markCycleStep) (safe := markCycleSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem markCycle_spec (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w orbVertB orbArcB cycIdx1B onCycArcB cycStart : ℕ}
    (hcs : cycStart + γ.len ≤ M.n)
    (hdo : orbVertB + M.n ≤ orbArcB) (hda : orbArcB + M.n ≤ cycIdx1B)
    (hdc : cycIdx1B + M.n ≤ onCycArcB)
    (hfit : Fits w (onCycArcB + M.m + 1))
    {s : Memory.State} (hfr : onCycArcB + M.m ≤ s.frontier)
    (hov : ∀ i : Fin γ.len, s.mem (orbVertB + cycStart + i.val) = (γ.verts i).val)
    (hoa : ∀ i : Fin γ.len, s.mem (orbArcB + cycStart + i.val) = (γ.arcs i).val)
    (hci0 : ∀ v : Fin M.n, s.mem (cycIdx1B + v.val) = 0)
    (hon0 : ∀ e : Fin M.m, s.mem (onCycArcB + e.val) = 0) :
    let env := (((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), cycStart)
    let prog := markCycleProg (env, γ.len)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe markCycleStep markCycleSafe w env γ.len 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * γ.len ∧
    t.frontier = s.frontier ∧
    (∀ v : Fin M.n, t.mem (cycIdx1B + v.val) = cycIdx1 γ v) ∧
    (∀ e : Fin M.m, t.mem (onCycArcB + e.val) = if e ∈ γ.arcSet then 1 else 0) ∧
    (∀ a, a < cycIdx1B ∨ onCycArcB + M.m ≤ a → t.mem a = s.mem a) := by
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  let env := (((orbVertB, orbArcB), (cycIdx1B, onCycArcB)), cycStart)
  have hgo : ∀ (rem i : ℕ) (t : Memory.State),
      i + rem = γ.len → t.frontier = s.frontier →
      (∀ v : Fin M.n, t.mem (cycIdx1B + v.val) =
        if h : ∃ j : Fin γ.len, j.val < i ∧ γ.verts j = v then h.choose.val + 1 else 0) →
      (∀ e : Fin M.m, t.mem (onCycArcB + e.val) =
        if ∃ j : Fin γ.len, j.val < i ∧ γ.arcs j = e then 1 else 0) →
      (∀ a, a < cycIdx1B ∨ onCycArcB + M.m ≤ a → t.mem a = s.mem a) →
      let prog := iterate markCycleStep env rem i
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe markCycleStep markCycleSafe w env rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin M.n, tEnd.mem (cycIdx1B + v.val) = cycIdx1 γ v) ∧
      (∀ e : Fin M.m, tEnd.mem (onCycArcB + e.val) = if e ∈ γ.arcSet then 1 else 0) ∧
      (∀ a, a < cycIdx1B ∨ onCycArcB + M.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hsum hfr_t hci hon hout
      have hi : i = γ.len := by omega
      subst hi
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t], fun v => ?_, fun e => ?_,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
      · unfold iterate; rw [clientState_pure, hci v]
        by_cases hex : ∃ j : Fin γ.len, j.val < γ.len ∧ γ.verts j = v
        · rw [dite_eq_left hex]
          have hch := hex.choose_spec
          conv_rhs => rw [← hch.2]
          rw [cycIdx1_verts]
        · rw [dite_eq_right hex, cycIdx1_eq_zero_of_not_mem γ (fun j hj => hex ⟨j, j.isLt, hj⟩)]
      · unfold iterate; rw [clientState_pure, hon e]
        have hiff : (∃ j : Fin γ.len, j.val < γ.len ∧ γ.arcs j = e) ↔ e ∈ γ.arcSet := by
          rw [SimpleArcCycle.mem_arcSet_iff]
          exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, j.isLt, hj⟩⟩
        by_cases hm : e ∈ γ.arcSet
        · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]
        · rw [ite_eq_right (fun h => hm (hiff.mp h)), ite_eq_right hm]
    | succ rem ih =>
      intro i t hsum hfr_t hci hon hout
      have hi_lt : i < γ.len := by omega
      let iF : Fin γ.len := ⟨i, hi_lt⟩
      let vF := γ.verts iF
      let eF := γ.arcs iF
      have hv_mem : t.mem (orbVertB + cycStart + i) = vF.val :=
        (hout _ (Or.inl (by omega))).trans (hov iF)
      have he_mem : t.mem (orbArcB + cycStart + i) = eF.val :=
        (hout _ (Or.inl (by omega))).trans (hoa iF)
      have hne_ae : orbArcB + cycStart + i ≠ cycIdx1B + vF.val := by omega
      set m1 := Function.update t.mem (cycIdx1B + vF.val) (i + 1)
      set t1 : Memory.State := ⟨Function.update m1 (onCycArcB + eF.val) 1, t.frontier⟩
      have he_m1 : m1 (orbArcB + cycStart + i) = eF.val := by
        dsimp only [m1]; rw [Function.update_of_ne hne_ae, he_mem]
      have hres1 : (Memory.spec 0).clientResult t (markCycleStep (env, i)) = i + 1 := by
        unfold markCycleStep
        rw [clientResult_bind_read, hv_mem, clientResult_bind_write, clientResult_bind_read]
        change ((Memory.spec 0).clientResult ⟨m1, t.frontier⟩ (do
          Memory.write (onCycArcB + m1 (orbArcB + cycStart + i)) 1; pure (i + 1))) = i + 1
        rw [he_m1, clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (markCycleStep (env, i)) = t1 := by
        unfold markCycleStep
        rw [clientState_bind_read, hv_mem, clientState_bind_write, clientState_bind_read]
        change ((Memory.spec 0).clientState ⟨m1, t.frontier⟩ (do
          Memory.write (onCycArcB + m1 (orbArcB + cycStart + i)) 1; pure (i + 1))) = t1
        rw [he_m1, clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (markCycleStep (env, i))) := by
        unfold markCycleStep
        refine validHistory_read_bind (by omega) ?_
        rw [hv_mem]
        refine validHistory_write_bind (by have := vF.isLt; omega) (hfit.of_le (by omega)) ?_
        refine validHistory_read_bind (by dsimp only; omega) ?_
        change (Memory.spec w).ValidHistory ⟨m1, t.frontier⟩ ((Memory.spec w).clientHistory
          ⟨m1, t.frontier⟩ (do
            Memory.write (onCycArcB + m1 (orbArcB + cycStart + i)) 1; pure (i + 1)))
        rw [he_m1]
        exact validHistory_write_bind (by dsimp only; have := eF.isLt; omega) hf1
          (validHistory_pure _ _ _)
      have hmc1 : memoryCost (markCycleStep (env, i)) t ≤ 4 := by
        unfold markCycleStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      have hsafe1 : markCycleSafe w (env, i) t := by
        dsimp only [markCycleSafe, env]; rw [hv_mem, he_mem]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by have := eF.isLt; omega),
          hfit.of_le (by omega), hf1, hne_ae⟩
      have hci1 : ∀ v : Fin M.n, t1.mem (cycIdx1B + v.val) =
          if h : ∃ j : Fin γ.len, j.val < i + 1 ∧ γ.verts j = v then h.choose.val + 1 else 0 := by
        intro v; dsimp only [t1, m1]
        rw [Function.update_of_ne (by have := v.isLt; omega)]
        by_cases hv : v = vF
        · subst hv; rw [Function.update_self]
          have hex : ∃ j : Fin γ.len, j.val < i + 1 ∧ γ.verts j = vF :=
            ⟨iF, by dsimp only [iF]; omega, rfl⟩
          rw [dite_eq_left hex]
          have hch := γ.verts_inj hex.choose_spec.2
          rw [hch]
        · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))), hci v]
          by_cases hex : ∃ j : Fin γ.len, j.val < i ∧ γ.verts j = v
          · have hex' : ∃ j : Fin γ.len, j.val < i + 1 ∧ γ.verts j = v :=
              let ⟨j, hj, he⟩ := hex; ⟨j, by omega, he⟩
            rw [dite_eq_left hex, dite_eq_left hex']
            have := γ.verts_inj (hex.choose_spec.2.trans hex'.choose_spec.2.symm)
            rw [this]
          · have hex' : ¬∃ j : Fin γ.len, j.val < i + 1 ∧ γ.verts j = v := by
              rintro ⟨j, hj, he⟩
              by_cases hji : j = iF
              · subst hji; exact hv he.symm
              · exact hex ⟨j, by have := Fin.val_ne_of_ne hji; dsimp only [iF] at this; omega, he⟩
            rw [dite_eq_right hex, dite_eq_right hex']
      have hon1 : ∀ e : Fin M.m, t1.mem (onCycArcB + e.val) =
          if ∃ j : Fin γ.len, j.val < i + 1 ∧ γ.arcs j = e then 1 else 0 := by
        intro e; dsimp only [t1, m1]
        by_cases he : e = eF
        · subst he; rw [Function.update_self, ite_eq_left ⟨iF, by dsimp only [iF]; omega, rfl⟩]
        · rw [Function.update_of_ne (fun h => he (Fin.ext (by omega))),
            Function.update_of_ne (by have := vF.isLt; omega), hon e]
          have hiff : (∃ j : Fin γ.len, j.val < i ∧ γ.arcs j = e) ↔
              (∃ j : Fin γ.len, j.val < i + 1 ∧ γ.arcs j = e) := by
            constructor
            · rintro ⟨j, hj, hje⟩; exact ⟨j, by omega, hje⟩
            · rintro ⟨j, hj, hje⟩
              by_cases hji : j = iF
              · subst hji; exact absurd hje.symm he
              · exact ⟨j, by have := Fin.val_ne_of_ne hji; dsimp only [iF] at this; omega, hje⟩
          by_cases h : ∃ j : Fin γ.len, j.val < i ∧ γ.arcs j = e
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      have hout1 : ∀ a, a < cycIdx1B ∨ onCycArcB + M.m ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by have := eF.isLt; rcases ha with h | h <;> omega),
          Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega)]
        exact hout a ha
      have hih := ih (i + 1) t1 (by omega) hfr_t hci1 hon1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  exact hgo γ.len 0 s (Nat.zero_add _) rfl
    (fun v => by rw [dite_eq_right (by intro ⟨_, h, _⟩; omega)]; exact hci0 v)
    (fun e => by rw [ite_eq_right (by intro ⟨_, h, _⟩; omega)]; exact hon0 e)
    (fun _ _ => rfl)

/-! ### Pass 4: Emit `offPairs M γ` and accumulate exact in-degrees `inDegB` -/

/-- Single arc step emitting non-cycle arcs for the off-cycle graph `M_off`. -/
def emitOffPairsStep : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((pairB, onCycArcB), (offPairB, inDegB)), (e, offM)) => do
    let onC ← Memory.read (onCycArcB + e)
    if onC = 0 then
      let u ← Memory.read (pairB + e + e)
      let v ← Memory.read (pairB + e + e + 1)
      Memory.write (offPairB + offM + offM) u
      Memory.write (offPairB + offM + offM + 1) v
      let d ← Memory.read (inDegB + v)
      Memory.write (inDegB + v) (d + 1)
      pure (e + 1, offM + 1)
    else
      pure (e + 1, offM)

/-- Realization precondition for `emitOffPairsStep`. -/
@[expose] def emitOffPairsSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let (((pairB, onCycArcB), (offPairB, inDegB)), (e, offM)) := d
  let v := s.mem (pairB + e + e + 1)
  Fits w (onCycArcB + e) ∧ Fits w (e + 1) ∧
  Fits w (pairB + e + e + 1) ∧ Fits w (offPairB + offM + offM + 1) ∧
  Fits w (inDegB + v) ∧ Fits w (s.mem (inDegB + v) + 1) ∧ Fits w (offM + 1) ∧
  inDegB + v ≠ offPairB + offM + offM ∧ inDegB + v ≠ offPairB + offM + offM + 1

theorem emitOffPairsStep_realizes :
    Realizes .exact emitOffPairsStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitOffPairsSafe (fun _ _ => 0) := by
  unfold emitOffPairsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨pB, onB⟩, ⟨opB, idB⟩⟩, ⟨e, om⟩⟩
    dsimp only [emitOffPairsSafe] at h ⊢
    obtain ⟨hon, he1, hp, hop, hid, hd1, hom1, hne1, hne2⟩ := h
    first
    | exact hon | exact he1 | exact hp.of_le (by omega)
    | exact hop.of_le (by omega) | exact hid
    | (rw [Function.update_of_ne hne2, Function.update_of_ne hne1]; exact hd1))

/-- Iterated Word-RAM pass emitting all off-cycle arc pairs. -/
@[expose] def emitOffPairsProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (env, m) => iterate emitOffPairsStep env m (0, 0)

theorem emitOffPairsProg_realizes :
    Realizes .exact emitOffPairsProg (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitOffPairsStep emitOffPairsSafe w d.1 d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitOffPairsProg
  realize [emitOffPairsStep_realizes]
  rcases d with ⟨env, m⟩
  refine iterationSafe_map (step := emitOffPairsStep) (safe := emitOffPairsSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

/-- Exact multiplicity of incoming edges to `v` in `adjFromPairs n edges` equals the number of
pairs in `edges` with second coordinate `v`. -/
theorem sum_adjFromPairs_count_eq {n : ℕ} (edges : List (Fin n × Fin n)) (v : Fin n) :
    ((List.finRange n).map fun u => ((adjFromPairs n edges u).filter (· == v)).length).sum =
      (edges.filter (fun p => p.2 == v)).length := by
  induction edges with
  | nil =>
    simp [adjFromPairs_eq]
  | cons p es ih =>
    have hmap : ∀ u : Fin n, ((adjFromPairs n (p :: es) u).filter (· == v)).length =
        ((adjFromPairs n es u).filter (· == v)).length +
          if p.1 = u ∧ p.2 = v then 1 else 0 := by
      intro u
      simp only [adjFromPairs_eq, List.filter_cons]
      by_cases h1 : p.1 = u
      · simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.filter_cons]
        by_cases h2 : p.2 == v
        · have h2' : p.2 = v := by simpa using h2
          simp [h2']
        · have h2' : p.2 ≠ v := by simpa using h2
          simp [h2']
      · simp [h1]
    have hsum_add : ((List.finRange n).map fun u =>
          ((adjFromPairs n es u).filter (· == v)).length + if p.1 = u ∧ p.2 = v then 1 else 0).sum =
        ((List.finRange n).map fun u => ((adjFromPairs n es u).filter (· == v)).length).sum +
        ((List.finRange n).map fun u => if p.1 = u ∧ p.2 = v then 1 else 0).sum := by
      clear ih hmap
      induction (List.finRange n) with
      | nil => simp
      | cons a l ihl => simp [ihl]; omega
    have hind : ((List.finRange n).map fun u => if p.1 = u ∧ p.2 = v then 1 else 0).sum =
        if p.2 = v then 1 else 0 := by
      by_cases h2 : p.2 = v
      · subst h2
        have hmem : p.1 ∈ List.finRange n := List.mem_finRange p.1
        have hnd : (List.finRange n).Nodup := List.nodup_finRange n
        have hgo : ∀ l : List (Fin n), l.Nodup → p.1 ∈ l →
            (l.map fun u => if p.1 = u ∧ p.2 = p.2 then 1 else 0).sum = 1 := by
          intro l hnd' hmem'
          induction l with
          | nil => simp at hmem'
          | cons a l ihl =>
            rw [List.nodup_cons] at hnd'
            simp only [List.map_cons, List.sum_cons, and_true]
            by_cases ha : p.1 = a
            · subst ha
              have hzero : ∀ b ∈ l, (if p.1 = b then 1 else 0) = 0 := fun b hb =>
                ite_eq_right (fun (heq : p.1 = b) => hnd'.1 (heq.symm ▸ hb))
              have hsz : (l.map fun u => if p.1 = u then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]; intro x hx
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx; exact hzero b hb
              rw [ite_eq_left rfl, hsz]
            · rw [ite_eq_right ha, Nat.zero_add]
              simpa only [and_true] using ihl hnd'.2 ((List.mem_cons.mp hmem').resolve_left ha)
        rw [ite_eq_left rfl]; exact hgo _ hnd hmem
      · rw [ite_eq_right h2, List.sum_eq_zero_iff]
        intro x hx; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; simp [h2]
    have hlhs : ((List.finRange n).map fun u =>
          ((adjFromPairs n (p :: es) u).filter (· == v)).length).sum =
        ((List.finRange n).map fun u =>
          ((adjFromPairs n es u).filter (· == v)).length +
            if p.1 = u ∧ p.2 = v then 1 else 0).sum := by
      congr 1; exact List.map_congr_left fun u _ => hmap u
    rw [hlhs, hsum_add, ih, hind, List.filter_cons]
    by_cases h2 : p.2 == v
    · have h2' : p.2 = v := by simpa using h2
      simp [h2']
    · have h2' : p.2 ≠ v := by simpa using h2
      simp [h2, h2']

theorem emitOffPairs_spec (M : MultiDigraph) (γ : SimpleArcCycle M)
    {w pairB onCycArcB offPairB inDegB : ℕ}
    (hdp : pairB + 2 * M.m ≤ onCycArcB) (hdo : onCycArcB + M.m ≤ offPairB)
    (hdf : offPairB + 2 * M.m ≤ inDegB)
    (hfit : Fits w (inDegB + M.n + M.m + 1))
    {s : Memory.State} (hfr : inDegB + M.n ≤ s.frontier)
    (hpairs : MultiPairsAt M pairB s.mem)
    (hon : ∀ e : Fin M.m, s.mem (onCycArcB + e.val) = if e ∈ γ.arcSet then 1 else 0)
    (hid0 : ∀ v : Fin M.n, s.mem (inDegB + v.val) = 0) :
    let env := ((pairB, onCycArcB), (offPairB, inDegB))
    let prog := emitOffPairsProg (env, M.m)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitOffPairsStep emitOffPairsSafe w env M.m (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 7 * M.m ∧
    (Memory.spec 0).clientResult s prog = (M.m, (offPairs M γ).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (offPairs M γ) offPairB t.mem ∧
    (∀ v : Fin M.n, t.mem (inDegB + v.val) =
      ((List.finRange M.n).map fun u =>
        (((offGraph M γ).adj u).filter (· == v)).length).sum) ∧
    (∀ a, a < offPairB ∨ inDegB + M.n ≤ a → t.mem a = s.mem a) := by
  classical
  let fOff : Fin M.m → Option (Fin M.n × Fin M.n) := fun e =>
    if e ∈ γ.arcSet then none else some (M.src e, M.dst e)
  let env := ((pairB, onCycArcB), (offPairB, inDegB))
  have hgo : ∀ (rem e : ℕ) (t : Memory.State),
      e + rem = M.m → t.frontier = s.frontier →
      let pref := ((List.finRange M.m).take e).filterMap fOff
      PairsAt pref offPairB t.mem →
      (∀ v : Fin M.n, t.mem (inDegB + v.val) = (pref.filter (fun p => p.2 == v)).length) →
      (∀ a, a < offPairB ∨ inDegB + M.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate emitOffPairsStep env rem (e, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitOffPairsStep emitOffPairsSafe w env rem (e, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 7 * rem ∧
      (Memory.spec 0).clientResult t prog = (M.m, (offPairs M γ).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (offPairs M γ) offPairB tEnd.mem ∧
      (∀ v : Fin M.n, tEnd.mem (inDegB + v.val) =
        ((offPairs M γ).filter (fun p => p.2 == v)).length) ∧
      (∀ a, a < offPairB ∨ inDegB + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro e t hsum hfr_t pref hpairs_t hid_t hout
      have he : e = M.m := by omega
      subst he
      have hpeq : pref = offPairs M γ := by
        simp only [pref, offPairs_eq, fOff]; rw [List.take_of_length_le (by simp)]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientResult_pure, hpeq],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure, ← hpeq]; exact hpairs_t,
        fun v => by unfold iterate; rw [clientState_pure, ← hpeq]; exact hid_t v,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro e t hsum hfr_t pref hpairs_t hid_t hout
      have he_lt : e < M.m := by omega
      let eF : Fin M.m := ⟨e, he_lt⟩
      have hlen_le : pref.length ≤ e := by
        dsimp only [pref]
        exact le_trans (List.length_filterMap_le _ _) (by simp)
      have hon_e : t.mem (onCycArcB + e) = if eF ∈ γ.arcSet then 1 else 0 :=
        (hout _ (Or.inl (by omega))).trans (hon eF)
      have hlt_fr : e < (List.finRange M.m).length := by simp [he_lt]
      set pref' := ((List.finRange M.m).take (e + 1)).filterMap fOff
      by_cases hmem : eF ∈ γ.arcSet
      · have hon_1 : t.mem (onCycArcB + e) = 1 := by rw [hon_e, ite_eq_left hmem]
        have h1ne0 : (1 : ℕ) ≠ 0 := by decide
        have hpref' : pref' = pref := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filterMap_append, List.getElem_finRange]
          simp [fOff, hmem, eF]
        let vF := M.dst eF
        have hv_mem : t.mem (pairB + e + e + 1) = vF.val :=
          (hout _ (Or.inl (by omega))).trans (hpairs eF).2
        have hd_le : t.mem (inDegB + vF.val) ≤ pref.length := by
          rw [hid_t vF]; exact List.length_filter_le _ _
        have hres1 : (Memory.spec 0).clientResult t
            (emitOffPairsStep (env, (e, pref.length))) = (e + 1, pref'.length) := by
          unfold emitOffPairsStep
          rw [clientResult_bind_read, hon_1, ite_eq_right h1ne0, clientResult_pure, hpref']
        have hst1 : (Memory.spec 0).clientState t
            (emitOffPairsStep (env, (e, pref.length))) = t := by
          unfold emitOffPairsStep
          rw [clientState_bind_read, hon_1, ite_eq_right h1ne0, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitOffPairsStep (env, (e, pref.length)))) := by
          unfold emitOffPairsStep
          refine validHistory_read_bind (by omega) ?_
          rw [hon_1, ite_eq_right h1ne0]; exact validHistory_pure _ _ _
        have hmc1 : memoryCost (emitOffPairsStep (env, (e, pref.length))) t ≤ 7 := by
          unfold emitOffPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hon_1, ite_eq_right h1ne0, memoryCost_pure]; omega
        have hsafe1 : emitOffPairsSafe w (env, (e, pref.length)) t := by
          dsimp only [emitOffPairsSafe, env]; rw [hv_mem]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by have := vF.isLt; omega), hfit.of_le (by omega),
            hfit.of_le (by omega), by omega, by omega⟩
        have hp1' : PairsAt (((List.finRange M.m).take (e + 1)).filterMap fOff)
            offPairB t.mem := by
          change PairsAt pref' offPairB t.mem; rw [hpref']; exact hpairs_t
        have hid1' : ∀ v : Fin M.n, t.mem (inDegB + v.val) =
            ((((List.finRange M.m).take (e + 1)).filterMap fOff).filter
              (fun p => p.2 == v)).length := fun v => by
          change t.mem (inDegB + v.val) = (pref'.filter (fun p => p.2 == v)).length
          rw [hpref']; exact hid_t v
        have hih := ih (e + 1) t (by omega) hfr_t hp1' hid1' hout
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2⟩
      · have hon_0 : t.mem (onCycArcB + e) = 0 := by rw [hon_e, ite_eq_right hmem]
        let uF := M.src eF; let vF := M.dst eF
        have hu_mem : t.mem (pairB + e + e) = uF.val :=
          (hout _ (Or.inl (by omega))).trans (hpairs eF).1
        have hv_mem : t.mem (pairB + e + e + 1) = vF.val :=
          (hout _ (Or.inl (by omega))).trans (hpairs eF).2
        have hpref' : pref' = pref ++ [(uF, vF)] := by
          dsimp only [pref', pref]
          rw [List.take_succ_eq_append_getElem hlt_fr, List.filterMap_append,
            List.getElem_finRange]
          simp [fOff, hmem, eF, uF, vF]
        have hd_le : t.mem (inDegB + vF.val) ≤ pref.length := by
          rw [hid_t vF]; exact List.length_filter_le _ _
        set om := pref.length
        set m1 := Function.update t.mem (offPairB + om + om) uF.val
        set m2 := Function.update m1 (offPairB + om + om + 1) vF.val
        set t1 : Memory.State :=
          ⟨Function.update m2 (inDegB + vF.val) (t.mem (inDegB + vF.val) + 1), t.frontier⟩
        have hne1 : inDegB + vF.val ≠ offPairB + om + om := by omega
        have hne2 : inDegB + vF.val ≠ offPairB + om + om + 1 := by omega
        have hd_m2 : m2 (inDegB + vF.val) = t.mem (inDegB + vF.val) := by
          dsimp only [m2, m1]; rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        have hres1 : (Memory.spec 0).clientResult t (emitOffPairsStep (env, (e, om))) =
            (e + 1, pref'.length) := by
          unfold emitOffPairsStep
          rw [clientResult_bind_read, hon_0, ite_eq_left rfl,
            clientResult_bind_read, hu_mem, clientResult_bind_read, hv_mem,
            clientResult_bind_write, clientResult_bind_write, clientResult_bind_read]
          change ((Memory.spec 0).clientResult ⟨m2, t.frontier⟩ (do
            Memory.write (inDegB + vF.val) (m2 (inDegB + vF.val) + 1)
            pure (e + 1, om + 1))) = _
          rw [clientResult_bind_write, clientResult_pure, hpref', List.length_append,
            List.length_singleton]
        have hst1 : (Memory.spec 0).clientState t (emitOffPairsStep (env, (e, om))) = t1 := by
          unfold emitOffPairsStep
          rw [clientState_bind_read, hon_0, ite_eq_left rfl,
            clientState_bind_read, hu_mem, clientState_bind_read, hv_mem,
            clientState_bind_write, clientState_bind_write, clientState_bind_read]
          change ((Memory.spec 0).clientState ⟨m2, t.frontier⟩ (do
            Memory.write (inDegB + vF.val) (m2 (inDegB + vF.val) + 1)
            pure (e + 1, om + 1))) = t1
          rw [hd_m2, clientState_bind_write, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (emitOffPairsStep (env, (e, om)))) := by
          unfold emitOffPairsStep
          refine validHistory_read_bind (by omega) ?_
          rw [hon_0, ite_eq_left rfl]
          refine validHistory_read_bind (by omega) ?_
          rw [hu_mem]
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          refine validHistory_write_bind (by omega) (hfit.of_le (by have := uF.isLt; omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega)
            (hfit.of_le (by have := vF.isLt; omega)) ?_
          refine validHistory_read_bind (by dsimp only; have := vF.isLt; omega) ?_
          change (Memory.spec w).ValidHistory ⟨m2, t.frontier⟩ ((Memory.spec w).clientHistory
            ⟨m2, t.frontier⟩ (do
              Memory.write (inDegB + vF.val) (m2 (inDegB + vF.val) + 1)
              pure (e + 1, om + 1)))
          rw [hd_m2]
          exact validHistory_write_bind (by dsimp only; have := vF.isLt; omega)
            (hfit.of_le (by omega)) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (emitOffPairsStep (env, (e, om))) t ≤ 7 := by
          unfold emitOffPairsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hon_0, ite_eq_left rfl,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hsafe1 : emitOffPairsSafe w (env, (e, om)) t := by
          dsimp only [emitOffPairsSafe, env]; rw [hv_mem]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hfit.of_le (by omega),
            hfit.of_le (by have := vF.isLt; omega), hfit.of_le (by omega),
            hfit.of_le (by omega), hne1, hne2⟩
        have hpairs1 : PairsAt pref' offPairB t1.mem := by
          intro q hq
          have hq' : q < (pref ++ [(uF, vF)]).length := by rwa [← hpref']
          have hget : pref'[q]'hq = (pref ++ [(uF, vF)])[q]'hq' := by simp [hpref']
          rw [hget]
          by_cases hql : q < pref.length
          · rw [List.getElem_append_left hql]; dsimp only [t1, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hpairs_t q hql
          · have hqe : q = pref.length := by
              rw [List.length_append, List.length_singleton] at hq'; omega
            have hget' : (pref ++ [(uF, vF)])[q]'hq' = (uF, vF) := by subst hqe; simp
            rw [hget']; subst hqe
            dsimp only [t1, m2, m1, om]
            exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_self],
              by rw [Function.update_of_ne (by omega), Function.update_self]⟩
        have hid1 : ∀ v : Fin M.n, t1.mem (inDegB + v.val) =
            (pref'.filter (fun p => p.2 == v)).length := by
          intro v; rw [hpref', List.filter_append, List.length_append, List.filter_cons,
            List.filter_nil]
          dsimp only [t1, m2, m1]
          by_cases hv : v = vF
          · subst hv; rw [Function.update_self, hid_t vF]; simp
          · rw [Function.update_of_ne (fun h => hv (Fin.ext (by omega))),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), hid_t v]
            have hne' : (vF == v) = false := beq_false_of_ne (Ne.symm hv)
            simp [hne']
        have hout1 : ∀ a, a < offPairB ∨ inDegB + M.n ≤ a → t1.mem a = s.mem a := fun a ha => by
          dsimp only [t1, m2, m1]
          rw [Function.update_of_ne (by have := vF.isLt; rcases ha with h | h <;> omega),
            Function.update_of_ne (by rcases ha with h | h <;> omega),
            Function.update_of_ne (by rcases ha with h | h <;> omega)]
          exact hout a ha
        have hih := ih (e + 1) t1 (by omega) hfr_t hpairs1 hid1 hout1
        refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
          validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
          by unfold iterate; rw [clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2⟩
  have hres := hgo M.m 0 s (Nat.zero_add _) rfl (fun _ h => by simp at h)
    (fun v => by simpa using hid0 v) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
    fun v => (hres.2.2.2.2.2.2.1 v).trans (sum_adjFromPairs_count_eq (offPairs M γ) v).symm,
    hres.2.2.2.2.2.2.2⟩


end Papers.arxiv_2605_13074
