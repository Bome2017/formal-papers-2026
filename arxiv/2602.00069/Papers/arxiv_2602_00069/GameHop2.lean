module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00069.RelayProtocol
public import Papers.arxiv_2602_00069.SecretSharing
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Abel

/-!
# Game Hop 2 Black-Box Reductions (`alg:ind-reduction`, `alg:integrity-reduction`)

Formalization of the lazy key-sampling oracle simulator and Game Hop 2 black-box reductions
reducing `Ind-Relay` with uniform keys (`G₁`) to `Ind-SSS` (`alg:ind-reduction`,
`main.tex:1460-1509`) and `Forge-Relay` with uniform keys (`G₂`) to `Shift-Robust-SSS`
(`alg:integrity-reduction`, `main.tex:1669-1711`) from Robertson, Schaffner, and Verschoor,
*Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks*
(`arXiv:2602.00069`).

## Main definitions

* `Papers.arxiv_2602_00069.SimState`, `Papers.arxiv_2602_00069.simRelayHandler`:
  lazy key-sampling simulator implementing the `Relay` and `R.Corrupt` oracle simulation of
  `alg:ind-reduction` (`main.tex:1472-1507`, using the intended `i ∉ T` branch) and
  `alg:integrity-reduction`.
* `Papers.arxiv_2602_00069.indReduction`: confidentiality reduction `B` turning any classical
  `Ind-Relay` adversary into an `Ind-SSS` adversary (`alg:ind-reduction`, `main.tex:1460-1509`).
* `Papers.arxiv_2602_00069.integrityReduction`: integrity reduction `B` turning any classical
  `Forge-Relay` adversary into a `Shift-Robust-SSS` adversary (`alg:integrity-reduction`,
  `main.tex:1669-1711`).

## Main results

* `Papers.arxiv_2602_00069.indRelayGameUniform_eq_indSSS`: exact Game Hop 2 equality
  `G₁ = Ind-SSS(Π_s, indReduction adv)` (`eq:ind-sss-g2`, `main.tex:1456`).
* `Papers.arxiv_2602_00069.indReduction_isUnqualified`: `indReduction` preserves the
  unqualified-adversary property.
* `Papers.arxiv_2602_00069.forgeRelayGameUniform_eq_shiftRobustSSS`: exact Game Hop 2 equality
  `G₂ = Shift-Robust-SSS(Π_s, integrityReduction adv)` (`eq:int-hop2`, `main.tex:1735`).
-/

public section

namespace Papers.arxiv_2602_00069

open Matrix Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal Kronecker

/-! ### Uniform Sampling Helper inside `ClassicalOracleAdv` -/

section UniformSample

/-- Sample a uniformly random element of any nonempty finite type `β` using `pmfSpec`. -/
private noncomputable def sampleUniform (β : Type) [Fintype β] [Nonempty β]
    {Q : Type} {spec : OracleSpec.{0, 0} Q} : ClassicalOracleAdv spec β :=
  (OracleComp.query (Sum.inl ⟨Fintype.card β,
      Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card β))⟩)) >>=
    fun idx ↦ Pure.pure ((Fintype.equivFin β).symm idx)

private theorem run_interpret_sampleUniform {β Q State : Type} [Fintype β] [Nonempty β]
    {spec : OracleSpec.{0, 0} Q}
    (h : (q : Q) → StateT State PMF (spec q)) (st : State) :
    (OracleComp.interpret (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) h)
        (sampleUniform β (spec := spec))).run st =
      (Cslib.Probability.PMF.uniformOfFintype β).map (·, st) := by
  unfold sampleUniform
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  simp only [StateT.lift, pmfHandler_apply, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    OracleComp.run_interpret_pure]
  have hmap : (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card β))).map
      (fun idx ↦ ((Fintype.equivFin β).symm idx, st)) =
      (Cslib.Probability.PMF.uniformOfFintype β).map (·, st) := by
    calc
      (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card β))).map
          (fun idx ↦ ((Fintype.equivFin β).symm idx, st))
          = ((Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card β))).map
              (Fintype.equivFin β).symm).map (·, st) := by
        rw [PMF.map_comp]; rfl
      _ = (Cslib.Probability.PMF.uniformOfFintype β).map (·, st) := by
        rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  simpa [PMF.map, Function.comp_def] using hmap

end UniformSample

/-! ### Lazy Key-Sampling Simulator (`alg:ind-reduction`, `alg:integrity-reduction`) -/

section Simulator

variable {n : ℕ} {relays : Fin n → ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- Internal simulator state shared by `alg:ind-reduction` (`main.tex:1460-1509`) and
`alg:integrity-reduction` (`main.tex:1669-1711`). -/
@[ext]
structure SimState {n : ℕ} (relays : Fin n → ℕ) (G : Type) : Type where
  /-- Randomly sampled initial ciphertexts `c_{i, 1}` given to `A₁`. -/
  cInit : Fin n → G
  /-- Set `R` of relay nodes that have already relayed. -/
  relayed : Finset (NodeIdx relays)
  /-- Set `T` of corrupted paths. -/
  corrupted : Finset (Fin n)
  /-- Recorded incoming ciphertexts `c'_{i, m}` on relayed nodes. -/
  cIn : NodeIdx relays → G
  /-- Recorded outgoing ciphertexts `c_{i, m+1}` on relayed nodes. -/
  cOut : NodeIdx relays → G
  /-- Materialized key differences `d_{i, k}` on corrupted paths. -/
  diff : EdgeIdx relays → G

/-- Initial simulator state after sampling initial ciphertexts `cInit`. -/
@[expose] def SimState.init (cInit : Fin n → G) : SimState relays G :=
  ⟨cInit, ∅, ∅, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Updated edge-difference table when path `i` is corrupted for the first time with share `s_i`
and freshly sampled uniform differences `u` on un-relayed nodes (`alg:ind-reduction:1492-1504`). -/
private def corruptPathDiff (st : SimState relays G) (i : Fin n) (s_i : G)
    (u : Fin (relays i) → G) : EdgeIdx relays → G :=
  fun e ↦
    if h : e.1 = i then
      match e.2 with
      | ⟨0, _⟩ => st.cInit i - s_i
      | ⟨m + 1, hm⟩ =>
        let node : NodeIdx relays := ⟨i, ⟨m, Nat.lt_of_succ_lt_succ (h ▸ hm)⟩⟩
        if node ∈ st.relayed then st.cOut node - st.cIn node
        else u ⟨m, Nat.lt_of_succ_lt_succ (h ▸ hm)⟩
    else st.diff e

/-- Stateful oracle handler simulating `Relay` and `R.Corrupt` using `SSS.Corrupt` and fresh
uniform sampling (`alg:ind-reduction:1472-1507`, with the corrected `i ∉ T` branch). -/
noncomputable def simRelayHandler :
    (q : (m : ℕ) × PMF (Fin m) ⊕ RelayQuery relays G) →
      StateT (SimState relays G) (ClassicalOracleAdv (corruptSSSpec n G))
        ((pmfSpec ⊕ₒ relayResp relays G) q)
  | .inl p => StateT.lift (OracleComp.query (Sum.inl p))
  | .inr (.relay i m cInVal) => fun st ↦
    if ⟨i, m⟩ ∈ st.relayed then
      Pure.pure (none, st)
    else if i ∉ st.corrupted then
      (sampleUniform G (spec := corruptSSSpec n G)) >>= fun cOutVal ↦
        Pure.pure (some cOutVal,
          { st with
            relayed := insert ⟨i, m⟩ st.relayed
            cIn := Function.update st.cIn ⟨i, m⟩ cInVal
            cOut := Function.update st.cOut ⟨i, m⟩ cOutVal })
    else
      let cOutVal := cInVal + st.diff ⟨i, m.succ⟩
      Pure.pure (some cOutVal,
        { st with
          relayed := insert ⟨i, m⟩ st.relayed
          cIn := Function.update st.cIn ⟨i, m⟩ cInVal
          cOut := Function.update st.cOut ⟨i, m⟩ cOutVal })
  | .inr (.corrupt i m) => fun st ↦
    if ⟨i, m⟩ ∈ st.relayed then
      Pure.pure (none, st)
    else if i ∉ st.corrupted then
      OracleComp.query (Sum.inr i) >>= fun s_i ↦
        (sampleUniform (Fin (relays i) → G) (spec := corruptSSSpec n G)) >>= fun u ↦
          let diff' := corruptPathDiff st i s_i u
          let q := keyFromDiff diff'
          let st' : SimState relays G :=
            { st with corrupted := insert i st.corrupted, diff := diff' }
          Pure.pure (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), st')
    else
      let q := keyFromDiff st.diff
      Pure.pure (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), st)

/-- Composed PMF oracle arising from interpreting `simRelayHandler` under `corruptSSSOracle vec`. -/
private noncomputable def composedSimOracle (vec : Fin n → G)
    (q : (m : ℕ) × PMF (Fin m) ⊕ RelayQuery relays G) :
    StateT (SimState relays G × CorruptState n G) PMF ((pmfSpec ⊕ₒ relayResp relays G) q) :=
  fun state ↦
    (fun ⟨⟨a, b⟩, c⟩ ↦ (a, b, c)) <$>
      (OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (corruptSSSOracle vec))
          ((simRelayHandler q).run state.1)).run state.2

/-- Real uniform-key oracle carrying the fixed key vector `q` in its state so it shares the same
`OracleComp` simulation shape as `composedSimOracle`. -/
private noncomputable def realKeyOracle :
    (qry : (m : ℕ) × PMF (Fin m) ⊕ RelayQuery relays G) →
      StateT (RelayState relays × (EdgeIdx relays → G)) PMF
        ((pmfSpec ⊕ₒ relayResp relays G) qry)
  | .inl p => StateT.lift (pmfHandler p)
  | .inr rq => fun ⟨rst, q⟩ ↦
    let r := relayStepFn q rq rst
    PMF.pure (r.1, (r.2, q))

/-- Invariant maintained by `composedSimOracle vec` on `(sim, cst)`: the corrupted path sets match
and every corrupted path's initial difference `diff ⟨i, 0⟩` matches `cInit i - vec i`. -/
private def SimInvariant (vec : Fin n → G) (state : SimState relays G × CorruptState n G) : Prop :=
  state.2.corrupted = state.1.corrupted ∧
    ∀ i ∈ state.1.corrupted, state.1.diff ⟨i, 0⟩ = state.1.cInit i - vec i

omit [Fintype G] in
private theorem simInvariant_init (relays : Fin n → ℕ) (vec : Fin n → G) (cInit : Fin n → G) :
    SimInvariant (relays := relays) vec (SimState.init cInit, CorruptState.empty n G) :=
  ⟨rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- Per-edge key-difference distribution conditional on simulator state `sim`:
fixed on edge `0` (`cInit i - vec i`), fixed on corrupted paths (`sim.diff e`), fixed on relayed
nodes (`cOut - cIn`), and uniform on `G` everywhere else. -/
private noncomputable def edgeDiffPMF (vec : Fin n → G) (sim : SimState relays G) :
    EdgeIdx relays → PMF G
  | ⟨i, ⟨0, _⟩⟩ => PMF.pure (sim.cInit i - vec i)
  | ⟨i, ⟨m + 1, hm⟩⟩ =>
    if i ∈ sim.corrupted then
      PMF.pure (sim.diff ⟨i, ⟨m + 1, hm⟩⟩)
    else if ⟨i, ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩ ∈ sim.relayed then
      PMF.pure (sim.cOut ⟨i, ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩ -
        sim.cIn ⟨i, ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩)
    else
      Cslib.Probability.PMF.uniformOfFintype G

/-- Probabilistic simulation relation mapping a simulator state `(sim, cst)` to the joint
distribution of `(RelayState, keyVector)` consistent with the adversary's view so far. -/
private noncomputable def simRelate (vec : Fin n → G)
    (state : SimState relays G × CorruptState n G) :
    PMF (RelayState relays × (EdgeIdx relays → G)) :=
  (Cslib.Probability.PMF.pi (edgeDiffPMF vec state.1)).map fun d ↦
    (⟨state.1.relayed, state.1.corrupted⟩, keyFromDiff d)

private theorem composedSimOracle_inl (vec : Fin n → G) (p : (m : ℕ) × PMF (Fin m))
    (state : SimState relays G × CorruptState n G) :
    composedSimOracle vec (Sum.inl p) state =
      (p.2).map fun y ↦ (y, state) := by
  unfold composedSimOracle simRelayHandler
  rw [StateT.run_lift]
  change (fun ⟨⟨a, b⟩, c⟩ ↦ (a, b, c)) <$>
      (OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (corruptSSSOracle vec))
          (OracleComp.query (Sum.inl p) >>= fun a ↦ Pure.pure (a, state.1))).run state.2 = _
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  simp only [StateT.lift, pmfHandler_apply, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure, OracleComp.run_interpret_pure, PMF.bind_bind,
    PMF.pure_bind, Functor.map]
  rfl

private theorem composedSimOracle_relay_mem (vec : Fin n → G) (i : Fin n) (m : Fin (relays i))
    (cInVal : G) (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed) :
    composedSimOracle vec (Sum.inr (.relay i m cInVal)) (sim, cst) =
      PMF.pure (none, (sim, cst)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.relay i m cInVal))).run sim = Pure.pure (none, sim) from by
    simp only [simRelayHandler, StateT.run, hr, ↓reduceIte], OracleComp.run_interpret_pure]
  simp [Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map]

private theorem composedSimOracle_relay_uncorrupted (vec : Fin n → G) (i : Fin n)
    (m : Fin (relays i)) (cInVal : G) (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∉ sim.relayed) (hc : i ∉ sim.corrupted) :
    composedSimOracle vec (Sum.inr (.relay i m cInVal)) (sim, cst) =
      (Cslib.Probability.PMF.uniformOfFintype G).map fun cOutVal ↦
        (some cOutVal,
          ({ sim with
             relayed := insert ⟨i, m⟩ sim.relayed
             cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
             cOut := Function.update sim.cOut ⟨i, m⟩ cOutVal }, cst)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.relay i m cInVal))).run sim =
      (sampleUniform G (spec := corruptSSSpec n G)) >>= fun cOutVal ↦
        Pure.pure (some cOutVal,
          { sim with
            relayed := insert ⟨i, m⟩ sim.relayed
            cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
            cOut := Function.update sim.cOut ⟨i, m⟩ cOutVal }) from by
    simp only [simRelayHandler, StateT.run, hr, hc, ↓reduceIte]; rfl,
    OracleComp.run_interpret_bind, run_interpret_sampleUniform]
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind, OracleComp.run_interpret_pure,
    Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map, PMF.map, Function.comp_def,
    PMF.bind_bind, PMF.pure_bind]

private theorem composedSimOracle_relay_corrupted (vec : Fin n → G) (i : Fin n)
    (m : Fin (relays i)) (cInVal : G) (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∉ sim.relayed) (hc : i ∈ sim.corrupted) :
    composedSimOracle vec (Sum.inr (.relay i m cInVal)) (sim, cst) =
      let cOutVal := cInVal + sim.diff ⟨i, m.succ⟩
      PMF.pure (some cOutVal,
        ({ sim with
           relayed := insert ⟨i, m⟩ sim.relayed
           cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
           cOut := Function.update sim.cOut ⟨i, m⟩ cOutVal }, cst)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.relay i m cInVal))).run sim =
      let cOutVal := cInVal + sim.diff ⟨i, m.succ⟩
      Pure.pure (some cOutVal,
        { sim with
          relayed := insert ⟨i, m⟩ sim.relayed
          cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
          cOut := Function.update sim.cOut ⟨i, m⟩ cOutVal }) from by
    simp only [simRelayHandler, StateT.run, hr, hc, not_true_eq_false, ↓reduceIte],
    OracleComp.run_interpret_pure]
  simp [Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map]

private theorem composedSimOracle_corrupt_mem (vec : Fin n → G) (i : Fin n) (m : Fin (relays i))
    (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed) :
    composedSimOracle vec (Sum.inr (.corrupt i m)) (sim, cst) =
      PMF.pure (none, (sim, cst)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.corrupt i m))).run sim = Pure.pure (none, sim) from by
    simp only [simRelayHandler, StateT.run, hr, ↓reduceIte], OracleComp.run_interpret_pure]
  simp [Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map]

private theorem composedSimOracle_corrupt_first (vec : Fin n → G) (i : Fin n) (m : Fin (relays i))
    (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∉ sim.relayed) (hc : i ∉ sim.corrupted) :
    composedSimOracle vec (Sum.inr (.corrupt i m)) (sim, cst) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G)).map fun u ↦
        let diff' := corruptPathDiff sim i (vec i) u
        let q := keyFromDiff diff'
        (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩),
          ({ sim with corrupted := insert i sim.corrupted, diff := diff' },
           ⟨insert i cst.corrupted, Function.update cst.observed i (some (vec i))⟩)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.corrupt i m))).run sim =
      OracleComp.query (Sum.inr i) >>= fun s_i ↦
        (sampleUniform (Fin (relays i) → G) (spec := corruptSSSpec n G)) >>= fun u ↦
          let diff' := corruptPathDiff sim i s_i u
          let q := keyFromDiff diff'
          let st' : SimState relays G :=
            { sim with corrupted := insert i sim.corrupted, diff := diff' }
          Pure.pure (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), st') from by
    simp only [simRelayHandler, StateT.run, hr, hc, ↓reduceIte]; rfl,
    OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
  simp only [OracleComp.sumHandler, corruptSSSOracle_apply,
    Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, OracleComp.run_interpret_bind,
    run_interpret_sampleUniform, OracleComp.run_interpret_pure,
    Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map, PMF.map, Function.comp_def,
    PMF.bind_bind]

private theorem composedSimOracle_corrupt_again (vec : Fin n → G) (i : Fin n) (m : Fin (relays i))
    (sim : SimState relays G) (cst : CorruptState n G)
    (hr : (⟨i, m⟩ : NodeIdx relays) ∉ sim.relayed) (hc : i ∈ sim.corrupted) :
    composedSimOracle vec (Sum.inr (.corrupt i m)) (sim, cst) =
      let q := keyFromDiff sim.diff
      PMF.pure (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), (sim, cst)) := by
  unfold composedSimOracle
  rw [show (simRelayHandler (Sum.inr (.corrupt i m))).run sim =
      let q := keyFromDiff sim.diff
      Pure.pure (some (q ⟨i, m.castSucc⟩, q ⟨i, m.succ⟩), sim) from by
    simp only [simRelayHandler, StateT.run, hr, hc, not_true_eq_false, ↓reduceIte],
    OracleComp.run_interpret_pure]
  simp [Cslib.Probability.PMF.monad_pure_eq_pure, Functor.map]

private theorem composedSimOracle_preserve (vec : Fin n → G)
    (q : (m : ℕ) × PMF (Fin m) ⊕ RelayQuery relays G)
    (state : SimState relays G × CorruptState n G) (hinv : SimInvariant vec state)
    (a : (pmfSpec ⊕ₒ relayResp relays G) q) (state' : SimState relays G × CorruptState n G)
    (hmem : (a, state') ∈ (composedSimOracle vec q state).support) :
    SimInvariant vec state' := by
  classical
  rcases state with ⟨sim, cst⟩
  cases q with
  | inl p =>
    rw [composedSimOracle_inl, PMF.mem_support_map_iff] at hmem
    obtain ⟨_, _, heq⟩ := hmem
    exact (Prod.mk.inj heq).2 ▸ hinv
  | inr rq =>
    cases rq with
    | relay i m cInVal =>
      by_cases hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed
      · rw [composedSimOracle_relay_mem vec i m cInVal sim cst hr, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv
      · by_cases hc : i ∉ sim.corrupted
        · rw [composedSimOracle_relay_uncorrupted vec i m cInVal sim cst hr hc,
            PMF.mem_support_map_iff] at hmem
          obtain ⟨_, _, heq⟩ := hmem
          rw [← (Prod.mk.inj heq).2]
          exact hinv
        · rw [composedSimOracle_relay_corrupted vec i m cInVal sim cst hr (not_not.mp hc),
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rw [hmem.2]
          exact hinv
    | corrupt i m =>
      by_cases hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed
      · rw [composedSimOracle_corrupt_mem vec i m sim cst hr, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv
      · by_cases hc : i ∉ sim.corrupted
        · rw [composedSimOracle_corrupt_first vec i m sim cst hr hc,
            PMF.mem_support_map_iff] at hmem
          obtain ⟨u, _, heq⟩ := hmem
          rw [← (Prod.mk.inj heq).2]
          refine ⟨by dsimp only; rw [hinv.1], fun j hj ↦ ?_⟩
          simp only [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · simp only [corruptPathDiff, ↓reduceDIte]; rfl
          · have hne : j ≠ i := fun h ↦ hc (h ▸ hj)
            simpa only [corruptPathDiff, hne, ↓reduceDIte] using hinv.2 j hj
        · rw [composedSimOracle_corrupt_again vec i m sim cst hr (not_not.mp hc),
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv

/-- Key single-step PMF identity for first-time corruption of path `i`: sampling uniform
differences `u` for the un-relayed nodes on path `i` and then sampling the remaining edges yields
the exact same distribution on `d : EdgeIdx relays → G` as `pi (edgeDiffPMF vec sim)`. -/
private theorem corruptPath_pi_eq (vec : Fin n → G) (sim : SimState relays G) (i : Fin n)
    (hi : i ∉ sim.corrupted) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G)).bind (fun u ↦
        Cslib.Probability.PMF.pi (edgeDiffPMF vec
          { sim with corrupted := insert i sim.corrupted,
                     diff := corruptPathDiff sim i (vec i) u })) =
      Cslib.Probability.PMF.pi (edgeDiffPMF vec sim) := by
  classical
  let sim' (u : Fin (relays i) → G) : SimState relays G :=
    { sim with corrupted := insert i sim.corrupted, diff := corruptPathDiff sim i (vec i) u }
  ext d
  rw [PMF.bind_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hfilt : Finset.univ.filter (fun e : EdgeIdx relays ↦ ¬ e.1 ≠ i) =
      Finset.univ.map ⟨fun k : Fin (relays i + 1) ↦ (⟨i, k⟩ : EdgeIdx relays),
        fun _ _ h ↦ by simpa using h⟩ := by
    ext ⟨j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and, Finset.mem_map]
    constructor
    · intro hji; subst hji; exact ⟨k, rfl⟩
    · rintro ⟨_, h⟩; exact (Sigma.mk.inj_iff.mp h).1.symm
  have hterm (u : Fin (relays i) → G) :
      Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G) u *
        Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u)) d =
      (∏ e ∈ Finset.univ.filter (fun e : EdgeIdx relays ↦ e.1 ≠ i),
          edgeDiffPMF vec sim e (d e)) *
        edgeDiffPMF vec sim ⟨i, 0⟩ (d ⟨i, 0⟩) *
        ∏ m : Fin (relays i),
          ((Fintype.card G : ℝ≥0∞)⁻¹ *
            edgeDiffPMF vec (sim' u) ⟨i, m.succ⟩ (d ⟨i, m.succ⟩)) := by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
    have hsplit : (∏ e : EdgeIdx relays, edgeDiffPMF vec (sim' u) e (d e)) =
        (∏ e ∈ Finset.univ.filter (fun e : EdgeIdx relays ↦ e.1 ≠ i),
            edgeDiffPMF vec sim e (d e)) *
          (edgeDiffPMF vec sim ⟨i, 0⟩ (d ⟨i, 0⟩) *
            ∏ m : Fin (relays i), edgeDiffPMF vec (sim' u) ⟨i, m.succ⟩ (d ⟨i, m.succ⟩)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : EdgeIdx relays ↦ e.1 ≠ i)]
      congr 1
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e.1 ≠ i := (Finset.mem_filter.mp he).2
        rcases e with ⟨j, ⟨k, hk⟩⟩
        cases k with
        | zero => rfl
        | succ m =>
          have hj : j ≠ i := hne
          simp only [edgeDiffPMF, sim', Finset.mem_insert, hj, false_or, corruptPathDiff,
            ↓reduceDIte]
      · rw [hfilt, Finset.prod_map, Fin.prod_univ_succ]
        rfl
    rw [hsplit]
    have hinv : ((Fintype.card G : ℝ≥0∞)⁻¹) ^ relays i =
        ∏ _m : Fin (relays i), (Fintype.card G : ℝ≥0∞)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hinv, Finset.prod_mul_distrib]
    ring
  change (∑ u : Fin (relays i) → G,
      Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G) u *
        Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u)) d) = _
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_prod :
      (∑ u : Fin (relays i) → G,
          ∏ m : Fin (relays i),
            ((Fintype.card G : ℝ≥0∞)⁻¹ *
              edgeDiffPMF vec (sim' u) ⟨i, m.succ⟩ (d ⟨i, m.succ⟩))) =
      ∏ m : Fin (relays i), edgeDiffPMF vec sim ⟨i, m.succ⟩ (d ⟨i, m.succ⟩) := by
    have hval (u : Fin (relays i) → G) (m : Fin (relays i)) :
        edgeDiffPMF vec (sim' u) ⟨i, m.succ⟩ (d ⟨i, m.succ⟩) =
          if ⟨i, m⟩ ∈ sim.relayed then
            PMF.pure (sim.cOut ⟨i, m⟩ - sim.cIn ⟨i, m⟩) (d ⟨i, m.succ⟩)
          else PMF.pure (u m) (d ⟨i, m.succ⟩) := by
      rcases m with ⟨m, hm⟩
      change edgeDiffPMF vec (sim' u) ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩ _ = _
      simp only [edgeDiffPMF, sim', Finset.mem_insert, true_or, ↓reduceIte, corruptPathDiff,
        ↓reduceDIte]
      split_ifs <;> rfl
    simp_rw [hval]
    rw [← Fintype.prod_sum (fun (m : Fin (relays i)) (x : G) ↦
      (Fintype.card G : ℝ≥0∞)⁻¹ *
        if ⟨i, m⟩ ∈ sim.relayed then
          PMF.pure (sim.cOut ⟨i, m⟩ - sim.cIn ⟨i, m⟩) (d ⟨i, m.succ⟩)
        else PMF.pure x (d ⟨i, m.succ⟩))]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rcases m with ⟨m, hm⟩
    change _ = edgeDiffPMF vec sim ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩ (d _)
    by_cases hr : (⟨i, ⟨m, hm⟩⟩ : NodeIdx relays) ∈ sim.relayed
    · simp only [hr, ↓reduceIte, edgeDiffPMF, hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card G : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      rw [← mul_assoc, hcard, one_mul]
    · simp only [hr, ↓reduceIte, edgeDiffPMF, hi, Cslib.Probability.PMF.uniformOfFintype_apply,
        PMF.pure_apply]
      rw [Finset.sum_eq_single (d ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_prod]
  symm
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : EdgeIdx relays ↦ e.1 ≠ i),
    mul_assoc]
  congr 1
  rw [hfilt, Finset.prod_map, Fin.prod_univ_succ]
  rfl

/-- Single-step commutation of `composedSimOracle vec` and `realKeyOracle`
across `simRelate vec`. -/
private theorem composedSimOracle_step (vec : Fin n → G)
    (q : (m : ℕ) × PMF (Fin m) ⊕ RelayQuery relays G)
    (state : SimState relays G × CorruptState n G) (hinv : SimInvariant vec state) :
    (composedSimOracle vec q state).bind (fun (a, s') ↦ (simRelate vec s').map (a, ·)) =
      (simRelate vec state).bind (realKeyOracle q) := by
  classical
  rcases state with ⟨sim, cst⟩
  cases q with
  | inl p =>
    rw [composedSimOracle_inl, PMF.bind_map]
    change p.2.bind (fun y ↦ (simRelate vec (sim, cst)).bind fun t ↦ PMF.pure (y, t)) =
      (simRelate vec (sim, cst)).bind fun t ↦ p.2.bind fun y ↦ PMF.pure (y, t)
    exact PMF.bind_comm _ _ _
  | inr rq =>
    cases rq with
    | relay i m cInVal =>
      by_cases hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed
      · rw [composedSimOracle_relay_mem vec i m cInVal sim cst hr, PMF.pure_bind]
        simp only [simRelate, PMF.map_comp, PMF.bind_map, Function.comp_def, realKeyOracle,
          relayStepFn_relay, hr, ↓reduceIte]
        rfl
      · by_cases hc : i ∉ sim.corrupted
        · rw [composedSimOracle_relay_uncorrupted vec i m cInVal sim cst hr hc, PMF.bind_map]
          simp only [simRelate, Function.comp_def, realKeyOracle, relayStepFn_relay]
          let st' (cOutVal : G) : SimState relays G :=
            { sim with
              relayed := insert ⟨i, m⟩ sim.relayed
              cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
              cOut := Function.update sim.cOut ⟨i, m⟩ cOutVal }
          have hedge (δ : G) :
              edgeDiffPMF vec (st' (cInVal + δ)) =
                Function.update (edgeDiffPMF vec sim) ⟨i, m.succ⟩ (PMF.pure δ) := by
            funext ⟨j, ⟨k, hk⟩⟩
            cases k with
            | zero =>
              have hne : (⟨j, ⟨0, hk⟩⟩ : EdgeIdx relays) ≠ ⟨i, m.succ⟩ := by
                intro h
                rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩
                exact Fin.succ_ne_zero m (eq_of_heq h2).symm
              simp only [edgeDiffPMF, st', Function.update_of_ne hne]
            | succ r =>
              by_cases he : (⟨j, ⟨r + 1, hk⟩⟩ : EdgeIdx relays) = ⟨i, m.succ⟩
              · rw [he, Function.update_self]
                rcases m with ⟨m, hm⟩
                change edgeDiffPMF vec (st' (cInVal + δ)) ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩ = _
                simp only [edgeDiffPMF, st', hc, ↓reduceIte, Finset.mem_insert_self,
                  Function.update_self, add_sub_cancel_left]
              · rw [Function.update_of_ne he]
                have hnode : (⟨j, ⟨r, Nat.lt_of_succ_lt_succ hk⟩⟩ : NodeIdx relays) ≠ ⟨i, m⟩ := by
                  intro h
                  apply he
                  rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hr2⟩
                  have hmr : (⟨r, Nat.lt_of_succ_lt_succ hk⟩ : Fin (relays j)) = m := eq_of_heq hr2
                  subst hmr
                  rfl
                simp only [edgeDiffPMF, st', Finset.mem_insert, hnode, false_or,
                  Function.update_of_ne hnode]
          have hsub := Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addLeft cInVal)
            (fun cOutVal ↦
              ((Cslib.Probability.PMF.pi (edgeDiffPMF vec (st' cOutVal))).map fun d ↦
                (RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted, keyFromDiff d)).map
                  (some cOutVal, ·))
          rw [← hsub]
          simp only [Equiv.coe_addLeft, PMF.map_comp, Function.comp_def]
          have hstep :
              ((Cslib.Probability.PMF.uniformOfFintype G).bind fun δ ↦
                  (Cslib.Probability.PMF.pi (edgeDiffPMF vec (st' (cInVal + δ)))).map fun d ↦
                    (some (cInVal + δ), RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted,
                      keyFromDiff d)) =
              ((Cslib.Probability.PMF.uniformOfFintype G).bind fun δ ↦
                  (Cslib.Probability.PMF.pi
                    (Function.update (edgeDiffPMF vec sim) ⟨i, m.succ⟩ (PMF.pure δ))).map fun d ↦
                    (δ, d)).map fun ⟨δ, d⟩ ↦
                  (some (cInVal + δ), RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted,
                    keyFromDiff d) := by
            rw [PMF.map_bind]
            congr 1; funext δ
            rw [hedge δ, PMF.map_comp]
            rfl
          rw [hstep]
          have hval :
              edgeDiffPMF vec sim ⟨i, m.succ⟩ = Cslib.Probability.PMF.uniformOfFintype G := by
            rcases m with ⟨m, hm⟩
            change edgeDiffPMF vec sim ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩ = _
            simp [edgeDiffPMF, hc, hr]
          rw [← hval, Cslib.Probability.PMF.pi_bind_update_pair, PMF.map_comp]
          have hrhs :
              ((Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map fun d ↦
                  (RelayState.mk sim.relayed sim.corrupted, keyFromDiff d)).bind
                (fun ⟨rst, q⟩ ↦ PMF.pure ((if ⟨i, m⟩ ∈ rst.relayed then (none, rst)
                  else (some (relayStep q i m cInVal),
                    RelayState.mk (insert ⟨i, m⟩ rst.relayed) rst.corrupted)).1,
                  ((if ⟨i, m⟩ ∈ rst.relayed then (none, rst)
                  else (some (relayStep q i m cInVal),
                    RelayState.mk (insert ⟨i, m⟩ rst.relayed) rst.corrupted)).2, q))) =
              (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map fun d ↦
                (some (cInVal + d ⟨i, m.succ⟩),
                  RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted, keyFromDiff d) := by
            rw [PMF.bind_map]
            simp only [Function.comp_def, hr, ↓reduceIte, relayStep_keyFromDiff]
            rfl
          exact hrhs.symm
        · have hmem_c : i ∈ sim.corrupted := not_not.mp hc
          rw [composedSimOracle_relay_corrupted vec i m cInVal sim cst hr hmem_c, PMF.pure_bind]
          simp only [simRelate, PMF.map_comp, PMF.bind_map, Function.comp_def, realKeyOracle,
            relayStepFn_relay, hr, ↓reduceIte]
          let st' : SimState relays G :=
            { sim with
              relayed := insert ⟨i, m⟩ sim.relayed
              cIn := Function.update sim.cIn ⟨i, m⟩ cInVal
              cOut := Function.update sim.cOut ⟨i, m⟩ (cInVal + sim.diff ⟨i, m.succ⟩) }
          have hedge : edgeDiffPMF vec st' = edgeDiffPMF vec sim := by
            funext ⟨j, ⟨k, hk⟩⟩
            cases k with
            | zero => rfl
            | succ r =>
              by_cases hj : j ∈ sim.corrupted
              · simp [edgeDiffPMF, st', hj]
              · have hne : (⟨j, ⟨r, Nat.lt_of_succ_lt_succ hk⟩⟩ : NodeIdx relays) ≠ ⟨i, m⟩ := by
                  intro h
                  have hji : j = i := (Sigma.mk.inj_iff.mp h).1
                  exact hj (hji ▸ hmem_c)
                simp [edgeDiffPMF, st', hj, Finset.mem_insert, hne]
          rw [hedge]
          change (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).bind
              (fun d ↦ PMF.pure (some (cInVal + sim.diff ⟨i, m.succ⟩),
                RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted, keyFromDiff d)) =
            (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).bind
              (fun d ↦ PMF.pure (some (relayStep (keyFromDiff d) i m cInVal),
                RelayState.mk (insert ⟨i, m⟩ sim.relayed) sim.corrupted, keyFromDiff d))
          apply Cslib.Probability.PMF.bind_congr_on_support
          intro d hd
          rw [Cslib.Probability.PMF.mem_support_pi_iff] at hd
          have hdm := hd ⟨i, m.succ⟩
          rcases m with ⟨m, hm⟩
          change d ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩ ∈
              (edgeDiffPMF vec sim ⟨i, ⟨m + 1, Nat.succ_lt_succ hm⟩⟩).support at hdm
          simp only [edgeDiffPMF, hmem_c, ↓reduceIte, PMF.mem_support_pure_iff] at hdm
          have hdm' : d ⟨i, (Fin.mk m hm).succ⟩ = sim.diff ⟨i, (Fin.mk m hm).succ⟩ := hdm
          rw [relayStep_keyFromDiff, hdm']
    | corrupt i m =>
      by_cases hr : (⟨i, m⟩ : NodeIdx relays) ∈ sim.relayed
      · rw [composedSimOracle_corrupt_mem vec i m sim cst hr, PMF.pure_bind]
        simp only [simRelate, PMF.map_comp, PMF.bind_map, Function.comp_def, realKeyOracle,
          relayStepFn_corrupt, hr, ↓reduceIte]
        rfl
      · by_cases hc : i ∉ sim.corrupted
        · rw [composedSimOracle_corrupt_first vec i m sim cst hr hc, PMF.bind_map]
          simp only [simRelate, PMF.bind_map, Function.comp_def, realKeyOracle, relayStepFn_corrupt,
            hr, ↓reduceIte]
          let sim' (u : Fin (relays i) → G) : SimState relays G :=
            { sim with corrupted := insert i sim.corrupted,
                       diff := corruptPathDiff sim i (vec i) u }
          have hlhs :
              ((Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G)).bind fun u ↦
                  ((Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u))).map fun d ↦
                    (RelayState.mk sim.relayed (insert i sim.corrupted), keyFromDiff d)).map
                    (some (keyFromDiff (corruptPathDiff sim i (vec i) u) ⟨i, m.castSucc⟩,
                           keyFromDiff (corruptPathDiff sim i (vec i) u) ⟨i, m.succ⟩), ·)) =
              ((Cslib.Probability.PMF.uniformOfFintype (Fin (relays i) → G)).bind fun u ↦
                  Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u))).map fun d ↦
                (some (keyFromDiff d ⟨i, m.castSucc⟩, keyFromDiff d ⟨i, m.succ⟩),
                  RelayState.mk sim.relayed (insert i sim.corrupted), keyFromDiff d) := by
            rw [PMF.map_bind]
            congr 1; funext u
            rw [PMF.map_comp]
            change (Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u))).bind (fun d ↦ PMF.pure _) =
              (Cslib.Probability.PMF.pi (edgeDiffPMF vec (sim' u))).bind (fun d ↦ PMF.pure _)
            apply Cslib.Probability.PMF.bind_congr_on_support
            intro d hd
            rw [Cslib.Probability.PMF.mem_support_pi_iff] at hd
            have hpath : ∀ k : Fin (relays i + 1),
                corruptPathDiff sim i (vec i) u ⟨i, k⟩ = d ⟨i, k⟩ := by
              intro ⟨k, hk⟩
              have hdk := hd ⟨i, ⟨k, hk⟩⟩
              cases k with
              | zero =>
                simp only [edgeDiffPMF, sim', PMF.mem_support_pure_iff] at hdk
                simp only [corruptPathDiff, ↓reduceDIte, hdk]
              | succ r =>
                simp only [edgeDiffPMF, sim', Finset.mem_insert_self, ↓reduceIte,
                  PMF.mem_support_pure_iff] at hdk
                exact hdk.symm
            rw [keyFromDiff_congr_path hpath m.castSucc, keyFromDiff_congr_path hpath m.succ]
            rfl
          rw [hlhs, corruptPath_pi_eq vec sim i hc]
          rfl
        · have hmem_c : i ∈ sim.corrupted := not_not.mp hc
          rw [composedSimOracle_corrupt_again vec i m sim cst hr hmem_c, PMF.pure_bind]
          simp only [simRelate, PMF.map_comp, PMF.bind_map, Function.comp_def, realKeyOracle,
            relayStepFn_corrupt, hr, ↓reduceIte]
          rw [Finset.insert_eq_of_mem hmem_c]
          change (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).bind (fun d ↦ PMF.pure _) =
            (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).bind (fun d ↦ PMF.pure _)
          apply Cslib.Probability.PMF.bind_congr_on_support
          intro d hd
          rw [Cslib.Probability.PMF.mem_support_pi_iff] at hd
          have hpath : ∀ k : Fin (relays i + 1), sim.diff ⟨i, k⟩ = d ⟨i, k⟩ := by
            intro ⟨k, hk⟩
            have hdk := hd ⟨i, ⟨k, hk⟩⟩
            cases k with
            | zero =>
              simp only [edgeDiffPMF, PMF.mem_support_pure_iff] at hdk
              exact (hinv.2 i hmem_c).trans hdk.symm
            | succ r =>
              simp only [edgeDiffPMF, hmem_c, ↓reduceIte, PMF.mem_support_pure_iff] at hdk
              exact hdk.symm
          rw [keyFromDiff_congr_path hpath m.castSucc, keyFromDiff_congr_path hpath m.succ]

/-- Initial-state key-distribution identity: sampling `cInit ← U(G^n)` and completing the
remaining edge differences via `edgeDiffPMF vec (SimState.init cInit)` produces the exact same
joint distribution on `(cInit, q)` as sampling `q ← U(G^{|E|})` and setting
`cInit = aliceEncrypt vec q`. -/
private theorem init_cInit_key_eq (vec : Fin n → G) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind (fun cInit ↦
        (Cslib.Probability.PMF.pi (edgeDiffPMF vec (SimState.init cInit))).map fun d ↦
          (cInit, keyFromDiff d)) =
      (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).map fun q ↦
        (aliceEncrypt vec q, q) := by
  classical
  have h1 :
      (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).map
          (fun q ↦ (aliceEncrypt vec q, q)) =
        (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).map
          (fun d ↦ (fun i ↦ vec i + d ⟨i, 0⟩, keyFromDiff d)) := by
    conv_lhs =>
      rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv
        (keyDiffEquiv (relays := relays) (G := G)).symm, PMF.map_comp]
    congr 1
    funext d
    simp only [Function.comp_def, keyDiffEquiv_symm_apply, Prod.mk.injEq, and_true]
    funext i
    exact aliceEncrypt_keyFromDiff vec d i
  rw [h1]
  ext ⟨cInit, q⟩
  rw [PMF.bind_apply, tsum_fintype, PMF.map_apply]
  trans (if (∀ i : Fin n, cInit i = vec i + keyDiff q ⟨i, 0⟩) then
      (Fintype.card (EdgeIdx relays → G) : ℝ≥0∞)⁻¹
    else 0)
  swap
  · symm
    rw [tsum_eq_single (keyDiff q)]
    · by_cases hall : ∀ i : Fin n, cInit i = vec i + keyDiff q ⟨i, 0⟩
      · have heq : (cInit, q) = (fun i ↦ vec i + keyDiff q ⟨i, 0⟩, keyFromDiff (keyDiff q)) := by
          rw [keyFromDiff_keyDiff]
          exact Prod.ext (funext hall) rfl
        simp [hall, heq, Cslib.Probability.PMF.uniformOfFintype_apply]
      · have hne : (cInit, q) ≠ (fun i ↦ vec i + keyDiff q ⟨i, 0⟩, keyFromDiff (keyDiff q)) := by
          intro h
          apply hall
          intro i
          exact congrFun (Prod.mk.inj h).1 i
        simp [hall, hne]
    · intro d hd
      have hne : (cInit, q) ≠ (fun i ↦ vec i + d ⟨i, 0⟩, keyFromDiff d) := by
        intro h
        apply hd
        have hq := (Prod.mk.inj h).2
        rw [hq, keyDiff_keyFromDiff]
      simp [hne]
  rw [Finset.sum_eq_single cInit]
  · rw [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single (keyDiff q)]
    · rw [keyFromDiff_keyDiff, Cslib.Probability.PMF.pi_apply]
      simp only [↓reduceIte]
      have hprod : (∏ e : EdgeIdx relays, edgeDiffPMF vec (SimState.init cInit) e (keyDiff q e)) =
          (∏ i : Fin n, PMF.pure (cInit i - vec i) (keyDiff q ⟨i, 0⟩)) *
            ∏ e : NodeIdx relays, (Fintype.card G : ℝ≥0∞)⁻¹ := by
        rw [Fintype.prod_sigma, Fintype.prod_sigma]
        simp_rw [Fin.prod_univ_succ]
        rw [Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun m _ ↦ ?_
        rcases m with ⟨m, hm⟩
        simp [edgeDiffPMF, SimState.init, Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [hprod]
      by_cases hall : ∀ i : Fin n, cInit i = vec i + keyDiff q ⟨i, 0⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
        have hone : (∏ i : Fin n, PMF.pure (cInit i - vec i) (keyDiff q ⟨i, 0⟩)) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          have hi : keyDiff q ⟨i, 0⟩ = cInit i - vec i := by rw [hall i]; abel
          simp [hi]
        rw [hone, one_mul]
        have hcard : Fintype.card (EdgeIdx relays) = n + Fintype.card (NodeIdx relays) :=
          card_edgeIdx_eq_add_card_nodeIdx relays
        simp only [Fintype.card_fun, Fintype.card_fin, hcard, Finset.prod_const, Finset.card_univ,
          Nat.cast_pow, ENNReal.inv_pow, pow_add]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          ENNReal.mul_inv (Or.inl (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
            (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
          ENNReal.inv_pow, ENNReal.inv_pow]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hzero : PMF.pure (cInit i₀ - vec i₀) (keyDiff q ⟨i₀, 0⟩) = 0 := by
          rw [PMF.pure_apply, ite_eq_right_iff]
          intro h
          exfalso
          apply hi₀
          rw [h]; abel
        have hprod0 : (∏ i : Fin n, PMF.pure (cInit i - vec i) (keyDiff q ⟨i, 0⟩)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
        rw [hprod0, zero_mul, mul_zero]
    · intro d hd
      have hne : (cInit, q) ≠ (cInit, keyFromDiff d) := by
        intro h
        apply hd
        have hq := (Prod.mk.inj h).2
        rw [hq, keyDiff_keyFromDiff]
      simp [hne]
  · intro c' _ hc'
    have hzero : ((Cslib.Probability.PMF.pi (edgeDiffPMF vec (SimState.init c'))).map
        fun d ↦ (c', keyFromDiff d)) (cInit, q) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun d ↦ ?_
      have hne : (cInit, q) ≠ (c', keyFromDiff d) := fun h ↦ hc' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ cInit) h

omit [Fintype G] in
/-- Running `realKeyOracle` on `(RelayState.empty, q)` is equivalent to running `relayOracle q`
and tagging the output with `q`. -/
private theorem run_realKeyOracle_eq {α : Type}
    (prog : ClassicalOracleAdv (relayResp relays G) α) (q : EdgeIdx relays → G)
    (rst : RelayState relays) :
    (OracleComp.interpret realKeyOracle prog).run (rst, q) =
      ((OracleComp.interpret
          (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
          prog).run rst).map fun ⟨a, rst'⟩ ↦ (a, rst', q) := by
  induction prog using OracleComp.induction generalizing rst with
  | pure a =>
    rw [OracleComp.run_interpret_pure, OracleComp.run_interpret_pure]
    simp [Cslib.Probability.PMF.monad_pure_eq_pure]
  | query_bind qry cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query]
    cases qry with
    | inl p =>
      simp only [realKeyOracle, StateT.lift, pmfHandler_apply,
        Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
      congr 1; funext y; exact ih y rst
    | inr rq =>
      simp only [realKeyOracle, relayOracle_apply, OracleComp.sumHandler,
        Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
      exact ih (relayStepFn q rq rst).1 (relayStepFn q rq rst).2

/-- **Core joint simulation theorem** for both `alg:ind-reduction` and `alg:integrity-reduction`:
running any adaptive relay adversary `prog` against `simRelayHandler` (and `corruptSSSOracle vec`)
on uniformly sampled `cInit`, then completing keys via `simRelate vec`, yields the exact same joint
distribution on `(output, RelayState, keyVector)` as running `prog (aliceEncrypt vec q)` in the
uniform-key relay game (`G₁` / `G₂`). -/
private theorem sim_relay_joint_eq_real {α : Type} (vec : Fin n → G)
    (prog : (Fin n → G) → ClassicalOracleAdv (relayResp relays G) α) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind (fun cInit ↦
        ((OracleComp.interpret (composedSimOracle vec) (prog cInit)).run
          (SimState.init cInit, CorruptState.empty n G)).bind fun ⟨a, state⟩ ↦
          (simRelate vec state).map fun ⟨rst, q⟩ ↦ (a, rst, q)) =
      (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
        ((OracleComp.interpret
            (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
            (prog (aliceEncrypt vec q))).run (RelayState.empty relays)).map fun ⟨a, rst⟩ ↦
          (a, rst, q) := by
  have hsim (cInit : Fin n → G) :
      ((OracleComp.interpret (composedSimOracle vec) (prog cInit)).run
          (SimState.init cInit, CorruptState.empty n G)).bind
          (fun ⟨a, state⟩ ↦ (simRelate vec state).map fun ⟨rst, q⟩ ↦ (a, rst, q)) =
      (simRelate vec (SimState.init cInit, CorruptState.empty n G)).bind fun t ↦
        (OracleComp.interpret realKeyOracle (prog cInit)).run t := by
    exact OracleComp.run_interpret_simulation_of_invariant
      (composedSimOracle vec) realKeyOracle (simRelate vec) (SimInvariant vec)
      (composedSimOracle_preserve vec) (composedSimOracle_step vec)
      (prog cInit) (SimState.init cInit, CorruptState.empty n G)
      (simInvariant_init relays vec cInit)
  simp_rw [hsim]
  calc
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind (fun cInit ↦
        (simRelate vec (SimState.init cInit, CorruptState.empty n G)).bind fun t ↦
          (OracleComp.interpret realKeyOracle (prog cInit)).run t)
        = ((Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind fun cInit ↦
            (Cslib.Probability.PMF.pi (edgeDiffPMF vec (SimState.init cInit))).map fun d ↦
              (cInit, keyFromDiff d)).bind fun ⟨cInit, q⟩ ↦
            (OracleComp.interpret realKeyOracle (prog cInit)).run (RelayState.empty relays, q) := by
      simp only [simRelate, SimState.init, RelayState.empty_eq, PMF.bind_bind, PMF.bind_map,
        Function.comp_def]
    _ = ((Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).map fun q ↦
            (aliceEncrypt vec q, q)).bind fun ⟨cInit, q⟩ ↦
            (OracleComp.interpret realKeyOracle (prog cInit)).run (RelayState.empty relays, q) := by
      rw [init_cInit_key_eq vec]
    _ = (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
          ((OracleComp.interpret
              (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
              (prog (aliceEncrypt vec q))).run (RelayState.empty relays)).map fun ⟨a, rst⟩ ↦
            (a, rst, q) := by
      rw [PMF.bind_map]
      congr 1; funext q; exact run_realKeyOracle_eq (prog (aliceEncrypt vec q)) q _

end Simulator

/-! ### Game Hop 2 for Confidentiality (`alg:ind-reduction`, `eq:ind-sss-g2`) -/

section ConfidentialityHop2

variable {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type} [AddCommGroup G] [Fintype G]

/-- **Confidentiality reduction `B = (B₀, B₁)` (`alg:ind-reduction`, `main.tex:1460-1509`)**:
transforms any classical `Ind-Relay` adversary into an `Ind-SSS` adversary by sampling random
initial ciphertexts `cInit ← U(G^n)` and simulating `Relay` and `R.Corrupt` using `SSS.Corrupt`. -/
noncomputable def indReduction (adv : ClassicalIndRelayAdv relays S G) : IndSSSAdv n S G where
  StateA := adv.StateA
  chooseSecrets := adv.chooseSecrets
  guess stA :=
    (sampleUniform (Fin n → G) (spec := corruptSSSpec n G)) >>= fun cInit ↦
      ((OracleComp.interpret simRelayHandler (adv.guess stA cInit)).run
          (SimState.init cInit)) >>= fun ⟨b', _sim⟩ ↦ Pure.pure b'

private theorem runCorruptSSS_indReduction (adv : ClassicalIndRelayAdv relays S G)
    (stA : adv.StateA) (vec : Fin n → G) :
    (runCorruptSSS vec ((indReduction adv).guess stA) (CorruptState.empty n G)).map
        (fun ⟨b', cst⟩ ↦ (b', cst.corrupted)) =
      (Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
        ((OracleComp.interpret
            (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
            (adv.guess stA (aliceEncrypt vec q))).run (RelayState.empty relays)).map fun ⟨b', rst⟩ ↦
          (b', rst.corrupted) := by
  have h1 :
      runCorruptSSS vec ((indReduction adv).guess stA) (CorruptState.empty n G) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind fun cInit ↦
          ((OracleComp.interpret (composedSimOracle vec) (adv.guess stA cInit)).run
            (SimState.init cInit, CorruptState.empty n G)).map fun ⟨b', _sim, cst⟩ ↦ (b', cst) := by
    rw [runCorruptSSS_eq_interpret]
    dsimp only [indReduction]
    simp only [OracleComp.run_interpret_bind, run_interpret_sampleUniform,
      Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext cInit
    rw [OracleComp.run_interpret_run_interpret]
    simp only [Functor.map, OracleComp.run_interpret_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  rw [h1, PMF.map_bind]
  have hjoint := congrArg (PMF.map fun ⟨b', rst, _q⟩ ↦ (b', rst.corrupted))
    (sim_relay_joint_eq_real vec (adv.guess stA))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hjoint
  rw [← hjoint]
  congr 1; funext cInit
  rw [PMF.map_comp]
  change ((OracleComp.interpret (composedSimOracle vec) (adv.guess stA cInit)).run
      (SimState.init cInit, CorruptState.empty n G)).bind
        (fun x ↦ PMF.pure (x.1, x.2.2.corrupted)) =
    ((OracleComp.interpret (composedSimOracle vec) (adv.guess stA cInit)).run
      (SimState.init cInit, CorruptState.empty n G)).bind
        (fun x ↦ (simRelate vec x.2).map fun y ↦ (x.1, y.1.corrupted))
  apply Cslib.Probability.PMF.bind_congr_on_support
  rintro ⟨b', sim, cst⟩ hmem
  have hinv : SimInvariant vec (sim, cst) :=
    OracleComp.run_interpret_invariant (composedSimOracle vec) (SimInvariant vec)
      (composedSimOracle_preserve vec) (adv.guess stA cInit)
      (SimState.init cInit, CorruptState.empty n G) (simInvariant_init relays vec cInit)
      b' (sim, cst) hmem
  rw [hinv.1]
  simp only [simRelate, PMF.map_comp, Function.comp_def]
  exact (PMF.bind_const _ _).symm

/-- **Game Hop 2 for Confidentiality (`eq:ind-sss-g2`, `main.tex:1456`)**:
game `G₁` (`indRelayGameUniform`) has the exact same distribution as `Ind-SSS` played by
`indReduction adv`. -/
theorem indRelayGameUniform_eq_indSSS (sss : SecretSharingScheme n S G)
    (adv : ClassicalIndRelayAdv relays S G) :
    indRelayGameUniform sss adv = indSSSGame sss (indReduction adv) := by
  classical
  rw [indRelayGameUniform_eq_bind, indSSSGame_eq_bind]
  congr 1; funext b; congr 1; funext x; rcases x with ⟨s₀, s₁, stA⟩; dsimp only; congr 1; funext vec
  have heq := congrArg
    (PMF.map fun ⟨b', T⟩ ↦ indWinCond sss.access b b' T)
    (runCorruptSSS_indReduction adv stA vec)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at heq
  exact heq.symm

/-- `indReduction` preserves the unqualified-adversary property. -/
theorem indReduction_isUnqualified (sss : SecretSharingScheme n S G)
    {adv : ClassicalIndRelayAdv relays S G} (hunq : adv.IsUnqualified sss.access) :
    (indReduction adv).IsUnqualified sss := by
  intro s₀ s₁ stA hmem b vec _ b' cst hsupp
  have hmap_supp : (b', cst.corrupted) ∈
      ((runCorruptSSS vec ((indReduction adv).guess stA) (CorruptState.empty n G)).map
        fun ⟨b', cst⟩ ↦ (b', cst.corrupted)).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨(b', cst), hsupp, rfl⟩
  rw [runCorruptSSS_indReduction adv stA vec, PMF.mem_support_bind_iff] at hmap_supp
  obtain ⟨q, _, hq⟩ := hmap_supp
  rw [PMF.mem_support_map_iff] at hq
  obtain ⟨⟨b'', rst⟩, hrst, heq⟩ := hq
  have hT : rst.corrupted = cst.corrupted := (Prod.mk.inj heq).2
  rw [← hT]
  exact hunq s₀ s₁ stA hmem q (aliceEncrypt vec q) b'' rst hrst

end ConfidentialityHop2

/-! ### Game Hop 2 for Integrity (`alg:integrity-reduction`, `eq:int-hop2`) -/

section IntegrityHop2

variable {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G : Type} [AddCommGroup G] [Fintype G]

/-- Per-path translation of Bob's received ciphertext `cFinal i` into the shift/replacement
element `a_i` of `Shift-Robust-SSS` (`alg:integrity-reduction:1685-1700`), using fresh randomness
`r i` for uncorrupted incompletely relayed paths. -/
private def translatePathShift (cFinal : Fin n → Option G) (sim : SimState relays G)
    (r : Fin n → G) (i : Fin n) : Option G :=
  match cFinal i with
  | none => none
  | some cLast =>
    if i ∈ sim.corrupted then
      some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩)
    else if ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed then
      some ((cLast - sim.cInit i) + ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩))
    else
      some (r i)

/-- **Integrity reduction `B = (B₀, B₁)` (`alg:integrity-reduction`, `main.tex:1669-1711`)**:
transforms any classical `Forge-Relay` adversary into a `Shift-Robust-SSS` adversary. -/
noncomputable def integrityReduction (adv : ClassicalForgeRelayAdv relays S G) :
    ShiftSSSAdv n S G where
  StateA := adv.StateA
  chooseSecret := adv.chooseSecret
  forge stA :=
    (sampleUniform (Fin n → G) (spec := corruptSSSpec n G)) >>= fun cInit ↦
      ((OracleComp.interpret simRelayHandler (adv.forge stA cInit)).run
          (SimState.init cInit)) >>= fun ⟨cFinal, sim⟩ ↦
        (sampleUniform (Fin n → G) (spec := corruptSSSpec n G)) >>= fun r ↦
          Pure.pure (translatePathShift cFinal sim r)

/-- Single-path decryption distribution on an uncorrupted path `i` when at least one intermediate
node `m*` was not relayed: subtracting an independent uniform key difference `d_{i, m*+1}` makes
`cLast - q_{i, ℓ_i}` uniformly distributed on `G` (`alg:integrity-reduction:1659-1661`). -/
private theorem bobDecrypt_path_incomplete_uniform (vec : Fin n → G) (sim : SimState relays G)
    (i : Fin n) (hc : i ∉ sim.corrupted) (m₀ : Fin (relays i)) (hm₀ : ⟨i, m₀⟩ ∉ sim.relayed)
    (cLast : G) :
    (Cslib.Probability.PMF.pi (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩)).map
        (fun di ↦ cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) =
      Cslib.Probability.PMF.uniformOfFintype G := by
  classical
  let piPath := Cslib.Probability.PMF.pi (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩)
  have hval : edgeDiffPMF vec sim ⟨i, m₀.succ⟩ = Cslib.Probability.PMF.uniformOfFintype G := by
    rcases m₀ with ⟨m₀, hm₀lt⟩
    simp [edgeDiffPMF, hc, hm₀]
  have hdecomp : piPath =
      (Cslib.Probability.PMF.uniformOfFintype G).bind fun x ↦
        Cslib.Probability.PMF.pi (Function.update
          (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure x)) := by
    have h := Cslib.Probability.PMF.pi_bind_update
      (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ
    simpa only [piPath, hval] using h.symm
  change piPath.map (fun di ↦ cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) = _
  rw [hdecomp, PMF.map_bind]
  have hswap :
      (Cslib.Probability.PMF.uniformOfFintype G).bind (fun x ↦
          (Cslib.Probability.PMF.pi (Function.update
            (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure x))).map
            fun di ↦ cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) =
      (Cslib.Probability.PMF.pi (Function.update
          (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure 0))).bind
        fun di₀ ↦
          (Cslib.Probability.PMF.uniformOfFintype G).map fun x ↦
            (cLast - (di₀ 0 + ∑ m ∈ Finset.univ.erase m₀, di₀ m.succ)) - x := by
    have hstep (x : G) :
        (Cslib.Probability.PMF.pi (Function.update
            (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure x))).map
          (fun di ↦ cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) =
        (Cslib.Probability.PMF.pi (Function.update
            (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure 0))).map
          (fun di₀ ↦ (cLast - (di₀ 0 + ∑ m ∈ Finset.univ.erase m₀, di₀ m.succ)) - x) := by
      let upd (di₀ : Fin (relays i + 1) → G) : Fin (relays i + 1) → G :=
        Function.update di₀ m₀.succ x
      have hpi_upd :
          Cslib.Probability.PMF.pi (Function.update
              (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure x)) =
          (Cslib.Probability.PMF.pi (Function.update
              (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩) m₀.succ (PMF.pure 0))).map
            upd := by
        let f (k : Fin (relays i + 1)) : G → G := if k = m₀.succ then fun _ ↦ x else id
        have hmap := Cslib.Probability.PMF.pi_map
          (Function.update (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩)
            m₀.succ (PMF.pure 0)) f
        have hfn : (fun k ↦ (Function.update
            (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩)
            m₀.succ (PMF.pure 0) k).map (f k)) =
          Function.update (fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩)
            m₀.succ (PMF.pure x) := by
          funext k
          by_cases hk : k = m₀.succ
          · subst hk; simp [f, PMF.pure_map]
          · simp [f, hk, PMF.map_id]
        have hupd : (fun di₀ k ↦ f k (di₀ k)) = upd := by
          funext di₀ k
          by_cases hk : k = m₀.succ
          · subst hk; simp [f, upd]
          · simp [f, upd, hk]
        rw [hfn, hupd] at hmap
        exact hmap
      rw [hpi_upd, PMF.map_comp]
      congr 1
      funext di₀
      simp only [Function.comp_def, upd]
      rw [Function.update_of_ne (Fin.succ_ne_zero m₀).symm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₀), Function.update_self]
      have herase : (∑ m ∈ Finset.univ.erase m₀, Function.update di₀ m₀.succ x m.succ) =
          ∑ m ∈ Finset.univ.erase m₀, di₀ m.succ := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m.succ ≠ m₀.succ := fun h ↦ (Finset.ne_of_mem_erase hm) (Fin.succ_inj.mp h)
        rw [Function.update_of_ne hne]
      rw [herase]
      abel
    simp_rw [hstep]
    simp only [PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hswap]
  have hconst : ∀ di₀ : Fin (relays i + 1) → G,
      (Cslib.Probability.PMF.uniformOfFintype G).map
        (fun x ↦ (cLast - (di₀ 0 + ∑ m ∈ Finset.univ.erase m₀, di₀ m.succ)) - x) =
      Cslib.Probability.PMF.uniformOfFintype G := fun di₀ ↦ by
    let e : G ≃ G := Equiv.subLeft (cLast - (di₀ 0 + ∑ m ∈ Finset.univ.erase m₀, di₀ m.succ))
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  simp_rw [hconst]
  exact PMF.bind_const _ _

/-- **Per-path equivalence of translated shift and Bob's decryption** on any simulator state
satisfying `SimInvariant vec (sim, cst)`. -/
private theorem translateShift_dist_eq_bobDecrypt (vec : Fin n → G)
    (cFinal : Fin n → Option G) (sim : SimState relays G) (cst : CorruptState n G)
    (hinv : SimInvariant vec (sim, cst)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).map
        (fun r ↦ (applyShiftVector cst.corrupted vec (translatePathShift cFinal sim r),
          cst.corrupted)) =
      (simRelate vec (sim, cst)).map fun ⟨rst, q⟩ ↦ (bobDecrypt q cFinal, rst.corrupted) := by
  classical
  have hfirst :
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).map
          (fun r ↦ applyShiftVector cst.corrupted vec (translatePathShift cFinal sim r)) =
        (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map
          (fun d ↦ bobDecrypt (keyFromDiff d) cFinal) := by
    let eSigma : (EdgeIdx relays → G) ≃ (∀ i : Fin n, Fin (relays i + 1) → G) :=
      ⟨fun d i k ↦ d ⟨i, k⟩, fun f e ↦ f e.1 e.2, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hpi_curry :
        (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map eSigma =
          Cslib.Probability.PMF.pi fun i : Fin n ↦
            Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩ := by
      ext f
      rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_eq_single (eSigma.symm f)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.pi_apply,
          Fintype.prod_sigma]
        rfl
      · intro d hd
        have hne : f ≠ eSigma d := fun h ↦ hd (eSigma.symm_apply_eq.mpr h).symm
        simp [hne]
    have hbob_eq (d : EdgeIdx relays → G) :
        bobDecrypt (keyFromDiff d) cFinal =
          fun i ↦ optSub (cFinal i)
            (some (eSigma d i 0 + ∑ m : Fin (relays i), eSigma d i m.succ)) := by
      funext i
      simp only [bobDecrypt_apply, keyFromDiff_last, eSigma, Equiv.coe_fn_mk]
    have hrhs_pi :
        (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map
            (fun d ↦ bobDecrypt (keyFromDiff d) cFinal) =
          Cslib.Probability.PMF.pi fun i : Fin n ↦
            (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦ edgeDiffPMF vec sim ⟨i, k⟩).map
              fun di ↦ optSub (cFinal i) (some (di 0 + ∑ m : Fin (relays i), di m.succ)) := by
      rw [Cslib.Probability.PMF.pi_map, ← hpi_curry, PMF.map_comp]
      congr 1
      funext d
      exact hbob_eq d
    have hlhs_pi :
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).map
            (fun r ↦ applyShiftVector cst.corrupted vec (translatePathShift cFinal sim r)) =
          Cslib.Probability.PMF.pi fun i : Fin n ↦
            (Cslib.Probability.PMF.uniformOfFintype G).map fun ri ↦
              if i ∈ sim.corrupted then
                match cFinal i with
                | none => none
                | some cLast => some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩)
              else
                match cFinal i with
                | none => none
                | some cLast =>
                  if ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed then
                    some (vec i + ((cLast - sim.cInit i) +
                      ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩)))
                  else
                    some (vec i + ri) := by
      rw [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype]
      congr 1
      funext r
      funext i
      rw [hinv.1]
      simp only [applyShiftVector_apply, translatePathShift]
      cases hcF : cFinal i with
      | none =>
        by_cases hc : i ∈ sim.corrupted <;> simp [hc]
      | some cLast =>
        by_cases hc : i ∈ sim.corrupted
        · simp [hc]
        · by_cases hall : ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed <;>
            simp [hc, hall]
    rw [hlhs_pi, hrhs_pi]
    congr 1
    funext i
    cases hcF : cFinal i with
    | none =>
      simp only [optSub_none_left]
      by_cases hc : i ∈ sim.corrupted <;>
        simp only [hc, ↓reduceIte, PMF.map, Function.comp_def, PMF.bind_const]
    | some cLast =>
      simp only [optSub_some_some]
      by_cases hc : i ∈ sim.corrupted
      · simp only [hc, ↓reduceIte]
        rw [show (Cslib.Probability.PMF.uniformOfFintype G).map
              (fun _ ↦ some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩)) =
              PMF.pure (some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩)) from by
            simp only [PMF.map, Function.comp_def, PMF.bind_const]]
        symm
        have hconst : ∀ di ∈ (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
              edgeDiffPMF vec sim ⟨i, k⟩).support,
            some (cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) =
              some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩) := by
          intro di hdi
          rw [Cslib.Probability.PMF.mem_support_pi_iff] at hdi
          have hd0 : di 0 = sim.diff ⟨i, 0⟩ := by
            have h0 : di 0 ∈ (PMF.pure (sim.cInit i - vec i)).support := hdi 0
            rw [PMF.mem_support_pure_iff] at h0
            exact h0.trans (hinv.2 i hc).symm
          have hdm (m : Fin (relays i)) : di m.succ = sim.diff ⟨i, m.succ⟩ := by
            rcases m with ⟨m, hmlt⟩
            have hm : di ⟨m + 1, Nat.succ_lt_succ hmlt⟩ ∈
                (PMF.pure (sim.diff ⟨i, ⟨m + 1, Nat.succ_lt_succ hmlt⟩⟩)).support := by
              have := hdi ⟨m + 1, Nat.succ_lt_succ hmlt⟩
              simpa only [edgeDiffPMF, hc, ↓reduceIte] using this
            rwa [PMF.mem_support_pure_iff] at hm
          rw [keyFromDiff_last, hd0]
          congr 2
          congr 1
          exact Finset.sum_congr rfl fun m _ ↦ hdm m
        change (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
            edgeDiffPMF vec sim ⟨i, k⟩).bind (fun di ↦ PMF.pure _) = _
        calc
          _ = (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
                edgeDiffPMF vec sim ⟨i, k⟩).bind
                (fun _ ↦ PMF.pure
                  (some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩))) := by
            apply Cslib.Probability.PMF.bind_congr_on_support
            exact fun di hdi ↦ congrArg PMF.pure (hconst di hdi)
          _ = PMF.pure (some (cLast - keyFromDiff sim.diff ⟨i, Fin.last (relays i)⟩)) :=
            PMF.bind_const _ _
      · simp only [hc, ↓reduceIte]
        by_cases hall : ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed
        · rw [show (Cslib.Probability.PMF.uniformOfFintype G).map
              (fun ri : G ↦ if ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed then
                some (vec i + ((cLast - sim.cInit i) +
                  ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩)))
                else some (vec i + ri)) =
              PMF.pure (some (vec i + ((cLast - sim.cInit i) +
                ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩)))) from by
            have hf : (fun ri : G ↦ if ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed then
                some (vec i + ((cLast - sim.cInit i) +
                  ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩)))
                else some (vec i + ri)) =
              fun _ ↦ some (vec i + ((cLast - sim.cInit i) +
                ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩))) :=
              funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hall h
            rw [hf]; exact PMF.bind_const _ _]
          symm
          have hconst : ∀ di ∈ (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
                edgeDiffPMF vec sim ⟨i, k⟩).support,
              some (cLast - (di 0 + ∑ m : Fin (relays i), di m.succ)) =
                some (vec i + ((cLast - sim.cInit i) +
                  ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩))) := by
            intro di hdi
            rw [Cslib.Probability.PMF.mem_support_pi_iff] at hdi
            let dFull : EdgeIdx relays → G := fun e ↦ if h : e.1 = i then di (h ▸ e.2) else 0
            have hd0 : dFull ⟨i, 0⟩ = sim.cInit i - vec i := by
              have h0 : di 0 ∈ (PMF.pure (sim.cInit i - vec i)).support := hdi 0
              rw [PMF.mem_support_pure_iff] at h0
              simpa [dFull] using h0
            have hdm (m : Fin (relays i)) :
                dFull ⟨i, m.succ⟩ = sim.cOut ⟨i, m⟩ - sim.cIn ⟨i, m⟩ := by
              have hrel := hall m
              rcases m with ⟨m, hmlt⟩
              have hm : di ⟨m + 1, Nat.succ_lt_succ hmlt⟩ ∈
                  (PMF.pure (sim.cOut ⟨i, ⟨m, hmlt⟩⟩ - sim.cIn ⟨i, ⟨m, hmlt⟩⟩)).support := by
                have := hdi ⟨m + 1, Nat.succ_lt_succ hmlt⟩
                simpa only [edgeDiffPMF, hc, hrel, ↓reduceIte] using this
              rw [PMF.mem_support_pure_iff] at hm
              simpa [dFull] using hm
            have htel := telescoping_path_shift dFull i (vec i) (sim.cInit i) cLast
              (fun m ↦ sim.cIn ⟨i, m⟩) (fun m ↦ sim.cOut ⟨i, m⟩) hd0 hdm
            rw [keyFromDiff_last] at htel
            simpa [dFull] using congrArg some htel
          change (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
              edgeDiffPMF vec sim ⟨i, k⟩).bind (fun di ↦ PMF.pure _) = _
          calc
            _ = (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
                  edgeDiffPMF vec sim ⟨i, k⟩).bind
                  (fun _ ↦ PMF.pure (some (vec i + ((cLast - sim.cInit i) +
                    ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩))))) := by
              apply Cslib.Probability.PMF.bind_congr_on_support
              exact fun di hdi ↦ congrArg PMF.pure (hconst di hdi)
            _ = _ := PMF.bind_const _ _
        · rw [show (fun ri : G ↦ if ∀ m : Fin (relays i), ⟨i, m⟩ ∈ sim.relayed then
              some (vec i + ((cLast - sim.cInit i) +
                ∑ m : Fin (relays i), (sim.cIn ⟨i, m⟩ - sim.cOut ⟨i, m⟩)))
              else some (vec i + ri)) = fun ri : G ↦ some (vec i + ri) from
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hall]
          push Not at hall
          obtain ⟨m₀, hm₀⟩ := hall
          have hlhs_u :
              (Cslib.Probability.PMF.uniformOfFintype G).map (fun ri ↦ some (vec i + ri)) =
                (Cslib.Probability.PMF.uniformOfFintype G).map some := by
            calc
              (Cslib.Probability.PMF.uniformOfFintype G).map (fun ri ↦ some (vec i + ri))
                  = ((Cslib.Probability.PMF.uniformOfFintype G).map (Equiv.addLeft (vec i))).map
                      some := by rw [PMF.map_comp]; rfl
              _ = (Cslib.Probability.PMF.uniformOfFintype G).map some := by
                rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv]
          have hrhs_u :
              (Cslib.Probability.PMF.pi fun k : Fin (relays i + 1) ↦
                  edgeDiffPMF vec sim ⟨i, k⟩).map
                (fun di ↦ some (cLast - (di 0 + ∑ m : Fin (relays i), di m.succ))) =
                (Cslib.Probability.PMF.uniformOfFintype G).map some := by
            rw [← bobDecrypt_path_incomplete_uniform vec sim i hc m₀ hm₀ cLast, PMF.map_comp]
            rfl
          rw [hlhs_u, hrhs_u]
  have hpair := congrArg (PMF.map fun S' ↦ (S', cst.corrupted)) hfirst
  simp only [PMF.map_comp, Function.comp_def] at hpair
  rw [simRelate, PMF.map_comp]
  change _ = (Cslib.Probability.PMF.pi (edgeDiffPMF vec sim)).map
      fun d ↦ (bobDecrypt (keyFromDiff d) cFinal, sim.corrupted)
  rw [← hinv.1]
  exact hpair

/-- **Game Hop 2 for Integrity (`eq:int-hop2`, `main.tex:1735`)**:
game `G₂` (`forgeRelayGameUniform`) has the exact same distribution as `Shift-Robust-SSS` played
by `integrityReduction adv`. -/
theorem forgeRelayGameUniform_eq_shiftRobustSSS (sss : SecretSharingScheme n S G)
    (adv : ClassicalForgeRelayAdv relays S G) :
    forgeRelayGameUniform sss adv = shiftRobustSSSGame sss (integrityReduction adv) := by
  classical
  have hinner (s : S) (stA : adv.StateA) (vec : Fin n → G) :
      ((Cslib.Probability.PMF.uniformOfFintype (EdgeIdx relays → G)).bind fun q ↦
          ((OracleComp.interpret
              (OracleComp.sumHandler (fun p ↦ StateT.lift (pmfHandler p)) (relayOracle q))
              (adv.forge stA (aliceEncrypt vec q))).run (RelayState.empty relays)).map
            fun ⟨cFinal, st⟩ ↦ forgeWinCond sss s (bobDecrypt q cFinal) st.corrupted) =
      (runCorruptSSS vec ((integrityReduction adv).forge stA) (CorruptState.empty n G)).map
        fun ⟨a, st⟩ ↦
          forgeWinCond sss s (applyShiftVector st.corrupted vec a) st.corrupted := by
    let pred : (Fin n → Option G) × Finset (Fin n) → Bool := fun ⟨S', T⟩ ↦
      forgeWinCond sss s S' T
    have hrun :
        runCorruptSSS vec ((integrityReduction adv).forge stA) (CorruptState.empty n G) =
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).bind fun cInit ↦
            ((OracleComp.interpret (composedSimOracle vec) (adv.forge stA cInit)).run
              (SimState.init cInit, CorruptState.empty n G)).bind fun ⟨cFinal, sim, cst⟩ ↦
                (Cslib.Probability.PMF.uniformOfFintype (Fin n → G)).map fun r ↦
                  (translatePathShift cFinal sim r, cst) := by
      rw [runCorruptSSS_eq_interpret]
      dsimp only [integrityReduction]
      simp only [OracleComp.run_interpret_bind, run_interpret_sampleUniform,
        Cslib.Probability.PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
      congr 1; funext cInit
      rw [OracleComp.run_interpret_run_interpret]
      simp only [Functor.map, OracleComp.run_interpret_pure,
        Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rfl
    have hjoint := congrArg
      (PMF.map fun ⟨cFinal, rst, q⟩ ↦ pred (bobDecrypt q cFinal, rst.corrupted))
      (sim_relay_joint_eq_real vec (adv.forge stA))
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hjoint
    rw [hrun]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [← hjoint]
    congr 1; funext cInit
    apply Cslib.Probability.PMF.bind_congr_on_support
    rintro ⟨cFinal, sim, cst⟩ hmem
    have hinv : SimInvariant vec (sim, cst) :=
      OracleComp.run_interpret_invariant (composedSimOracle vec) (SimInvariant vec)
        (composedSimOracle_preserve vec) (adv.forge stA cInit)
        (SimState.init cInit, CorruptState.empty n G) (simInvariant_init relays vec cInit)
        cFinal (sim, cst) hmem
    have htr := congrArg (PMF.map pred) (translateShift_dist_eq_bobDecrypt vec cFinal sim cst hinv)
    simp only [PMF.map_comp, Function.comp_def] at htr
    exact htr.symm
  rw [forgeRelayGameUniform_eq_bind, shiftRobustSSSGame_eq_bind]
  congr 1; funext x; rcases x with ⟨s, stA⟩; dsimp only; congr 1; funext vec; exact hinner s stA vec

end IntegrityHop2

end Papers.arxiv_2602_00069
