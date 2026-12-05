module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event

/-!
# Multi-Channel Lazy Random-Oracle Infrastructure for VA-DAR

This module provides the lazy random-oracle operational semantics and game-playing lemmas for
VA-DAR's two-stage KDF pipeline (`arXiv:2603.02690`, Section 5, Eqs. `eq:klookup`, `eq:kidx`,
`eq:kreg`), supporting arbitrary additional protocol channels (`ExtraOp`) alongside the lazy
`Argon2id` (`Sum.inl false`) and `HKDF` (`Sum.inl true`) oracles.

## Main definitions

- `Papers.arxiv_2603_02690.KdfCache`, `kdfHandler`, `runKdf`: multi-channel stateful handler
  and runner combining lazy `Argon2id` and `HKDF` random oracles with an extra protocol channel.
- `Papers.arxiv_2603_02690.chanProgHandler`, `chanCleanHandler`: coupled programmed vs. clean
  channel handlers tracking a sticky bad flag for `IdenticalUntilBad` hops.

## Main results

- `Papers.arxiv_2603_02690.eval_runKdf_congr_argonLookup`: lookup-equivalent `Argon2id` caches
  induce identical output and secondary-state marginals.
- `Papers.arxiv_2603_02690.eval_bind_sample_argon_cons_eq`: lazy single-entry pre-sampling
  invariance for infinite `List Bool`-keyed random oracles.
- `Papers.arxiv_2603_02690.cache_length_le_of_isQueryBounded`: a `Q`-query program inserts at
  most `Q` entries into each KDF cache.
- `Papers.arxiv_2603_02690.chanProg_identicalUntilBad`, `chanProg_map_eq_runKdf`,
  `chanClean_eq_runKdf_map`, `advantage_runKdf_hkdf_program_le`: unified identical-until-bad
  bounds for programming either KDF channel.
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Multi-channel lazy KDF handler -/

/-- Association-list cache for a bit-string-indexed lazy random oracle. -/
abbrev KdfCache := List (List Bool × List Bool)

/-- Stateful handler over channels `Bool ⊕ ExtraOp`:
- `Sum.inl false`: lazy `Argon2id` random oracle outputting `n`-bit words,
- `Sum.inl true`: lazy `HKDF` random oracle outputting `n`-bit words,
- `Sum.inr e`: protocol-specific extra oracle channel handled by `extra`. -/
@[expose] noncomputable def kdfHandler {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (req : (Bool ⊕ ExtraOp) × List Bool) :
    StateT (KdfCache × KdfCache × ExtraState) ProbComp (List Bool) :=
  fun ⟨cA, cH, e⟩ =>
    match req.1 with
    | .inl false => do
        let (v, cA') ← memoize (fun _ => BitString.sampleList n) req.2 cA
        return (v, cA', cH, e)
    | .inl true => do
        let (v, cH') ← memoize (fun _ => BitString.sampleList n) req.2 cH
        return (v, cA, cH', e)
    | .inr op => do
        let (v, e') ← extra (op, req.2) e
        return (v, cA, cH, e')

/-- Action of `kdfHandler` on an `Argon2id` (`Sum.inl false`) query. -/
theorem kdfHandler_argon {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (arg : List Bool) (cA cH : KdfCache) (e : ExtraState) :
    kdfHandler n extra (.inl false, arg) (cA, cH, e) = do
      let (v, cA') ← memoize (fun _ => BitString.sampleList n) arg cA
      return (v, cA', cH, e) := rfl

/-- Action of `kdfHandler` on an `HKDF` (`Sum.inl true`) query. -/
theorem kdfHandler_hkdf {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (arg : List Bool) (cA cH : KdfCache) (e : ExtraState) :
    kdfHandler n extra (.inl true, arg) (cA, cH, e) = do
      let (v, cH') ← memoize (fun _ => BitString.sampleList n) arg cH
      return (v, cA, cH', e) := rfl

/-- Action of `kdfHandler` on an extra-channel (`Sum.inr op`) query. -/
theorem kdfHandler_extra {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (op : ExtraOp) (arg : List Bool) (cA cH : KdfCache) (e : ExtraState) :
    kdfHandler n extra (.inr op, arg) (cA, cH, e) = do
      let (v, e') ← extra (op, arg) e
      return (v, cA, cH, e') := rfl

/-- Evaluating `kdfHandler` on a KDF channel `(.inl kdfCh, arg)` updates only the selected cache. -/
theorem eval_kdfHandler_inl {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (kdfCh : Bool) (arg : List Bool) (cA cH : KdfCache) (e : ExtraState) :
    ProbComp.eval (kdfHandler n extra (.inl kdfCh, arg) (cA, cH, e)) =
      (ProbComp.eval (memoize (fun _ => BitString.sampleList n) arg
        (if kdfCh then cH else cA))).map
        (fun r => (r.1, if kdfCh then cA else r.2, if kdfCh then r.2 else cH, e)) := by
  cases kdfCh <;> simp [kdfHandler, PMF.map]

/-- Evaluating `kdfHandler` on an extra channel `(.inr op, arg)` delegates to `extra`. -/
theorem eval_kdfHandler_extra {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (op : ExtraOp) (arg : List Bool) (cA cH : KdfCache) (e : ExtraState) :
    ProbComp.eval (kdfHandler n extra (.inr op, arg) (cA, cH, e)) =
      (ProbComp.eval (extra (op, arg) e)).map (fun r => (r.1, cA, cH, r.2)) := by
  simp [kdfHandler, PMF.map]

/-- Execute a `WordOracleComp (Bool ⊕ ExtraOp)` program against `kdfHandler n extra`
from initial caches `(cA, cH)` and initial extra state `e0`. -/
@[expose] noncomputable def runKdf {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (cA cH : KdfCache) (e0 : ExtraState) :
    ProbComp (α × (KdfCache × KdfCache × ExtraState)) :=
  (prog.runState (kdfHandler n extra)).run (cA, cH, e0)

/-- `runKdf` runs `prog.runState (kdfHandler n extra)` from `(cA, cH, e0)`. -/
theorem runKdf_eq {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (cA cH : KdfCache) (e0 : ExtraState) :
    runKdf n extra prog cA cH e0 = (prog.runState (kdfHandler n extra)).run (cA, cH, e0) := rfl

private theorem run_interpret_sumHandler_inl {Op S α : Type}
    (h : Op × List Bool → StateT S PMF (List Bool))
    (k : ℕ) (cont : Fin (k + 1) → WordOracleComp Op α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h)
      (PFunctor.FreeM.bind (OracleComp.query (.inl k)) cont)).run s =
    (ProbComp.unifOracle k).bind fun x =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h)
        (cont x)).run s := by
  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]

private noncomputable def kdfHandlerPMF {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (req : (Bool ⊕ ExtraOp) × List Bool) :
    StateT (KdfCache × KdfCache × ExtraState) PMF (List Bool) :=
  fun s => ProbComp.eval (kdfHandler n extra req s)

private theorem eval_runKdf_eq_interpret {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (cA cH : KdfCache) (e0 : ExtraState) :
    ProbComp.eval (runKdf n extra prog cA cH e0) =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (kdfHandlerPMF n extra)) prog).run (cA, cH, e0) := by
  rw [runKdf, ProbOracleComp.eval_runState, ProbOracleComp.runWith_eq_run_interpret]
  rfl

/-! ### Association-list lookup helpers -/

/-- If `l.lookup q = some v`, then `(q, v) ∈ l`. -/
theorem mem_of_lookup_eq_some {l : KdfCache} {q v : List Bool} (h : l.lookup q = some v) :
    (q, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
      simp only [List.lookup] at h
      cases hq : (q == p.1)
      · rw [hq] at h; exact List.mem_cons_of_mem p (ih h)
      · rw [hq] at h
        have h1 : q = p.1 := eq_of_beq hq
        injection h with h2
        rcases p with ⟨k, w⟩
        subst h1; subst h2
        exact List.mem_cons_self

/-- Appending on the right preserves `lookup` when the left prefix misses `q`. -/
theorem lookup_append_of_none {l₁ l₂ : KdfCache} {q : List Bool}
    (h : l₁.lookup q = none) : (l₁ ++ l₂).lookup q = l₂.lookup q := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.lookup, List.cons_append] at h ⊢
      cases hx : q == p.1
      · simp only [hx] at h; exact ih h
      · simp [hx] at h

/-- Appending on the right preserves `lookup` when the left prefix already hits `q`. -/
theorem lookup_append_of_some {l₁ l₂ : KdfCache} {q v : List Bool}
    (h : l₁.lookup q = some v) : (l₁ ++ l₂).lookup q = some v := by
  induction l₁ with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
      simp only [List.lookup, List.cons_append] at h ⊢
      cases hx : q == p.1
      · simp only [hx] at h; exact ih h
      · simp only [hx] at h; exact h

private theorem lookup_cons_congr {c₁ c₂ : KdfCache}
    (h : ∀ q, c₁.lookup q = c₂.lookup q) (q v : List Bool) :
    ∀ x, ((q, v) :: c₁).lookup x = ((q, v) :: c₂).lookup x := by
  intro x
  simp only [List.lookup]
  cases x == q
  · exact h x
  · rfl

private theorem lookup_swap_cons (c : KdfCache) {q₁ q₂ : List Bool} (hne : q₁ ≠ q₂)
    (v₁ v₂ : List Bool) :
    ∀ x, ((q₁, v₁) :: (q₂, v₂) :: c).lookup x = ((q₂, v₂) :: (q₁, v₁) :: c).lookup x := by
  intro x
  simp only [List.lookup]
  by_cases h1 : x == q₁
  · have hx : x = q₁ := eq_of_beq h1
    subst hx
    simp [beq_false_of_ne hne]
  · simp [h1]

/-! ### Lookup-equivalence and lazy single-entry pre-sampling invariance -/

/-- Two `Argon2id` caches with identical `lookup` behavior induce identical marginal
distributions on `(output, cH, extraState)`. -/
theorem eval_runKdf_congr_argonLookup {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) {cA₁ cA₂ : KdfCache}
    (hlook : ∀ q, cA₁.lookup q = cA₂.lookup q) (cH : KdfCache) (e0 : ExtraState) :
    (ProbComp.eval (runKdf n extra prog cA₁ cH e0)).map (fun r => (r.1, r.2.2)) =
      (ProbComp.eval (runKdf n extra prog cA₂ cH e0)).map (fun r => (r.1, r.2.2)) := by
  rw [eval_runKdf_eq_interpret, eval_runKdf_eq_interpret]
  induction prog using OracleComp.induction generalizing cA₁ cA₂ cH e0 with
  | pure a => simp
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          rw [run_interpret_sumHandler_inl, run_interpret_sumHandler_inl,
            PMF.map_bind, PMF.map_bind]
          exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x hlook cH e0
      | inr req =>
          rcases req with ⟨op, arg⟩
          cases op with
          | inl ch =>
              cases ch with
              | false =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                    kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                    BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                  cases hc : cA₁.lookup arg with
                  | some v =>
                      have hc2 : cA₂.lookup arg = some v := (hlook arg).symm.trans hc
                      simp only [memoize_of_some _ _ _ _ hc, memoize_of_some _ _ _ _ hc2,
                        Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
                      exact ih v hlook cH e0
                  | none =>
                      have hc2 : cA₂.lookup arg = none := (hlook arg).symm.trans hc
                      simp only [memoize_of_none _ _ _ hc, memoize_of_none _ _ _ hc2,
                        Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                        PMF.bind_bind, PMF.pure_bind]
                      exact PMF.bind_congr_on_support _ _ _ fun v _ =>
                        ih v (lookup_cons_congr hlook arg v) cH e0
              | true =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                    kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                    BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                  exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 hlook r.2 e0
          | inr eop =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
              exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 hlook cH r.2

/-- **Lazy single-entry pre-sampling invariance**: pre-sampling a fresh uniform `n`-bit value
`v₀` for an uncached key `q₀` in the `Argon2id` cache yields the exact same marginal
distribution on `(output, cH, extraState)` as starting without `(q₀, v₀)`. -/
theorem eval_bind_sample_argon_cons_eq {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (q₀ : List Bool) {cA : KdfCache}
    (hnone : cA.lookup q₀ = none) (cH : KdfCache) (e0 : ExtraState) :
    (BitString.uniformList n).bind (fun v₀ =>
      (ProbComp.eval (runKdf n extra prog ((q₀, v₀) :: cA) cH e0)).map (fun r => (r.1, r.2.2))) =
    (ProbComp.eval (runKdf n extra prog cA cH e0)).map (fun r => (r.1, r.2.2)) := by
  simp_rw [eval_runKdf_eq_interpret]
  induction prog using OracleComp.induction generalizing cA cH e0 with
  | pure a =>
      simp [PMF.bind_const]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          conv_lhs => arg 2; ext v₀; rw [run_interpret_sumHandler_inl, PMF.map_bind]
          rw [run_interpret_sumHandler_inl, PMF.map_bind, PMF.bind_comm]
          exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x hnone cH e0
      | inr req =>
          rcases req with ⟨op, arg⟩
          cases op with
          | inl ch =>
              cases ch with
              | false =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                    kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                    BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                  by_cases harg : arg = q₀
                  · subst harg
                    have hlook_cons : ∀ v₀, ((arg, v₀) :: cA).lookup arg = some v₀ := fun v₀ => by
                      simp [List.lookup]
                    simp only [memoize_of_none _ _ _ hnone, Probability.PMF.monad_bind_eq_bind,
                      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
                    refine PMF.bind_congr_on_support _ _ _ fun v₀ _ => ?_
                    simp [memoize_of_some _ _ _ _ (hlook_cons v₀)]
                  · have hlook_cons : ∀ v₀, ((q₀, v₀) :: cA).lookup arg = cA.lookup arg :=
                      fun v₀ => by simp [List.lookup, beq_false_of_ne harg]
                    cases hc : cA.lookup arg with
                    | some v =>
                        have hcons_some : ∀ v₀, ((q₀, v₀) :: cA).lookup arg = some v := fun v₀ =>
                          (hlook_cons v₀).trans hc
                        simp only [memoize_of_some _ _ _ _ hc, Probability.PMF.monad_pure_eq_pure,
                          PMF.pure_bind]
                        have hstep : (BitString.uniformList n).bind (fun v₀ =>
                            (memoize (fun _ => BitString.uniformList n) arg ((q₀, v₀) :: cA)).bind
                              fun x => ((OracleComp.interpret (OracleComp.sumHandler
                                (fun k => StateT.lift (ProbComp.unifOracle k))
                                (kdfHandlerPMF n extra)) (cont x.1)).run (x.2, cH, e0)).map
                                (fun r => (r.1, r.2.2))) =
                            (BitString.uniformList n).bind (fun v₀ =>
                              ((OracleComp.interpret (OracleComp.sumHandler
                                (fun k => StateT.lift (ProbComp.unifOracle k))
                                (kdfHandlerPMF n extra)) (cont v)).run
                                  (((q₀, v₀) :: cA), cH, e0)).map (fun r => (r.1, r.2.2))) :=
                          PMF.bind_congr_on_support _ _ _ fun v₀ _ => by
                            simp [memoize_of_some _ _ _ _ (hcons_some v₀)]
                        rw [hstep]
                        exact ih v hnone cH e0
                    | none =>
                        have hcons_none : ∀ v₀, ((q₀, v₀) :: cA).lookup arg = none := fun v₀ =>
                          (hlook_cons v₀).trans hc
                        simp only [memoize_of_none _ _ _ hc, Probability.PMF.monad_bind_eq_bind,
                          Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
                        have hstep : (BitString.uniformList n).bind (fun v₀ =>
                            (memoize (fun _ => BitString.uniformList n) arg ((q₀, v₀) :: cA)).bind
                              fun x => ((OracleComp.interpret (OracleComp.sumHandler
                                (fun k => StateT.lift (ProbComp.unifOracle k))
                                (kdfHandlerPMF n extra)) (cont x.1)).run (x.2, cH, e0)).map
                                (fun r => (r.1, r.2.2))) =
                            (BitString.uniformList n).bind (fun v₀ =>
                              (BitString.uniformList n).bind fun v =>
                                ((OracleComp.interpret (OracleComp.sumHandler
                                  (fun k => StateT.lift (ProbComp.unifOracle k))
                                  (kdfHandlerPMF n extra)) (cont v)).run
                                    (((q₀, v₀) :: (arg, v) :: cA), cH, e0)).map
                                  (fun r => (r.1, r.2.2))) := by
                          refine PMF.bind_congr_on_support _ _ _ fun v₀ _ => ?_
                          simp only [memoize_of_none _ _ _ (hcons_none v₀),
                            Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                            PMF.bind_bind, PMF.pure_bind]
                          refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
                          have hcong := eval_runKdf_congr_argonLookup n extra (cont v)
                            (lookup_swap_cons cA harg v v₀) cH e0
                          simpa only [eval_runKdf_eq_interpret] using hcong
                        rw [hstep, PMF.bind_comm]
                        refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
                        have hnone' : ((arg, v) :: cA).lookup q₀ = none := by
                          simp [List.lookup, beq_false_of_ne (Ne.symm harg), hnone]
                        exact ih v hnone' cH e0
              | true =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                    kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                    BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                    PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                  rw [PMF.bind_comm]
                  exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 hnone r.2 e0
          | inr eop =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, kdfHandlerPMF,
                kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
              rw [PMF.bind_comm]
              exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 hnone cH r.2

/-! ### Cache-size bounds from `IsQueryBounded` -/

private theorem memoize_step_length_le (n : ℕ) (arg : List Bool) (cache : KdfCache)
    {z : List Bool × KdfCache}
    (hz : z ∈ (memoize (fun _ => BitString.uniformList n) arg cache).support) :
    z.2.length ≤ cache.length + 1 := by
  cases hc : cache.lookup arg with
  | some val =>
      rw [memoize_of_some _ _ _ _ hc, Probability.PMF.monad_pure_eq_pure,
        PMF.mem_support_pure_iff] at hz
      subst hz; exact Nat.le_succ _
  | none =>
      rw [memoize_of_none _ _ _ hc, Probability.PMF.monad_bind_eq_bind,
        PMF.mem_support_bind_iff] at hz
      obtain ⟨val, _, hz'⟩ := hz
      rw [Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hz'
      subst hz'; simp

/-- Starting from caches `(cA, cH)`, a `Q`-query program inserts at most `Q` entries into
each of the `Argon2id` and `HKDF` caches. -/
theorem cache_length_le_of_isQueryBounded {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    {prog : WordOracleComp (Bool ⊕ ExtraOp) α} {Q : ℕ} (hq : prog.IsQueryBounded Q)
    (cA cH : KdfCache) (e0 : ExtraState) :
    ∀ r ∈ (ProbComp.eval (runKdf n extra prog cA cH e0)).support,
      r.2.1.length ≤ cA.length + Q ∧ r.2.2.1.length ≤ cH.length + Q := by
  have hA := ProbOracleComp.measure_runState_le (cost := fun _ => 1) hq
    (kdfHandler n extra) (fun s => s.1.length) (by
      intro req ⟨ca, ch, e⟩ z hz
      rcases req with ⟨op, arg⟩
      cases op with
      | inl chFlag =>
          cases chFlag with
          | false =>
              simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                ProbComp.eval_memoize, BitString.eval_sampleList,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              exact memoize_step_length_le n arg ca hw
          | true =>
              simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
              obtain ⟨_, _, rfl⟩ := hz
              exact Nat.le_succ _
      | inr eop =>
          simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨_, _, rfl⟩ := hz
          exact Nat.le_succ _) (cA, cH, e0)
  have hH := ProbOracleComp.measure_runState_le (cost := fun _ => 1) hq
    (kdfHandler n extra) (fun s => s.2.1.length) (by
      intro req ⟨ca, ch, e⟩ z hz
      rcases req with ⟨op, arg⟩
      cases op with
      | inl chFlag =>
          cases chFlag with
          | false =>
              simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
              obtain ⟨_, _, rfl⟩ := hz
              exact Nat.le_succ _
          | true =>
              simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                ProbComp.eval_memoize, BitString.eval_sampleList,
                PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              exact memoize_step_length_le n arg ch hw
      | inr eop =>
          simp only [StateT.run, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
          obtain ⟨_, _, rfl⟩ := hz
          exact Nat.le_succ _) (cA, cH, e0)
  exact fun r hr => ⟨hA r hr, hH r hr⟩

/-! ### Unified Identical-Until-Bad for programming either KDF channel (`false` or `true`) -/

/-- Select the `Argon2id` (`false`) or `HKDF` (`true`) cache from a pair `(cA, cH)`. -/
@[expose] def getChan (ch : Bool) (cA cH : KdfCache) : KdfCache :=
  if ch then cH else cA

@[simp] theorem getChan_false (cA cH : KdfCache) : getChan false cA cH = cA := rfl
@[simp] theorem getChan_true (cA cH : KdfCache) : getChan true cA cH = cH := rfl

/-- Update the `Argon2id` (`false`) or `HKDF` (`true`) cache in a pair `(cA, cH)`. -/
@[expose] def setChan (ch : Bool) (cA cH cNew : KdfCache) : KdfCache × KdfCache :=
  if ch then (cA, cNew) else (cNew, cH)

@[simp] theorem setChan_false (cA cH cNew : KdfCache) :
    setChan false cA cH cNew = (cNew, cH) := rfl
@[simp] theorem setChan_true (cA cH cNew : KdfCache) :
    setChan true cA cH cNew = (cA, cNew) := rfl

/-- Programmed-channel handler answering `targetCh` queries from `targets` (setting the sticky
`bad` bit on hit) and delegating misses and all other channels to lazy sampling / `extra`. -/
@[expose] noncomputable def chanProgHandler {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (req : (Bool ⊕ ExtraOp) × List Bool) :
    StateT (KdfCache × KdfCache × ExtraState × Bool) PMF (List Bool) :=
  fun ⟨cA, cH, e, bad⟩ =>
    match req.1 with
    | .inl ch =>
        if ch = targetCh then
          match targets.lookup req.2 with
          | some v => PMF.pure (v, cA, cH, e, true)
          | none =>
              (memoize (fun _ => BitString.uniformList n) req.2 (getChan ch cA cH)).map fun r =>
                let p := setChan ch cA cH r.2
                (r.1, p.1, p.2, e, bad)
        else
          (memoize (fun _ => BitString.uniformList n) req.2 (getChan ch cA cH)).map fun r =>
            let p := setChan ch cA cH r.2
            (r.1, p.1, p.2, e, bad)
    | .inr op =>
        (ProbComp.eval (extra (op, req.2) e)).map fun r => (r.1, cA, cH, r.2, bad)

/-- Action of `chanProgHandler` on a KDF channel query `(.inl ch, arg)`. -/
theorem chanProgHandler_inl {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (ch : Bool) (arg : List Bool)
    (cA cH : KdfCache) (e : ExtraState) (bad : Bool) :
    chanProgHandler n extra targetCh targets (.inl ch, arg) (cA, cH, e, bad) =
      if ch = targetCh then
        match targets.lookup arg with
        | some v => PMF.pure (v, cA, cH, e, true)
        | none =>
            (memoize (fun _ => BitString.uniformList n) arg (getChan ch cA cH)).map fun r =>
              let p := setChan ch cA cH r.2
              (r.1, p.1, p.2, e, bad)
      else
        (memoize (fun _ => BitString.uniformList n) arg (getChan ch cA cH)).map fun r =>
          let p := setChan ch cA cH r.2
          (r.1, p.1, p.2, e, bad) := rfl

/-- Action of `chanProgHandler` on an extra-channel query `(.inr op, arg)`. -/
theorem chanProgHandler_inr {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (op : ExtraOp) (arg : List Bool)
    (cA cH : KdfCache) (e : ExtraState) (bad : Bool) :
    chanProgHandler n extra targetCh targets (.inr op, arg) (cA, cH, e, bad) =
      (ProbComp.eval (extra (op, arg) e)).map fun r => (r.1, cA, cH, r.2, bad) := rfl

/-- Clean-channel handler matching `kdfHandler` while setting the same sticky `bad` bit
whenever channel `targetCh` receives a query in `targets`. -/
@[expose] noncomputable def chanCleanHandler {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (req : (Bool ⊕ ExtraOp) × List Bool) :
    StateT (KdfCache × KdfCache × ExtraState × Bool) PMF (List Bool) :=
  fun ⟨cA, cH, e, bad⟩ =>
    match req.1 with
    | .inl ch =>
        (memoize (fun _ => BitString.uniformList n) req.2 (getChan ch cA cH)).map fun r =>
          let p := setChan ch cA cH r.2
          let bad' := if ch = targetCh then bad || (targets.lookup req.2).isSome else bad
          (r.1, p.1, p.2, e, bad')
    | .inr op =>
        (ProbComp.eval (extra (op, req.2) e)).map fun r => (r.1, cA, cH, r.2, bad)

/-- `chanProgHandler` and `chanCleanHandler` are identical until the sticky `bad` flag is set. -/
theorem chanProg_identicalUntilBad {ExtraOp ExtraState : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (chanProgHandler n extra targetCh targets))
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (chanCleanHandler n extra targetCh targets))
      (fun s => s.2.2.2 = true) where
  agree q s hs a s' hs' := by
    rcases s with ⟨cA, cH, e, bad⟩
    rcases s' with ⟨cA', cH', e', bad'⟩
    have hbad : bad = false := Bool.eq_false_iff.mpr hs
    have hbad' : bad' = false := Bool.eq_false_iff.mpr hs'
    subst hbad; subst hbad'
    cases q with
    | inl k => rfl
    | inr req =>
        rcases req with ⟨op, arg⟩
        cases op with
        | inl ch =>
            simp only [OracleComp.sumHandler, chanProgHandler, chanCleanHandler]
            by_cases hch : ch = targetCh
            · subst hch
              simp only [↓reduceIte]
              cases ht : targets.lookup arg with
              | none => simp
              | some v =>
                  have hl : PMF.pure (v, cA, cH, e, true) (a, cA', cH', e', false) = 0 := by
                    rw [PMF.pure_apply]; simp
                  have hr : ((memoize (fun _ => BitString.uniformList n) arg
                      (getChan ch cA cH)).map fun r =>
                        let p := setChan ch cA cH r.2
                        (r.1, p.1, p.2, e, false || (some v).isSome))
                      (a, cA', cH', e', false) = 0 := by
                    rw [PMF.apply_eq_zero_iff]
                    intro hmem
                    rw [PMF.mem_support_map_iff] at hmem
                    obtain ⟨_, _, heq⟩ := hmem
                    simp at heq
                  rw [hl, hr]
            · simp [hch]
        | inr eop => rfl
  absorb_first q s hs x hx := by
    rcases s with ⟨cA, cH, e, bad⟩
    have hbad : bad = true := hs; subst hbad
    cases q with
    | inl k =>
        simp only [OracleComp.sumHandler, StateT.lift, Probability.PMF.monad_bind_eq_bind,
          Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx; rfl
    | inr req =>
        rcases req with ⟨op, arg⟩
        cases op with
        | inl ch =>
            simp only [OracleComp.sumHandler, chanProgHandler] at hx
            by_cases hch : ch = targetCh
            · simp only [hch, ↓reduceIte] at hx
              cases ht : targets.lookup arg with
              | some v =>
                  rw [ht] at hx
                  rw [PMF.mem_support_pure_iff] at hx; subst hx; rfl
              | none =>
                  rw [ht] at hx
                  rw [PMF.mem_support_map_iff] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
            · simp only [hch, ↓reduceIte] at hx
              rw [PMF.mem_support_map_iff] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
        | inr eop =>
            simp only [OracleComp.sumHandler, chanProgHandler, PMF.mem_support_map_iff] at hx
            obtain ⟨_, _, rfl⟩ := hx; rfl
  absorb_second q s hs x hx := by
    rcases s with ⟨cA, cH, e, bad⟩
    have hbad : bad = true := hs; subst hbad
    cases q with
    | inl k =>
        simp only [OracleComp.sumHandler, StateT.lift, Probability.PMF.monad_bind_eq_bind,
          Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx; rfl
    | inr req =>
        rcases req with ⟨op, arg⟩
        cases op with
        | inl ch =>
            simp only [OracleComp.sumHandler, chanCleanHandler, PMF.mem_support_map_iff] at hx
            obtain ⟨_, _, rfl⟩ := hx
            split_ifs <;> simp
        | inr eop =>
            simp only [OracleComp.sumHandler, chanCleanHandler, PMF.mem_support_map_iff] at hx
            obtain ⟨_, _, rfl⟩ := hx; rfl

/-- Projecting away the programmed channel and bad flag from `chanProgHandler` matches
`runKdf` with `targets` appended to the target channel's initial cache. -/
theorem chanProg_map_eq_runKdf {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (prog : WordOracleComp (Bool ⊕ ExtraOp) α)
    (cA cH : KdfCache) (e0 : ExtraState) (b : Bool)
    (hdisj : ∀ q, (targets.lookup q).isSome = true → (getChan targetCh cA cH).lookup q = none) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanProgHandler n extra targetCh targets))
        prog).run (cA, cH, e0, b)).map
        (fun r => (r.1, getChan (!targetCh) r.2.1 r.2.2.1, r.2.2.2.1)) =
    let cInit := setChan targetCh cA cH (getChan targetCh cA cH ++ targets)
    (ProbComp.eval (runKdf n extra prog cInit.1 cInit.2 e0)).map
      (fun r => (r.1, getChan (!targetCh) r.2.1 r.2.2.1, r.2.2.2)) := by
  dsimp only
  rw [eval_runKdf_eq_interpret]
  induction prog using OracleComp.induction generalizing cA cH e0 b with
  | pure a =>
      cases targetCh <;> simp [getChan, setChan]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          rw [run_interpret_sumHandler_inl, run_interpret_sumHandler_inl,
            PMF.map_bind, PMF.map_bind]
          exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x cA cH e0 b hdisj
      | inr req =>
          rcases req with ⟨op, arg⟩
          cases op with
          | inl ch =>
              cases targetCh <;> cases ch
              · -- targetCh = false, ch = false
                simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                  OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler,
                  kdfHandlerPMF, kdfHandler, getChan, setChan, Bool.not_false, Bool.false_eq_true,
                  ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                  BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                  PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                cases ht : targets.lookup arg with
                | some v =>
                    have hcA : cA.lookup arg = none := hdisj arg (by simp [ht])
                    have happ : (cA ++ targets).lookup arg = some v := by
                      rw [lookup_append_of_none hcA, ht]
                    simp only [memoize_of_some _ _ _ _ happ, Probability.PMF.monad_pure_eq_pure,
                      PMF.pure_bind]
                    simpa only [getChan, setChan, Bool.not_false, Bool.false_eq_true,
                      ↓reduceIte] using ih v cA cH e0 true hdisj
                | none =>
                    cases hc : cA.lookup arg with
                    | some v =>
                        have happ := lookup_append_of_some (l₂ := targets) hc
                        simp only [memoize_of_some _ _ _ _ hc, memoize_of_some _ _ _ _ happ,
                          Probability.PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
                          Function.comp_def]
                        simpa only [getChan, setChan, Bool.not_false, Bool.false_eq_true,
                          ↓reduceIte] using ih v cA cH e0 b hdisj
                    | none =>
                        have happ : (cA ++ targets).lookup arg = none := by
                          rw [lookup_append_of_none hc, ht]
                        simp only [memoize_of_none _ _ _ hc, memoize_of_none _ _ _ happ,
                          Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                          PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                        refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
                        have hdisj' : ∀ q', (targets.lookup q').isSome = true →
                            ((arg, v) :: cA).lookup q' = none := by
                          intro q' hq'
                          have hne : q' ≠ arg := fun h => by subst h; simp [ht] at hq'
                          have hprev : cA.lookup q' = none := hdisj q' hq'
                          simp [List.lookup, beq_false_of_ne hne, hprev]
                        simpa only [getChan, setChan, Bool.not_false, Bool.false_eq_true,
                          ↓reduceIte, List.cons_append] using ih v ((arg, v) :: cA) cH e0 b hdisj'
              · -- targetCh = false, ch = true
                simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                  OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler,
                  kdfHandlerPMF, kdfHandler, getChan, setChan, Bool.not_false, Bool.true_eq_false,
                  Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbComp.eval_memoize, BitString.eval_sampleList,
                  Probability.PMF.monad_bind_eq_bind,
                  PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
                simpa only [getChan, setChan, Bool.not_false, Bool.false_eq_true,
                  ↓reduceIte] using ih r.1 cA r.2 e0 b hdisj
              · -- targetCh = true, ch = false
                simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                  OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler,
                  kdfHandlerPMF, kdfHandler, getChan, setChan, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                  BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                  PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
                simpa only [getChan, setChan, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte] using ih r.1 r.2 cH e0 b hdisj
              · -- targetCh = true, ch = true
                simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                  OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler,
                  kdfHandlerPMF, kdfHandler, getChan, setChan, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                  BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                  PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
                cases ht : targets.lookup arg with
                | some v =>
                    have hcH : cH.lookup arg = none := hdisj arg (by simp [ht])
                    have happ : (cH ++ targets).lookup arg = some v := by
                      rw [lookup_append_of_none hcH, ht]
                    simp only [memoize_of_some _ _ _ _ happ, Probability.PMF.monad_pure_eq_pure,
                      PMF.pure_bind]
                    simpa only [getChan, setChan, Bool.not_true, Bool.false_eq_true,
                      ↓reduceIte] using ih v cA cH e0 true hdisj
                | none =>
                    cases hc : cH.lookup arg with
                    | some v =>
                        have happ := lookup_append_of_some (l₂ := targets) hc
                        simp only [memoize_of_some _ _ _ _ hc, memoize_of_some _ _ _ _ happ,
                          Probability.PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
                          Function.comp_def]
                        simpa only [getChan, setChan, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte] using ih v cA cH e0 b hdisj
                    | none =>
                        have happ : (cH ++ targets).lookup arg = none := by
                          rw [lookup_append_of_none hc, ht]
                        simp only [memoize_of_none _ _ _ hc, memoize_of_none _ _ _ happ,
                          Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                          PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                        refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
                        have hdisj' : ∀ q', (targets.lookup q').isSome = true →
                            ((arg, v) :: cH).lookup q' = none := by
                          intro q' hq'
                          have hne : q' ≠ arg := fun h => by subst h; simp [ht] at hq'
                          have hprev : cH.lookup q' = none := hdisj q' hq'
                          simp [List.lookup, beq_false_of_ne hne, hprev]
                        simpa only [getChan, setChan, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte, List.cons_append] using ih v cA ((arg, v) :: cH) e0 b hdisj'
          | inr eop =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler,
                kdfHandlerPMF, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                Probability.PMF.monad_bind_eq_bind,
                PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
              exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r.1 cA cH r.2 b hdisj

/-- Projecting away the bad flag from `chanCleanHandler` equals `runKdf`, and whenever the
final bad flag is `true` (starting from `false`), the target channel's final cache contains
some key in `targets`. -/
theorem chanClean_eq_runKdf_map {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targetCh : Bool) (targets : KdfCache) (prog : WordOracleComp (Bool ⊕ ExtraOp) α)
    (cA cH : KdfCache) (e0 : ExtraState) :
    ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanCleanHandler n extra targetCh targets))
        prog).run (cA, cH, e0, false)).map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) =
      ProbComp.eval (runKdf n extra prog cA cH e0) ∧
    ∀ r ∈ ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanCleanHandler n extra targetCh targets))
        prog).run (cA, cH, e0, false)).support,
      r.2.2.2.2 = true →
        ∃ p ∈ getChan targetCh r.2.1 r.2.2.1, (targets.lookup p.1).isSome = true := by
  have hgen : ∀ (cA cH : KdfCache) (e0 : ExtraState) (b : Bool),
      ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanCleanHandler n extra targetCh targets))
          prog).run (cA, cH, e0, b)).map (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)) =
        ProbComp.eval (runKdf n extra prog cA cH e0) ∧
      ∀ r ∈ ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanCleanHandler n extra targetCh targets))
          prog).run (cA, cH, e0, b)).support,
        (b = false → r.2.2.2.2 = true →
          ∃ p ∈ getChan targetCh r.2.1 r.2.2.1, (targets.lookup p.1).isSome = true) ∧
        (∀ q, ((getChan targetCh cA cH).lookup q).isSome = true →
          ((getChan targetCh r.2.1 r.2.2.1).lookup q).isSome = true) := by
    induction prog using OracleComp.induction with
    | pure a =>
        intro cA cH e0 b
        rw [eval_runKdf_eq_interpret]
        refine ⟨by simp, fun r hr => ?_⟩
        simp only [OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
          PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨fun hb htr => by simp [hb] at htr, fun _ hq => hq⟩
    | query_bind q cont ih =>
        intro cA cH e0 b
        constructor
        · rw [eval_runKdf_eq_interpret]
          cases q with
          | inl k =>
              rw [run_interpret_sumHandler_inl, run_interpret_sumHandler_inl, PMF.map_bind]
              refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
              have h := (ih x cA cH e0 b).1
              rwa [eval_runKdf_eq_interpret] at h
          | inr req =>
              rcases req with ⟨op, arg⟩
              cases op with
              | inl ch =>
                  cases ch
                  · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                      OracleComp.run_interpret_query, OracleComp.sumHandler, chanCleanHandler,
                      kdfHandlerPMF, kdfHandler, getChan, setChan, Bool.false_eq_true, ↓reduceIte,
                      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                      BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                      PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
                    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
                    have h := (ih r.1 r.2 cH e0
                      (if false = targetCh then b || (targets.lookup arg).isSome else b)).1
                    rwa [eval_runKdf_eq_interpret] at h
                  · simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                      OracleComp.run_interpret_query, OracleComp.sumHandler, chanCleanHandler,
                      kdfHandlerPMF, kdfHandler, getChan, setChan, ↓reduceIte,
                      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize,
                      BitString.eval_sampleList, Probability.PMF.monad_bind_eq_bind,
                      PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
                    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
                    have h := (ih r.1 cA r.2 e0
                      (if true = targetCh then b || (targets.lookup arg).isSome else b)).1
                    rwa [eval_runKdf_eq_interpret] at h
              | inr eop =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, chanCleanHandler,
                    kdfHandlerPMF, kdfHandler, ProbComp.eval_bind, ProbComp.eval_pure,
                    Probability.PMF.monad_bind_eq_bind,
                    PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind]
                  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
                  have h := (ih r.1 cA cH r.2 b).1
                  rwa [eval_runKdf_eq_interpret] at h
        · intro r hr
          cases q with
          | inl k =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
                Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                PMF.bind_bind, PMF.pure_bind, PMF.mem_support_bind_iff] at hr
              obtain ⟨y, _, h2⟩ := hr
              exact (ih y cA cH e0 b).2 r h2
          | inr req =>
              rcases req with ⟨op, arg⟩
              cases op with
              | inl ch =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, chanCleanHandler,
                    Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff,
                    PMF.mem_support_map_iff] at hr
                  obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hr
                  by_cases hch : ch = targetCh
                  · subst hch
                    have hz_mem : (z.2.lookup arg).isSome = true ∧
                        ∀ q', ((getChan ch cA cH).lookup q').isSome = true →
                          (z.2.lookup q').isSome = true := by
                      cases hc : (getChan ch cA cH).lookup arg with
                      | some val =>
                          rw [memoize_of_some _ _ _ _ hc, Probability.PMF.monad_pure_eq_pure,
                            PMF.mem_support_pure_iff] at hz
                          subst hz; exact ⟨by simp [hc], fun _ hq => hq⟩
                      | none =>
                          rw [memoize_of_none _ _ _ hc, Probability.PMF.monad_bind_eq_bind,
                            PMF.mem_support_bind_iff] at hz
                          obtain ⟨val, _, hz'⟩ := hz
                          rw [Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hz'
                          subst hz'
                          refine ⟨by simp [List.lookup], fun q' hq' => ?_⟩
                          by_cases hqa : q' = arg
                          · subst hqa; simp [hc] at hq'
                          · simp [List.lookup, beq_false_of_ne hqa, hq']
                    have hset_get : getChan ch (setChan ch cA cH z.2).1 (setChan ch cA cH z.2).2 =
                        z.2 := by cases ch <;> rfl
                    simp only [↓reduceIte] at h2
                    obtain ⟨hih1, hih2⟩ :=
                      (ih z.1 (setChan ch cA cH z.2).1 (setChan ch cA cH z.2).2 e0
                        (b || (targets.lookup arg).isSome)).2 r h2
                    rw [hset_get] at hih2
                    refine ⟨fun hb htr => ?_, fun q' hq' => hih2 q' (hz_mem.2 q' hq')⟩
                    by_cases hhit : (targets.lookup arg).isSome = true
                    · have harg_in := hih2 arg hz_mem.1
                      cases hlu : (getChan ch r.2.1 r.2.2.1).lookup arg with
                      | none => simp [hlu] at harg_in
                      | some val => exact ⟨(arg, val), mem_of_lookup_eq_some hlu, hhit⟩
                    · have hbf : (b || (targets.lookup arg).isSome) = false := by
                        simp [hb, Bool.eq_false_iff.mpr hhit]
                      exact hih1 hbf htr
                  · have hset_other :
                        getChan targetCh (setChan ch cA cH z.2).1 (setChan ch cA cH z.2).2 =
                        getChan targetCh cA cH := by
                      cases targetCh <;> cases ch
                      · exact False.elim (hch rfl)
                      · rfl
                      · rfl
                      · exact False.elim (hch rfl)
                    simp only [hch, ↓reduceIte] at h2
                    have hih := (ih z.1 (setChan ch cA cH z.2).1 (setChan ch cA cH z.2).2 e0 b).2
                      r h2
                    rwa [hset_other] at hih
              | inr eop =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, chanCleanHandler,
                    Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff,
                    PMF.mem_support_map_iff] at hr
                  obtain ⟨_, ⟨z, _, rfl⟩, h2⟩ := hr
                  exact (ih z.1 cA cH z.2 b).2 r h2
  obtain ⟨h1, h2⟩ := hgen cA cH e0 false
  exact ⟨h1, fun r hr htr => (h2 r hr).1 rfl htr⟩

/-- Removing pre-programmed `targets` from an initially empty `HKDF` cache changes the
acceptance probability of any Boolean post-predicate `post` by at most the probability that
the clean `HKDF` run queries some key in `targets`. -/
theorem advantage_runKdf_hkdf_program_le {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (targets : KdfCache) (prog : WordOracleComp (Bool ⊕ ExtraOp) α)
    (cA : KdfCache) (e0 : ExtraState) (post : α × ExtraState → Bool) :
    Game.advantage
        ((ProbComp.eval (runKdf n extra prog cA targets e0)).map fun r => post (r.1, r.2.2.2))
        ((ProbComp.eval (runKdf n extra prog cA [] e0)).map fun r => post (r.1, r.2.2.2)) ≤
      Game.succProbability ((ProbComp.eval (runKdf n extra prog cA [] e0)).map fun r =>
        r.2.2.1.any fun p => (targets.lookup p.1).isSome) := by
  have hub := OracleComp.IdenticalUntilBad.advantage_le
    (chanProg_identicalUntilBad n extra true targets) prog (cA, [], e0, false)
    (fun r => PMF.pure (post (r.1, r.2.2.2.1)))
  rw [(chanProg_identicalUntilBad n extra true targets).bad_eq] at hub
  have hleft :
      (((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanProgHandler n extra true targets)) prog).run (cA, [], e0, false)).bind
        fun r => PMF.pure (post (r.1, r.2.2.2.1))) =
      ((ProbComp.eval (runKdf n extra prog cA targets e0)).map fun r => post (r.1, r.2.2.2)) := by
    have hmap := chanProg_map_eq_runKdf n extra true targets prog cA [] e0 false (fun _ _ => rfl)
    simp only [getChan, setChan, List.nil_append, ↓reduceIte] at hmap
    change ((_ : PMF (α × KdfCache × KdfCache × ExtraState × Bool)).bind
        (PMF.pure ∘ fun r => post (r.1, r.2.2.2.1))) = _
    rw [PMF.bind_pure_comp]
    have := congrArg (PMF.map fun x => post (x.1, x.2.2)) hmap
    simpa only [PMF.map_comp, Function.comp_def] using this
  obtain ⟨hclean_map, hclean_supp⟩ := chanClean_eq_runKdf_map n extra true targets prog cA [] e0
  have hright :
      (((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanCleanHandler n extra true targets)) prog).run (cA, [], e0, false)).bind
        fun r => PMF.pure (post (r.1, r.2.2.2.1))) =
      ((ProbComp.eval (runKdf n extra prog cA [] e0)).map fun r => post (r.1, r.2.2.2)) := by
    change ((_ : PMF (α × KdfCache × KdfCache × ExtraState × Bool)).bind
        (PMF.pure ∘ fun r => post (r.1, r.2.2.2.1))) = _
    rw [PMF.bind_pure_comp]
    have := congrArg (PMF.map fun x => post (x.1, x.2.2.2)) hclean_map
    simpa only [PMF.map_comp, Function.comp_def] using this
  rw [hleft, hright] at hub
  rw [← NNReal.coe_le_coe]
  refine hub.trans ?_
  set μ := (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
      (chanCleanHandler n extra true targets)) prog).run (cA, [], e0, false)
  have hle_enn : μ.toOuterMeasure {x | x.2.2.2.2 = true} ≤
      ((ProbComp.eval (runKdf n extra prog cA [] e0)).map fun r =>
        r.2.2.1.any fun p => (targets.lookup p.1).isSome) true := by
    rw [← hclean_map, PMF.map_comp, PMF.map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hmem : x ∈ μ.support
    · by_cases hx : x.2.2.2.2 = true
      · have hex := hclean_supp x hmem hx
        have hany : (x.2.2.1.any fun p => (targets.lookup p.1).isSome) = true :=
          List.any_eq_true.mpr hex
        simp [hx, hany]
      · simp [hx]
    · simp [(PMF.apply_eq_zero_iff μ x).mpr hmem]
  rw [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn

end Papers.arxiv_2603_02690
