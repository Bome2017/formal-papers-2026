/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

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

public import Papers.arxiv_2603_02690.Protocol
public import Papers.arxiv_2603_02690.KDFDecoupling
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Enumeration Resistance (Definition 1 and Theorem 1)

This module formalizes the Enumeration-Resistance security game `G_enum` (Definition 1,
`main.tex:583–597`) and proves Theorem 1 (`thm:enum`, `main.tex:634–668`) for VA-DAR:

* **Definition 1 (`enumRealGame`, `enumIdealGame`, `enumGame`, `enumAdvantage`)**:
  The challenger samples a hidden bit `b ← {0, 1}`. When `b = true`, the challenger samples
  a passphrase `P ← passphraseDist n`, derives `K_lookup = O_Argon(P, salt_lookup, params_lookup)`
  and `K_idx = O_HKDF(K_lookup, "va-dar:discovery:index")` via the two-stage KDF pipeline,
  and computes `DID* = HMAC(K_idx, ctx_did || Norm(I*))`. When `b = false`, `DID*` is sampled
  uniformly from `{0, 1}^{outLen n}`. The adversary receives `(DID*, publicAux n)` (encoding the
  public registry view and candidate identifier set) and adaptive access to `(O_Argon, O_HKDF)`,
  and outputs a guess `b'`.
* **Theorem 1 (`theorem_enumeration_resistance`)**:
  For every adversary making at most `Q` KDF queries,
  `Adv^enum(A, n) ≤ Adv^ow_Argon2id(I_A, n) + Adv^prf_HMAC(D_A, n) + Q / 2^n`,
  with explicit uniform strict oracle-PPT reductions `enumToArgonInverter` (`IsOraclePPT`) and
  `enumToPrfDistinguisher` (`IsOraclePPT`).
* **Min-entropy passphrase-guessing bound (`theorem_enumeration_resistance_minEntropy`)**:
  When `H_∞(P) ≥ μ`, `Adv^enum(A, n) ≤ Q · 2^(-μ) + Adv^prf_HMAC(D_A, n) + Q / 2^n`.
* **Asymptotic security (`theorem_enumeration_resistance_negligible`)**:
  Under `Argon2idOneWay` and `PseudorandomFunctionOver`, every `IsOraclePPT` adversary has
  negligible enumeration advantage (in both distinguishing and hidden-bit guessing forms).

## Main definitions

* `Papers.arxiv_2603_02690.EnumAdversary`
* `Papers.arxiv_2603_02690.didInput`
* `Papers.arxiv_2603_02690.enumRealGame`, `enumIdealGame`, `enumGame`
* `Papers.arxiv_2603_02690.enumAdvantage`, `enumGuessingAdvantage`
* `Papers.arxiv_2603_02690.enumToPrfDistinguisher`, `enumToArgonInverter`

## Main results

* `Papers.arxiv_2603_02690.isOraclePPT_enumToPrfDistinguisher`
* `Papers.arxiv_2603_02690.isOraclePPT_enumToArgonInverter`
* `Papers.arxiv_2603_02690.theorem_enumeration_resistance`
* `Papers.arxiv_2603_02690.theorem_enumeration_resistance_minEntropy`
* `Papers.arxiv_2603_02690.theorem_enumeration_resistance_negligible`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Enumeration Adversary and Two-Channel KDF Execution -/

/-- An adversary in `G_enum` (Definition 1) receives the unary security parameter `n` and the
public view `encPair encBits encBits (DID*, publicAux n)` (comprising the challenge `DID*` and the
candidate identifier set / public registry view), has adaptive oracle access to
`O_Argon` (`false`) and `O_HKDF` (`true`), and outputs a distinguishing guess `b' : Bool`. -/
abbrev EnumAdversary := ℕ → List Bool → WordOracleComp Bool Bool

/-- The domain-separated HMAC input `ctx_did || Norm(I*)` for computing `DiscoveryID`
(Eq. `eq:did`, `main.tex:335-339`). -/
@[expose] def didInput (ctxDid normId : ℕ → List Bool) (n : ℕ) : List Bool :=
  discoveryIdInput (ctxDid n) (normId n)

/-- `didInput` applies `discoveryIdInput` to `(ctxDid n, normId n)`. -/
theorem didInput_eq_discoveryIdInput (ctxDid normId : ℕ → List Bool) (n : ℕ) :
    didInput ctxDid normId n = discoveryIdInput (ctxDid n) (normId n) := rfl

/-- Closed stateful handler simulating the two lazy random oracles `O_Argon` (`false`) and
`O_HKDF` (`true`) on `n`-bit digests. -/
@[expose] noncomputable def kdfOnlyHandler (n : ℕ) (req : Bool × List Bool) :
    StateT (KdfCache × KdfCache) ProbComp (List Bool) :=
  fun ⟨cA, cH⟩ =>
    if req.1 then
      (fun r => (r.1, cA, r.2)) <$> memoize (fun _ => BitString.sampleList n) req.2 cH
    else
      (fun r => (r.1, r.2, cH)) <$> memoize (fun _ => BitString.sampleList n) req.2 cA

/-- Run a `Bool`-channel KDF program against `(O_Argon, O_HKDF)` seeded with caches `(cA, cH)`. -/
@[expose] noncomputable def runKdfOnly {α : Type} (n : ℕ) (prog : WordOracleComp Bool α)
    (cA cH : KdfCache) : ProbComp (α × KdfCache × KdfCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) (kdfOnlyHandler n))
    prog).run (cA, cH)

/-- Lift a `Bool`-channel KDF program into the general `(Bool ⊕ Empty)` channel interface of
`KDFDecoupling`. -/
@[expose] def liftKdfOnly {α : Type} (prog : WordOracleComp Bool α) :
    WordOracleComp (Bool ⊕ Empty) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (Sum.inl k))
      (fun req => OracleComp.query (Sum.inr (Sum.inl req.1, req.2))))
    prog

private theorem isQueryBounded_liftKdfOnly {α : Type} {Q : ℕ} {prog : WordOracleComp Bool α}
    (hq : prog.IsQueryBounded Q) : (liftKdfOnly prog).IsQueryBounded Q :=
  hq.interpret fun q => match q with
    | Sum.inl k => OracleComp.IsCostBounded.query (Sum.inl k)
    | Sum.inr req => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl req.1, req.2))

private theorem eval_runKdf_liftKdfOnly {α : Type} (n : ℕ) (prog : WordOracleComp Bool α)
    (cA cH : KdfCache) :
    (ProbComp.eval (runKdf n (fun req : Empty × List Bool => nomatch req.1)
      (liftKdfOnly prog) cA cH ())).map (fun r => (r.1, r.2.1, r.2.2.1)) =
    ProbComp.eval (runKdfOnly n prog cA cH) := by
  induction prog using OracleComp.induction generalizing cA cH with
  | pure a =>
      simp [runKdf_eq, runKdfOnly, liftKdfOnly, ProbOracleComp.runState, StateT.run_pure,
        ProbComp.eval_pure]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [runKdf_eq, runKdfOnly, liftKdfOnly, PFunctor.FreeM.bind_eq_bind,
            OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
          simp only [ProbOracleComp.runState, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind,
            StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
          simpa only [runKdf_eq, runKdfOnly, liftKdfOnly, ProbOracleComp.runState] using ih x cA cH
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | false =>
              simp only [runKdf_eq, runKdfOnly, liftKdfOnly, PFunctor.FreeM.bind_eq_bind,
                OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
              simp only [ProbOracleComp.runState, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
              simp only [StateT.run, kdfHandler_argon, kdfOnlyHandler, Bool.false_eq_true,
                ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
                ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
              simpa only [runKdf_eq, runKdfOnly, liftKdfOnly, ProbOracleComp.runState, StateT.run]
                using ih r.1 _ _
          | true =>
              simp only [runKdf_eq, runKdfOnly, liftKdfOnly, PFunctor.FreeM.bind_eq_bind,
                OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
              simp only [ProbOracleComp.runState, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler, StateT.run_bind]
              simp only [StateT.run, kdfHandler_hkdf, kdfOnlyHandler, ↓reduceIte,
                ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
                PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
              simpa only [runKdf_eq, runKdfOnly, liftKdfOnly, ProbOracleComp.runState, StateT.run]
                using ih r.1 _ _

/-! ### Definition 1: Enumeration-Resistance Game `G_enum` (`main.tex:583–597`) -/

/-- The real world (`b = true`) of Definition 1 (`G_enum`): sample `P ← passphraseDist n`,
derive `K_lookup = O_Argon(P, saltLookup n, paramsLookup n)` and domain-separated
`(K_idx, K_reg)` via `O_HKDF`, compute `DID* = HMAC(K_idx, ctx_did || Norm(I*))`, and run `A`
with `(DID*, publicAux n)` and oracle access to `(O_Argon, O_HKDF)`. -/
@[expose] noncomputable def enumRealGame
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : ProbComp Bool := do
  let passphrase ← passphraseDist n
  let kLookup ← BitString.sampleList n
  let kIdx ← BitString.sampleList n
  let kReg ← BitString.sampleList n
  let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
  let didStar := prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)
  let inp := encPair encBits encBits (didStar, publicAux n)
  let res ← runKdfOnly n (A n inp) [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg)
  return res.1

/-- Intermediate hybrid game where `K_idx` is decoupled from `(P, O_Argon, O_HKDF)` and drawn
uniformly at random from `{0, 1}^n`, while `DID* = HMAC(K_idx, ctx_did || Norm(I*))`. -/
@[expose] noncomputable def enumDecoupledGame
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : ProbComp Bool := do
  let kIdx ← BitString.sampleList n
  let didStar := prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)
  let inp := encPair encBits encBits (didStar, publicAux n)
  let res ← runKdfOnly n (A n inp) [] []
  return res.1

/-- The ideal world (`b = false`) of Definition 1 (`G_enum`): sample `DID* ← {0, 1}^{outLen n}`
uniformly at random independently of `(P, I*)`, and run `A` with `(DID*, publicAux n)` and fresh
lazy `(O_Argon, O_HKDF)`. -/
@[expose] noncomputable def enumIdealGame
    (outLen : ℕ → ℕ) (publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : ProbComp Bool := do
  let didStar ← BitString.sampleList (outLen n)
  let inp := encPair encBits encBits (didStar, publicAux n)
  let res ← runKdfOnly n (A n inp) [] []
  return res.1

/-- The hidden-bit Enumeration-Resistance experiment `G_enum` (Definition 1, `main.tex:583–597`):
sample `b ← {0, 1}`, run `enumRealGame` if `b = true` and `enumIdealGame` if `b = false`, and
accept iff the adversary's guess `b'` equals `b`. -/
@[expose] noncomputable def enumGame
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : Experiment :=
  Experiment.guessBit fun b =>
    if b then
      enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux A n
    else enumIdealGame outLen publicAux A n

/-- Distinguishing advantage `Adv^enum_A(n) = |Pr[enumReal = true] - Pr[enumIdeal = true]|`. -/
@[expose] noncomputable def enumAdvantage
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval
      (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux A n))
    (ProbComp.eval (enumIdealGame outLen publicAux A n))

/-- Hidden-bit guessing advantage `|Pr[G_enum = true] - 1/2|` of `A` in Definition 1. -/
@[expose] noncomputable def enumGuessingAdvantage
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) : ℝ≥0 :=
  Game.guessingAdvantage
    (ProbComp.eval
      (enumGame inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
        A n))

/-- Exact equivalence between distinguishing advantage and twice the hidden-bit guessing advantage
of `G_enum`. -/
theorem enumAdvantage_eq_two_mul_enumGuessingAdvantage
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ) :
    enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
        A n =
      2 * enumGuessingAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId publicAux A n := by
  have h := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit
    (fun b =>
      if b then
        enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux A n
      else enumIdealGame outLen publicAux A n)
  rw [enumAdvantage, enumGuessingAdvantage, enumGame, Game.advantage_comm]
  simpa only [Experiment.advantage, Bool.false_eq_true, ↓reduceIte] using h

/-! ### Explicit PPT Reductions: PRF Distinguisher and Argon2id Inverter -/

/-- Explicit 1-query PRF distinguisher `D_A` reducing `enumDecoupledGame` vs `enumIdealGame`
to `PseudorandomFunctionOver inLen outLen hmac`: query the PRF oracle once at
`ctx_did || Norm(I*)` (reading `outLen n` bits) to obtain `DID*`, then simulate
`(O_Argon, O_HKDF)` lazily for `A`. -/
@[expose] noncomputable def enumToPrfDistinguisher
    (outLen : ℕ → ℕ) (ctxDid normId publicAux : ℕ → List Bool)
    (A : EnumAdversary) : OracleDistinguisher :=
  fun n _ => do
    let didStar ← List.take (outLen n) <$> ProbOracleComp.query ((), didInput ctxDid normId n)
    let inp := encPair encBits encBits (didStar, publicAux n)
    let res ← ProbOracleComp.sample (runKdfOnly n (A n inp) [] [])
    return res.1

/-- Open handler for `enumToArgonInverter`: forwards `O_Argon` queries to the external `Unit`
oracle (reading `n` bits) while monitoring for a valid preimage `(P', saltLookup, paramsLookup) ↦
targetKey`, and simulates `O_HKDF` lazily. -/
@[expose] noncomputable def kdfOnlyMonitorHandler (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (req : Bool × List Bool) :
    StateT (Option (List Bool) × KdfCache) (WordOracleComp Unit) (List Bool) :=
  fun ⟨found, cH⟩ =>
    if req.1 then
      ProbOracleComp.sample
        ((fun r => (r.1, found, r.2)) <$> memoize (fun _ => BitString.sampleList n) req.2 cH)
    else
      (fun v =>
        let decoded := decArgonQuery.decode req.2
        let hit := (encArgonQuery (decoded.1, salt, params) == req.2) && (v == targetKey)
        let found' := if hit then some decoded.1 else found
        (v, found', cH)) <$> (List.take n <$> ProbOracleComp.query ((), req.2))

/-- Explicit Argon2id one-wayness inverter `I_A` extracted from `A`: sample an independent key
`K_idx ← {0, 1}^n`, form `DID* = HMAC(K_idx, ctx_did || Norm(I*))`, run `A` forwarding `O_Argon`
queries to the external Argon2id oracle while monitoring for a preimage of `targetKey`. -/
@[expose] noncomputable def enumToArgonInverter
    (inLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) : ArgonInverter :=
  fun n targetKey => do
    let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
    let didStar := prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)
    let inp := encPair encBits encBits (didStar, publicAux n)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (kdfOnlyMonitorHandler n (saltLookup n) (paramsLookup n) targetKey))
      (A n inp)).run (none, [])
    return out.2.1.getD []

/-! ### Strict Uniform PPT Certificates (`IsOraclePPT`) -/

private lemma length_encUnary_eq (k : ℕ) : (encUnary k).length = k :=
  List.length_replicate

private lemma length_encBits_eq (w : List Bool) : (encBits w).length = w.length :=
  rfl

private theorem isPPTOn_runKdfOnly
    {publicAux : ℕ → List Bool}
    (hpub : ComputableInPolyTime publicAux encUnary encBits)
    {A : EnumAdversary} (hA : IsOraclePPT encBool A) :
    IsPPTOn (encPair encUnary encBits)
      (encPair encBool (encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)))
      (fun caller : ℕ × List Bool =>
        runKdfOnly caller.1
          (A caller.1 (encPair encBits encBits (caller.2, publicAux caller.1))) [] []) := by
  let State := KdfCache × KdfCache
  let encState : State ↪ List Bool :=
    encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)
  let Caller := ℕ × List Bool
  let encCaller : Caller ↪ List Bool := encPair encUnary encBits
  let ECall := encHandlerCall encCaller encBool encState
  have hprep : ComputableInPolyTime
      (fun c : Caller => (c.1, encPair encBits encBits (c.2, publicAux c.1)))
      encCaller (encPair encUnary encBits) := by
    have h1 : ComputableInPolyTime (fun c : Caller => c.1) encCaller encUnary :=
      ComputableInPolyTime.fst _ _
    have h2 : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
      ComputableInPolyTime.snd _ _
    have h3 : ComputableInPolyTime (fun c : Caller => publicAux c.1) encCaller encBits :=
      hpub.comp h1
    have hpair : ComputableInPolyTime
        (fun c : Caller => encPair encBits encBits (c.2, publicAux c.1)) encCaller encBits :=
      (h2.prod h3).of_enc_eq fun _ => rfl
    exact h1.prod hpair
  have hcall_n : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.1.1)
      ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcall_ch : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.1.1)
      ECall encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.1.2)
      ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_cA : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.2.1)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_cH : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.2.2)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hhandler : IsPPTOn ECall (encPair encBits encState)
      (fun p : Caller × (Bool × List Bool) × State => kdfOnlyHandler p.1.1 p.2.1 p.2.2) := by
    have hTrue : IsPPTOn ECall (encPair encBits encState)
        (fun p : Caller × (Bool × List Bool) × State =>
          (fun r => (r.1, p.2.2.1, r.2)) <$>
            memoize (fun _ => BitString.sampleList p.1.1) p.2.1.2 p.2.2.2) := by
      have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
          (fun p : Caller × (Bool × List Bool) × State =>
            memoize (fun _ => BitString.sampleList p.1.1) p.2.1.2 p.2.2.2) :=
        IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cH
      have hpost : ComputableInPolyTime
          (fun pr : (Caller × (Bool × List Bool) × State) × (List Bool × KdfCache) =>
            (pr.2.1, pr.1.2.2.1, pr.2.2))
          (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
          (encPair encBits encState) :=
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
          ((hcall_cA.comp (ComputableInPolyTime.fst _ _)).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
      exact hm.map_with hpost
    have hFalse : IsPPTOn ECall (encPair encBits encState)
        (fun p : Caller × (Bool × List Bool) × State =>
          (fun r => (r.1, r.2, p.2.2.2)) <$>
            memoize (fun _ => BitString.sampleList p.1.1) p.2.1.2 p.2.2.1) := by
      have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
          (fun p : Caller × (Bool × List Bool) × State =>
            memoize (fun _ => BitString.sampleList p.1.1) p.2.1.2 p.2.2.1) :=
        IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cA
      have hpost : ComputableInPolyTime
          (fun pr : (Caller × (Bool × List Bool) × State) × (List Bool × KdfCache) =>
            (pr.2.1, pr.2.2, pr.1.2.2.2))
          (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
          (encPair encBits encState) :=
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).prod
            (hcall_cH.comp (ComputableInPolyTime.fst _ _)))
      exact hm.map_with hpost
    refine (IsPPTOn.cond hcall_ch hTrue hFalse).congr fun p => ?_
    rcases p with ⟨c, ⟨ch, arg⟩, ⟨cA, cH⟩⟩
    cases ch <;> simp [kdfOnlyHandler]
  have hgrowth : PolyBounded
      (fun pair : Caller × List Bool => (encPair encCaller encBits pair).length)
      (fun pair : Caller × List Bool => 8 * pair.2.length + 4 * pair.1.1 + 10) := by
    refine PolyBounded.of_forall_le 12 1 fun pair => ?_
    have h1 : pair.1.1 ≤ (encPair encCaller encBits pair).length := by
      rw [length_encPair (enc₁ := encCaller) (enc₂ := encBits) pair,
        show (encCaller pair.1).length = 2 * (encUnary pair.1.1).length + 1 +
          (encBits pair.1.2).length from length_encPair pair.1, length_encUnary_eq]
      omega
    have h2 : pair.2.length ≤ (encPair encCaller encBits pair).length := by
      rw [length_encPair (enc₁ := encCaller) (enc₂ := encBits) pair, length_encBits_eq]
      omega
    simp only [pow_one]
    omega
  refine hA.run_interpret_preprocess_of_bounded_growth
    (operationEncoding := encBool) (stateEncoding := encState)
    (handler := fun c => kdfOnlyHandler c.1)
    (prepare := fun c : Caller => (c.1, encPair encBits encBits (c.2, publicAux c.1)))
    (initial := fun _ => ([], []))
    (growth := fun c w => 8 * w.length + 4 * c.1 + 10)
    hprep hhandler (.const ([], [])) (fun _ _ => True) (fun _ => trivial) hgrowth ?_
  intro c req st _ res hres
  refine ⟨trivial, ?_⟩
  rcases req with ⟨ch, arg⟩
  rcases st with ⟨cA, cH⟩
  cases ch with
  | true =>
      simp only [kdfOnlyHandler, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_memoize,
        BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, rfl⟩ := hres
      have hlen := memoize_cache_growth_le encBits encBits (fun _ => BitString.uniformList c.1)
        arg cH c.1 (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
      rw [length_encBits_eq] at hlen
      change (encState (cA, r.2)).length ≤
        (encState (cA, cH)).length + (8 * arg.length + 4 * c.1 + 10)
      have he1 : (encState (cA, r.2)).length =
          2 * (encMemoCache encBits encBits cA).length + 1 +
          (encMemoCache encBits encBits r.2).length := length_encPair (cA, r.2)
      have he2 : (encState (cA, cH)).length =
          2 * (encMemoCache encBits encBits cA).length + 1 +
          (encMemoCache encBits encBits cH).length := length_encPair (cA, cH)
      omega
  | false =>
      simp only [kdfOnlyHandler, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map,
        ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, rfl⟩ := hres
      have hlen := memoize_cache_growth_le encBits encBits (fun _ => BitString.uniformList c.1)
        arg cA c.1 (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
      rw [length_encBits_eq] at hlen
      change (encState (r.2, cH)).length ≤
        (encState (cA, cH)).length + (8 * arg.length + 4 * c.1 + 10)
      have he1 : (encState (r.2, cH)).length =
          2 * (encMemoCache encBits encBits r.2).length + 1 +
          (encMemoCache encBits encBits cH).length := length_encPair (r.2, cH)
      have he2 : (encState (cA, cH)).length =
          2 * (encMemoCache encBits encBits cA).length + 1 +
          (encMemoCache encBits encBits cH).length := length_encPair (cA, cH)
      omega

/-- `enumToPrfDistinguisher` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_enumToPrfDistinguisher
    {outLen : ℕ → ℕ} {ctxDid normId publicAux : ℕ → List Bool}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hpub : ComputableInPolyTime publicAux encUnary encBits)
    {A : EnumAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (enumToPrfDistinguisher outLen ctxDid normId publicAux A) := by
  have hrun := isPPTOn_runKdfOnly hpub hA
  have hdid : ComputableInPolyTime (fun p : ℕ × List Bool => didInput ctxDid normId p.1)
      (encPair encUnary encBits) encBits :=
    ((hctx.comp (ComputableInPolyTime.fst _ _)).prod
      (hnorm.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take (outLen p.1) <$> ProbOracleComp.query ((), didInput ctxDid normId p.1)) :=
    IsOraclePPTOn.query_take () hdid (houtLen.comp (ComputableInPolyTime.fst _ _))
  have hstep : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool =>
        (do
          let res ← ProbOracleComp.sample
            (runKdfOnly p.1.1 (A p.1.1 (encPair encBits encBits (p.2, publicAux p.1.1))) [] [])
          return res.1 : WordOracleComp Unit Bool)) := by
    have hproj : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2))
        (encPair (encPair encUnary encBits) encBits) (encPair encUnary encBits) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)
    have hclosed : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool
        (fun p : (ℕ × List Bool) × List Bool =>
          Prod.fst <$> runKdfOnly p.1.1
            (A p.1.1 (encPair encBits encBits (p.2, publicAux p.1.1))) [] []) :=
      (hrun.preprocess hproj).map (ComputableInPolyTime.fst _ _)
    exact (hclosed.isOraclePPTOn (Operation := Unit)).congr fun p _ _ _ => by
      simp [ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, PMF.pure_bind]
  exact (hq.bind_with hstep).isOraclePPT

private theorem isOraclePPTOn_kdfOnlyMonitorHandler
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params) :
    IsOraclePPTOn
      (encHandlerCall (encPair (encPair encUnary encBits) encBits) encBool
        (encPair (encOption encBits) (encMemoCache encBits encBits)))
      (encPair encBits (encPair (encOption encBits) (encMemoCache encBits encBits)))
      (fun ⟨caller, req, state⟩ =>
        kdfOnlyMonitorHandler caller.1.1 (saltLookup caller.1.1) (paramsLookup caller.1.1)
          caller.1.2 req state) := by
  let Caller := (ℕ × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair (encPair encUnary encBits) encBits
  let State := Option (List Bool) × KdfCache
  let encState : State ↪ List Bool := encPair (encOption encBits) (encMemoCache encBits encBits)
  let ECall := encHandlerCall encCaller encBool encState
  have hcall_n : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.1.1.1)
      ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcall_t : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.1.1.2)
      ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcall_ch : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.1.1)
      ECall encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime (fun p : Caller × (Bool × List Bool) × State => p.2.1.2)
      ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_found : ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × State => p.2.2.1) ECall (encOption encBits) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_cH : ComputableInPolyTime
      (fun p : Caller × (Bool × List Bool) × State => p.2.2.2)
      ECall (encMemoCache encBits encBits) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hTrue : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × (Bool × List Bool) × State =>
        ProbOracleComp.sample
          ((fun r => (r.1, p.2.2.1, r.2)) <$>
            memoize (fun _ => BitString.sampleList p.1.1.1) p.2.1.2 p.2.2.2)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × (Bool × List Bool) × State =>
          memoize (fun _ => BitString.sampleList p.1.1.1) p.2.1.2 p.2.2.2) :=
      IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cH
    have hpost : ComputableInPolyTime
        (fun pr : (Caller × (Bool × List Bool) × State) × (List Bool × KdfCache) =>
          (pr.2.1, pr.1.2.2.1, pr.2.2))
        (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
        (encPair encBits encState) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((hcall_found.comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    exact (hm.map_with hpost).isOraclePPTOn (Operation := Unit)
  have hFalse : IsOraclePPTOn ECall (encPair encBits encState)
      (fun p : Caller × (Bool × List Bool) × State =>
        (fun v =>
          let decoded := decArgonQuery.decode p.2.1.2
          let hit :=
            (encArgonQuery (decoded.1, saltLookup p.1.1.1, paramsLookup p.1.1.1) == p.2.1.2) &&
            (v == p.1.1.2)
          let found' := if hit then some decoded.1 else p.2.2.1
          (v, found', p.2.2.2)) <$>
          (List.take p.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2))) := by
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × (Bool × List Bool) × State =>
          List.take p.1.1.1 <$> ProbOracleComp.query ((), p.2.1.2)) :=
      IsOraclePPTOn.query_take () hcall_arg hcall_n
    let EP := encPair ECall encBits
    have hf1 : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool => pv.1) EP ECall :=
      ComputableInPolyTime.fst _ _
    have hv : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool => pv.2) EP encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool =>
          (decArgonQuery.decode pv.1.2.1.2).1) EP encBits :=
      (ComputableInPolyTime.fst _ _).comp
        (decArgonQuery.computableInPolyTime.comp (hcall_arg.comp hf1))
    have hreenc : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool =>
          encArgonQuery ((decArgonQuery.decode pv.1.2.1.2).1,
            saltLookup pv.1.1.1.1, paramsLookup pv.1.1.1.1)) EP encBits :=
      (hdec.prod ((hsalt.comp (hcall_n.comp hf1)).prod (hparams.comp (hcall_n.comp hf1)))).of_enc_eq
        fun _ => rfl
    have hhit : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool =>
          (encArgonQuery ((decArgonQuery.decode pv.1.2.1.2).1,
            saltLookup pv.1.1.1.1, paramsLookup pv.1.1.1.1) == pv.1.2.1.2) &&
            (pv.2 == pv.1.1.1.2)) EP encBool :=
      (ComputableInPolyTime.beq hreenc (hcall_arg.comp hf1)).bool_and'
        (ComputableInPolyTime.beq hv (hcall_t.comp hf1))
    have hpost : ComputableInPolyTime
        (fun pv : (Caller × (Bool × List Bool) × State) × List Bool =>
          (pv.2,
            if (encArgonQuery ((decArgonQuery.decode pv.1.2.1.2).1,
              saltLookup pv.1.1.1.1, paramsLookup pv.1.1.1.1) == pv.1.2.1.2) &&
              (pv.2 == pv.1.1.1.2)
            then some (decArgonQuery.decode pv.1.2.1.2).1 else pv.1.2.2.1,
            pv.1.2.2.2))
        EP (encPair encBits encState) :=
      hv.prod
        ((ComputableInPolyTime.ite' hhit
          ((ComputableInPolyTime.optionSome encBits).comp hdec) (hcall_found.comp hf1)).prod
          (hcall_cH.comp hf1))
    exact hq.map_with hpost
  refine (IsOraclePPTOn.cond hcall_ch hTrue hFalse).congr fun p _ _ _ => by
    rcases p with ⟨c, ⟨ch, arg⟩, ⟨found, cH⟩⟩
    cases ch <;> simp [kdfOnlyMonitorHandler]

private theorem kdfOnlyMonitorHandler_preserve
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (c : (ℕ × List Bool) × List Bool) (req : Bool × List Bool)
    (st : Option (List Bool) × KdfCache)
    (hinv : ∀ e ∈ st.2, e.2.length ≤ c.1.1)
    (res : List Bool × Option (List Bool) × KdfCache)
    (hres : res ∈ OracleComp.support
      (kdfOnlyMonitorHandler c.1.1 (saltLookup c.1.1) (paramsLookup c.1.1) c.1.2 req st)) :
    (∀ e ∈ res.2.2, e.2.length ≤ c.1.1) ∧
    res.1.length ≤ 4 * req.2.length + 2 * c.1.1 + 10 ∧
    (encPair (encOption encBits) (encMemoCache encBits encBits) res.2).length ≤
      (encPair (encOption encBits) (encMemoCache encBits encBits) st).length +
        (4 * req.2.length + 2 * c.1.1 + 10) := by
  rcases req with ⟨ch, arg⟩
  rcases st with ⟨found, cH⟩
  cases ch with
  | true =>
      simp only [kdfOnlyMonitorHandler, ↓reduceIte, ProbOracleComp.support_sample,
        ProbComp.eval_map, ProbComp.eval_memoize, BitString.eval_sampleList,
        PMF.mem_support_map_iff] at hres
      obtain ⟨r, hr, rfl⟩ := hres
      have hcall := memoize_call_size_le encBits encBits (fun _ => BitString.uniformList c.1.1)
        arg cH c.1.1 (by simpa [length_encBits_eq] using hinv)
        (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
      simp only [length_encBits_eq] at hcall
      rcases hcall with ⟨hr1, hr2, hgrow⟩
      rw [length_encPair (found, r.2), length_encPair (found, cH)]
      dsimp only
      exact ⟨hr2, by omega, by omega⟩
  | false =>
      simp only [kdfOnlyMonitorHandler, Bool.false_eq_true, ↓reduceIte,
        OracleComp.mem_supportWith_map_iff] at hres
      obtain ⟨v, hv, rfl⟩ := hres
      obtain ⟨vRaw, _, rfl⟩ := hv
      dsimp only
      have hvlen : (List.take c.1.1 vRaw).length ≤ c.1.1 := List.length_take_le c.1.1 vRaw
      by_cases hhit :
          ((encArgonQuery ((decArgonQuery.decode arg).1, saltLookup c.1.1, paramsLookup c.1.1) ==
            arg) && (List.take c.1.1 vRaw == c.1.2)) = true
      · simp only [hhit, ↓reduceIte]
        have heq : encArgonQuery ((decArgonQuery.decode arg).1,
            saltLookup c.1.1, paramsLookup c.1.1) = arg := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          exact hhit.1
        have hcand_le : (decArgonQuery.decode arg).1.length ≤ arg.length := by
          have hu := unframe_encPair_encBits (encPair encBits encArgon2Params)
            (decArgonQuery.decode arg).1 (saltLookup c.1.1, paramsLookup c.1.1)
          change unframe (encArgonQuery ((decArgonQuery.decode arg).1,
            saltLookup c.1.1, paramsLookup c.1.1)) = (decArgonQuery.decode arg).1 at hu
          rw [heq] at hu
          rw [← hu]
          exact length_unframe_le arg
        have hopt : (encOption encBits (some (decArgonQuery.decode arg).1)).length =
            (decArgonQuery.decode arg).1.length + 1 := by
          simp [encOption_some]
        rw [length_encPair (some (decArgonQuery.decode arg).1, cH), length_encPair (found, cH)]
        dsimp only
        rw [hopt]
        exact ⟨hinv, by omega, by omega⟩
      · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv, by omega, by omega⟩

private theorem isOraclePPTOn_kdfOnlyMonitor
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    {A : EnumAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPTOn (encPair (encPair encUnary encBits) encBits)
      (encPair encBool (encPair (encOption encBits) (encMemoCache encBits encBits)))
      (fun c : (ℕ × List Bool) × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (kdfOnlyMonitorHandler c.1.1 (saltLookup c.1.1) (paramsLookup c.1.1) c.1.2))
          (A c.1.1 c.2)).run (none, [])) := by
  have hprep : ComputableInPolyTime (fun c : (ℕ × List Bool) × List Bool => (c.1.1, c.2))
      (encPair (encPair encUnary encBits) encBits) (encPair encUnary encBits) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hresources : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × List Bool =>
        4 * pair.2.length + 2 * pair.1.1.1 + 10)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encUnary := by
    polytime
  apply hA.run_interpret_preprocess_open
    (operationEncoding := encBool)
    (stateEncoding := encPair (encOption encBits) (encMemoCache encBits encBits))
    (handler := fun c =>
      kdfOnlyMonitorHandler c.1.1 (saltLookup c.1.1) (paramsLookup c.1.1) c.1.2)
    (prepare := fun c : (ℕ × List Bool) × List Bool => (c.1.1, c.2))
    (initial := fun _ => (none, []))
    (resources := fun c w => 4 * w.length + 2 * c.1.1 + 10)
    hprep (isOraclePPTOn_kdfOnlyMonitorHandler hsalt hparams)
    (.const (none, []))
    (fun c st => ∀ e ∈ st.2, e.2.length ≤ c.1.1)
    (fun _ _ h => nomatch h)
    hresources
  exact fun c req st hinv res hres =>
    kdfOnlyMonitorHandler_preserve saltLookup paramsLookup c req st hinv res hres

/-- `enumToArgonInverter` preserves strict uniform oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_enumToArgonInverter
    {inLen : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {saltLookup : ℕ → List Bool} {paramsLookup : ℕ → Argon2Params}
    {ctxDid normId publicAux : ℕ → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hpub : ComputableInPolyTime publicAux encUnary encBits)
    {A : EnumAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBits
      (enumToArgonInverter inLen hmac saltLookup paramsLookup ctxDid normId publicAux A) := by
  have hmon := isOraclePPTOn_kdfOnlyMonitor hsalt hparams hA
  have hsamp : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst _ _)).isOraclePPTOn
      (Operation := Unit)
  have hfn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      (encPair (encPair encUnary encBits) encBits) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdid : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => didInput ctxDid normId p.1.1)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ((hctx.comp hfn).prod (hnorm.comp hfn)).of_enc_eq fun _ => rfl
  have hprf : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        prfOracle hmac (inLen p.1.1) p.2 (didInput ctxDid normId p.1.1))
      (encPair (encPair encUnary encBits) encBits) encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hfn)
      (ComputableInPolyTime.snd _ _) hdid
  have hinp : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (p.1, encPair encBits encBits
          (prfOracle hmac (inLen p.1.1) p.2 (didInput ctxDid normId p.1.1), publicAux p.1.1)))
      (encPair (encPair encUnary encBits) encBits)
      (encPair (encPair encUnary encBits) encBits) :=
    (ComputableInPolyTime.fst _ _).prod ((hprf.prod (hpub.comp hfn)).of_enc_eq fun _ => rfl)
  have hbody : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool => do
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (kdfOnlyMonitorHandler p.1.1 (saltLookup p.1.1) (paramsLookup p.1.1) p.1.2))
          (A p.1.1 (encPair encBits encBits
            (prfOracle hmac (inLen p.1.1) p.2 (didInput ctxDid normId p.1.1),
              publicAux p.1.1)))).run (none, [])
        return out.2.1.getD []) := by
    have hrun := hmon.preprocess hinp
    have hout : ComputableInPolyTime
        (fun out : Bool × Option (List Bool) × KdfCache => out.2.1.getD [])
        (encPair encBool (encPair (encOption encBits) (encMemoCache encBits encBits))) encBits :=
      ComputableInPolyTime.optionGetDWithInput
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const [])
    exact (hrun.map hout).congr fun p _ _ _ => by
      simp [ProbOracleComp.runWith_map, PMF.map]
  exact (hsamp.bind_with hbody).isOraclePPT

/-! ### Exact Game Bridges to PRF and Master KDF Decoupling -/

/-- `prfRealGame` on `enumToPrfDistinguisher` has the exact distribution of `enumDecoupledGame`. -/
theorem eval_prfRealGame_enumToPrfDistinguisher
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ)
    (hhmacLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length) :
    ProbComp.eval
        (prfRealGame inLen hmac (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n) =
      ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n) := by
  simp only [prfRealGame, enumToPrfDistinguisher, enumDecoupledGame,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.bind_map, PMF.pure_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
  have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
  have htake : (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n)).take (outLen n) =
      prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n) := by
    by_cases hlen : (didInput ctxDid normId n).length = inLen n
    · simp only [prfOracle, hlen, ↓reduceIte]
      have hl := hhmacLen kIdx (didInput ctxDid normId n) (by rw [hklen, hlen])
      rw [List.take_of_length_le (by rw [hl, hklen])]
    · simp [prfOracle, hlen]
  rw [htake]

/-- `prfIdealGame` on `enumToPrfDistinguisher` has the exact distribution of `enumIdealGame`
whenever `(didInput ctxDid normId n).length = inLen n`. -/
theorem eval_prfIdealGame_enumToPrfDistinguisher
    (inLen outLen : ℕ → ℕ) (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ)
    (hlen : (didInput ctxDid normId n).length = inLen n) :
    ProbComp.eval
        (prfIdealGame inLen outLen (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n) =
      ProbComp.eval (enumIdealGame outLen publicAux A n) := by
  rw [prfIdealGame_eq_lazy]
  dsimp only [enumToPrfDistinguisher, enumIdealGame]
  have hsample : ∀ (p : ProbComp (Bool × KdfCache × KdfCache))
      (s : RandomOracle.Cache (fun _ : BitString (inLen n) => BitString (outLen n))),
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (fun req : Unit × List Bool => lazyRandomFunctionOracle (inLen n) (outLen n) req.2))
        (ProbOracleComp.sample p)).run s).map (fun r => r.1.1) =
      (ProbComp.eval p).map Prod.fst := by
    intro p s
    induction p using OracleComp.induction with
    | pure a =>
        simp [ProbComp.eval_pure]
    | query_bind k cont ih =>
        have hq' : (OracleComp.query k : ProbComp (Fin (k + 1))) = ProbComp.unifFin k := rfl
        have hq : ProbComp.eval (ProbComp.unifFin k) = ProbComp.unifOracle k :=
          ProbComp.eval_unifFin k
        simp only [PFunctor.FreeM.bind_eq_bind, hq', ProbOracleComp.sample_bind,
          ProbOracleComp.sample_unifFin, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
          ProbComp.eval_bind, hq,
          Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
          PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
        exact PMF.bind_congr_on_support _ _ _ fun x _ => ih x
  have hq1 : lazyRandomFunctionOracle (inLen n) (outLen n) (didInput ctxDid normId n)
      (fun _ => none) =
      (PMF.uniformOfFintype (BitString (outLen n))).map fun bits =>
        (List.ofFn bits, Function.update (fun _ => none)
          (BitString.ofList (inLen n) (didInput ctxDid normId n)) (some bits)) := by
    change (lazyRandomFunctionOracle (inLen n) (outLen n) (didInput ctxDid normId n)).run
      (fun _ => none) = _
    simp only [lazyRandomFunctionOracle, randomFunctionQuery, hlen, ↓reduceIte,
      ProbOracleComp.query, OracleComp.run_interpret_map, OracleComp.run_interpret_query,
      OracleComp.sumHandler, RandomOracle.answer, _root_.PMF.monad_map_eq_map, PMF.map_comp,
      Prod.map_apply, id_eq, Function.comp_def]
  simp only [ProbOracleComp.query, OracleComp.run_interpret_bind, OracleComp.run_interpret_map,
    OracleComp.run_interpret_query, OracleComp.sumHandler, hq1, _root_.PMF.monad_map_eq_map,
    Probability.PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map,
    Prod.map_apply, id_eq, Function.comp_def,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, BitString.uniformList]
  refine PMF.bind_congr_on_support _ _ _ fun bits _ => ?_
  have htake : (List.ofFn bits).take (outLen n) = List.ofFn bits :=
    List.take_of_length_le (by simp)
  rw [htake]
  have hs := hsample
    (runKdfOnly n (A n (encPair encBits encBits (List.ofFn bits, publicAux n))) [] [])
    (Function.update (fun _ => none) (BitString.ofList (inLen n) (didInput ctxDid normId n))
      (some bits))
  simpa only [OracleComp.run_interpret_bind, OracleComp.run_interpret_pure,
    Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, PMF.map_comp,
    ← PMF.bind_pure_comp, Function.comp_def] using hs

private lemma kdfOnlyMonitorHandler_true_run (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey arg : List Bool) (found : Option (List Bool)) (cH : KdfCache) :
    (kdfOnlyMonitorHandler n salt params targetKey (true, arg)).run (found, cH) =
      ProbOracleComp.sample
        ((fun r => (r.1, found, r.2)) <$> memoize (fun _ => BitString.sampleList n) arg cH) := rfl

private lemma kdfOnlyMonitorHandler_false_run (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey arg : List Bool) (found : Option (List Bool)) (cH : KdfCache) :
    (kdfOnlyMonitorHandler n salt params targetKey (false, arg)).run (found, cH) =
      (fun v =>
        let decoded := decArgonQuery.decode arg
        let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
        let found' := if hit then some decoded.1 else found
        (v, found', cH)) <$> (List.take n <$> ProbOracleComp.query ((), arg)) := rfl

private lemma kdfMonitorHandler_inl_true_run (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey arg : List Bool) (found : Option (List Bool)) (cH : KdfCache) :
    (kdfMonitorHandler n salt params targetKey
        (fun req : Empty × List Bool => nomatch req.1) (Sum.inl true, arg)).run (found, cH, ()) =
      (do
        let (v, cH') ← ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) arg cH)
        return (v, found, cH', ())) := rfl

private lemma kdfMonitorHandler_inl_false_run (n : ℕ) (salt : List Bool) (params : Argon2Params)
    (targetKey arg : List Bool) (found : Option (List Bool)) (cH : KdfCache) :
    (kdfMonitorHandler n salt params targetKey
        (fun req : Empty × List Bool => nomatch req.1) (Sum.inl false, arg)).run (found, cH, ()) =
      (do
        let v ← ProbOracleComp.query ((), arg)
        let decoded := decArgonQuery.decode arg
        let hit := (encArgonQuery (decoded.1, salt, params) == arg) && (v == targetKey)
        let found' := if hit then some decoded.1 else found
        return (v, found', cH, ())) := rfl

private theorem runKdfOnlyMonitor_eq_runKdfMonitor {α : Type} (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (prog : WordOracleComp Bool α)
    (found : Option (List Bool)) (cH : KdfCache) (cA : KdfCache)
    (hcA : ∀ e ∈ cA, e.2.length = n) :
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (kdfOnlyMonitorHandler n salt params targetKey))
        prog).run (found, cH)).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        cA)).map (fun r => (r.1.2.1.getD [], r.2)) =
    (ProbComp.eval
      ((((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (kdfMonitorHandler n salt params targetKey
            (fun req : Empty × List Bool => nomatch req.1)))
        (liftKdfOnly prog)).run (found, cH, ())).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        cA)).map (fun r => (r.1.2.1.getD [], r.2)) := by
  induction prog using OracleComp.induction generalizing found cH cA with
  | pure a =>
      simp [liftKdfOnly, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | query_bind q cont ih =>
      cases q with
      | inl k =>
          simp only [liftKdfOnly, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
            OracleComp.interpret_query, OracleComp.sumHandler]
          simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
          simpa only [liftKdfOnly] using ih x found cH cA hcA
      | inr req =>
          rcases req with ⟨ch, arg⟩
          cases ch with
          | true =>
              simp only [liftKdfOnly, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler]
              simp only [StateT.run_bind, ProbOracleComp.runState_bind,
                kdfOnlyMonitorHandler_true_run, kdfMonitorHandler_inl_true_run,
                ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
                StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
                ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def]
              refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
              simpa only [liftKdfOnly] using ih r.1 found r.2 cA hcA
          | false =>
              simp only [liftKdfOnly, PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
                OracleComp.interpret_query, OracleComp.sumHandler]
              simp only [StateT.run_bind, ProbOracleComp.runState_bind,
                kdfOnlyMonitorHandler_false_run, kdfMonitorHandler_inl_false_run,
                ProbOracleComp.runState_map, ProbOracleComp.runState_query,
                ProbOracleComp.runState_pure, StateT.run_map, StateT.run_pure,
                ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
                PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
              simp only [StateT.run, ProbComp.eval_memoize, BitString.eval_sampleList]
              refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
              have hinv := RandomOracle.memoize_invariant (fun _ => BitString.uniformList n)
                (fun _ v => v.length = n) arg cA hcA
                (fun _ hv => BitString.length_of_mem_support_uniformList hv) r hr
              have htake : r.1.take n = r.1 := List.take_of_length_le (le_of_eq hinv.1)
              rw [htake]
              simpa only [liftKdfOnly, StateT.run] using ih r.1 _ cH r.2 hinv.2

/-! ### Theorem 1: Enumeration Resistance (`thm:enum`, `main.tex:634–668`) -/

private lemma enum_decoupled_prf_advantage_eq
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n : ℕ)
    (hdin : (didInput ctxDid normId n).length = inLen n)
    (hhmacLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length) :
    Game.advantage
      (ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n))
      (ProbComp.eval (enumIdealGame outLen publicAux A n)) =
    Game.advantage
      (ProbComp.eval
        (prfRealGame inLen hmac (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n))
      (ProbComp.eval
        (prfIdealGame inLen outLen
          (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n)) := by
  rw [eval_prfRealGame_enumToPrfDistinguisher inLen outLen hmac ctxDid normId publicAux A n
      hhmacLen,
    eval_prfIdealGame_enumToPrfDistinguisher inLen outLen ctxDid normId publicAux A n hdin]

/-- **Theorem 1 (Enumeration Resistance — Concrete One-Wayness + PRF Form)**:
For any adversary `A` making at most `Q` KDF queries on valid challenge inputs of length
`≤ outLen n`,
`Adv^enum(A, n) ≤ Adv^ow_Argon2id(I_A, n) + Adv^prf_HMAC(D_A, n) + Q / 2^n`,
where `I_A = enumToArgonInverter ... A` and `D_A = enumToPrfDistinguisher ... A`. -/
theorem theorem_enumeration_resistance
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n Q : ℕ)
    (hdin : (didInput ctxDid normId n).length = inLen n)
    (hhmacLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (hq : ∀ didStar : List Bool, didStar.length ≤ outLen n →
      (A n (encPair encBits encBits (didStar, publicAux n))).IsQueryBounded Q) :
    enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
        A n ≤
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (enumToArgonInverter inLen hmac saltLookup paramsLookup ctxDid normId publicAux A) n +
      Game.advantage
        (ProbComp.eval
          (prfRealGame inLen hmac (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n))
        (ProbComp.eval
          (prfIdealGame inLen outLen
            (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n)) +
      (Q : ℝ≥0) / 2 ^ n := by
  let prog (kIdx _kReg : List Bool) : WordOracleComp (Bool ⊕ Empty) Bool :=
    let didStar :=
      if kIdx.length == n then prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n) else []
    liftKdfOnly (A n (encPair encBits encBits (didStar, publicAux n)))
  have hprog_q : ∀ kIdx kReg, (prog kIdx kReg).IsQueryBounded Q := by
    intro kIdx kReg
    refine isQueryBounded_liftKdfOnly (hq _ ?_)
    by_cases hk : kIdx.length = n
    · simp only [hk, beq_self_eq_true, ↓reduceIte, prfOracle, hdin]
      have hl := hhmacLen kIdx (didInput ctxDid normId n) (by rw [hk, hdin])
      rw [hl, hk]
    · simp [hk]
  have hdec := kdf_decoupling_advantage_le n Q passphraseDist saltLookup paramsLookup
    (fun _ _ (req : Empty × List Bool) => nomatch req.1) prog (fun _ _ => ()) (fun _ _ r => r.1)
    hprog_q
  dsimp only at hdec
  have hreal_eq :
      ProbComp.eval
        (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
          A n) =
      ProbComp.eval (do
        let passphrase ← passphraseDist n
        let kLookup ← BitString.sampleList n
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
        let res ← runKdf n (fun req : Empty × List Bool => nomatch req.1) (prog kIdx kReg)
          [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) ()
        return res.1) := by
    simp only [enumRealGame, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kLookup _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg _ => ?_
    have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hlift := eval_runKdf_liftKdfOnly n
      (A n (encPair encBits encBits
        (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n)))
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
      (hkdfTargetCache kLookup kIdx kReg)
    have hfst := congrArg (PMF.map Prod.fst) hlift
    simpa only [prog, hklen, beq_self_eq_true, ↓reduceIte, PMF.map_comp, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfst.symm
  have hmid_eq :
      ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n) =
      ProbComp.eval (do
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let res ← runKdf n (fun req : Empty × List Bool => nomatch req.1) (prog kIdx kReg) [] [] ()
        return res.1) := by
    simp only [enumDecoupledGame, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hlift := eval_runKdf_liftKdfOnly n
      (A n (encPair encBits encBits
        (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n)))
      [] []
    have hfst := congrArg (PMF.map Prod.fst) hlift
    have hconst :
        ((BitString.uniformList n).bind fun _ =>
          (ProbComp.eval (runKdf n (fun req : Empty × List Bool => nomatch req.1)
            (liftKdfOnly (A n (encPair encBits encBits
              (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n))))
            [] [] ())).bind fun res => PMF.pure res.1) =
        ((ProbComp.eval (runKdf n (fun req : Empty × List Bool => nomatch req.1)
          (liftKdfOnly (A n (encPair encBits encBits
            (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n))))
          [] [] ())).bind fun res => PMF.pure res.1) := PMF.bind_const _ _
    simp only [prog, hklen, beq_self_eq_true, ↓reduceIte]
    rw [hconst]
    simpa only [PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using hfst.symm
  have hinv_eq :
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (fun _ targetKey => do
          let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
          let kReg ← ProbOracleComp.sample (BitString.sampleList n)
          runKdfMonitor n (saltLookup n) (paramsLookup n) targetKey
            (fun req : Empty × List Bool => nomatch req.1) (prog kIdx kReg) ()) n =
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup
        (enumToArgonInverter inLen hmac saltLookup paramsLookup ctxDid normId publicAux A) n := by
    rw [argon2idOwAdvantage_eq, argon2idOwAdvantage_eq]
    congr 1
    simp only [argon2idInversionGame_eq, enumToArgonInverter, runKdfMonitor_eq,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_lift, StateT.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun targetKey htKey => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have htlen : targetKey.length = n := BitString.length_of_mem_support_uniformList htKey
    have hconst : ∀ f : PMF Bool, ((BitString.uniformList n).bind fun _ => f) = f :=
      fun f => PMF.bind_const _ _
    simp only [prog, hklen, beq_self_eq_true, ↓reduceIte]
    rw [hconst]
    have hmon := runKdfOnlyMonitor_eq_runKdfMonitor n (saltLookup n) (paramsLookup n) targetKey
      (A n (encPair encBits encBits
        (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n)))
      none [] [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), targetKey)]
      (by intro e he; simp only [List.mem_singleton] at he; rw [he]; exact htlen)
    have hbind := congrArg (fun ν => ν.bind fun out =>
      (ProbComp.eval (memoize (fun _ => BitString.sampleList n)
        (encArgonQuery (out.1, saltLookup n, paramsLookup n)) out.2)).bind
        fun check => PMF.pure (check.1 == targetKey)) hmon.symm
    simpa only [PMF.bind_map, Function.comp_def] using hbind
  rw [← hreal_eq, ← hmid_eq, hinv_eq] at hdec
  have htri := Game.advantage_triangle
    (ProbComp.eval
      (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux A n))
    (ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n))
    (ProbComp.eval (enumIdealGame outLen publicAux A n))
  rw [enum_decoupled_prf_advantage_eq inLen outLen hmac ctxDid normId publicAux A n hdin hhmacLen]
    at htri
  calc enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId
          publicAux A n
      ≤ _ := htri
    _ ≤ _ := add_le_add hdec (le_refl _)
    _ = _ := by ring

/-- **Theorem 1 (Min-Entropy Passphrase-Guessing Form)**:
When the passphrase distribution satisfies `H_∞(P) ≥ μ`, the enumeration advantage of any
`Q`-query adversary `A` is bounded explicitly by
`Adv^enum(A, n) ≤ Q · 2^(-μ) + Adv^prf_HMAC(D_A, n) + Q / 2^n`. -/
theorem theorem_enumeration_resistance_minEntropy
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool) (A : EnumAdversary) (n Q : ℕ)
    (hdin : (didInput ctxDid normId n).length = inLen n)
    (hhmacLen : ∀ key query, query.length = inLen key.length →
      (hmac key query).length = outLen key.length)
    (hq : ∀ didStar : List Bool, didStar.length ≤ outLen n →
      (A n (encPair encBits encBits (didStar, publicAux n))).IsQueryBounded Q)
    {μ : ℝ} (hμ : μ ≤ Cslib.Probability.PMF.minEntropy (ProbComp.eval (passphraseDist n))) :
    (enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
        A n : ℝ) ≤
      (Q : ℝ) * 2 ^ (-μ) +
      (Game.advantage
        (ProbComp.eval
          (prfRealGame inLen hmac (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n))
        (ProbComp.eval
          (prfIdealGame inLen outLen
            (enumToPrfDistinguisher outLen ctxDid normId publicAux A) n)) : ℝ) +
      (Q : ℝ) / 2 ^ n := by
  let prog (kIdx _kReg : List Bool) : WordOracleComp (Bool ⊕ Empty) Bool :=
    let didStar :=
      if kIdx.length == n then prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n) else []
    liftKdfOnly (A n (encPair encBits encBits (didStar, publicAux n)))
  have hprog_q : ∀ kIdx kReg, (prog kIdx kReg).IsQueryBounded Q := by
    intro kIdx kReg
    refine isQueryBounded_liftKdfOnly (hq _ ?_)
    by_cases hk : kIdx.length = n
    · simp only [hk, beq_self_eq_true, ↓reduceIte, prfOracle, hdin]
      have hl := hhmacLen kIdx (didInput ctxDid normId n) (by rw [hk, hdin])
      rw [hl, hk]
    · simp [hk]
  have hdec := kdf_decoupling_advantage_le_minEntropy n Q passphraseDist saltLookup paramsLookup
    (fun _ _ (req : Empty × List Bool) => nomatch req.1) prog (fun _ _ => ()) (fun _ _ r => r.1)
    hprog_q hμ
  dsimp only at hdec
  have hreal_eq :
      ProbComp.eval
        (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
          A n) =
      ProbComp.eval (do
        let passphrase ← passphraseDist n
        let kLookup ← BitString.sampleList n
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
        let res ← runKdf n (fun req : Empty × List Bool => nomatch req.1) (prog kIdx kReg)
          [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) ()
        return res.1) := by
    simp only [enumRealGame, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun passphrase _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kLookup _ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    refine PMF.bind_congr_on_support _ _ _ fun kReg _ => ?_
    have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hlift := eval_runKdf_liftKdfOnly n
      (A n (encPair encBits encBits
        (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n)))
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
      (hkdfTargetCache kLookup kIdx kReg)
    have hfst := congrArg (PMF.map Prod.fst) hlift
    simpa only [prog, hklen, beq_self_eq_true, ↓reduceIte, PMF.map_comp, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hfst.symm
  have hmid_eq :
      ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n) =
      ProbComp.eval (do
        let kIdx ← BitString.sampleList n
        let kReg ← BitString.sampleList n
        let res ← runKdf n (fun req : Empty × List Bool => nomatch req.1) (prog kIdx kReg) [] [] ()
        return res.1) := by
    simp only [enumDecoupledGame, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun kIdx hkIdx => ?_
    have hklen : kIdx.length = n := BitString.length_of_mem_support_uniformList hkIdx
    have hlift := eval_runKdf_liftKdfOnly n
      (A n (encPair encBits encBits
        (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n)))
      [] []
    have hfst := congrArg (PMF.map Prod.fst) hlift
    have hconst :
        ((BitString.uniformList n).bind fun _ =>
          (ProbComp.eval (runKdf n (fun req : Empty × List Bool => nomatch req.1)
            (liftKdfOnly (A n (encPair encBits encBits
              (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n))))
            [] [] ())).bind fun res => PMF.pure res.1) =
        ((ProbComp.eval (runKdf n (fun req : Empty × List Bool => nomatch req.1)
          (liftKdfOnly (A n (encPair encBits encBits
            (prfOracle hmac (inLen n) kIdx (didInput ctxDid normId n), publicAux n))))
          [] [] ())).bind fun res => PMF.pure res.1) := PMF.bind_const _ _
    simp only [prog, hklen, beq_self_eq_true, ↓reduceIte]
    rw [hconst]
    simpa only [PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def] using hfst.symm
  rw [← hreal_eq, ← hmid_eq] at hdec
  have htri :
      (enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId
          publicAux A n : ℝ) ≤
      (Game.advantage
        (ProbComp.eval
          (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
            A n))
        (ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n))
        (ProbComp.eval (enumIdealGame outLen publicAux A n)) : ℝ) := by
    exact_mod_cast Game.advantage_triangle
      (ProbComp.eval
        (enumRealGame inLen hmac passphraseDist saltLookup paramsLookup ctxDid normId publicAux
          A n))
      (ProbComp.eval (enumDecoupledGame inLen hmac ctxDid normId publicAux A n))
      (ProbComp.eval (enumIdealGame outLen publicAux A n))
  have hprf_eq :=
    enum_decoupled_prf_advantage_eq inLen outLen hmac ctxDid normId publicAux A n hdin hhmacLen
  rw [hprf_eq] at htri
  linarith

/-- **Theorem 1 (Asymptotic Enumeration Resistance)**:
Under `Argon2idOneWay` and `PseudorandomFunctionOver inLen outLen hmac` (with poly-time
public parameters), every uniform strict oracle-PPT adversary `A` has negligible enumeration
advantage in both distinguishing and hidden-bit guessing forms. -/
theorem theorem_enumeration_resistance_negligible
    (inLen outLen : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (ctxDid normId publicAux : ℕ → List Bool)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hsalt : ComputableInPolyTime saltLookup encUnary encBits)
    (hparams : ComputableInPolyTime paramsLookup encUnary encArgon2Params)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hpub : ComputableInPolyTime publicAux encUnary encBits)
    (hdin : ∀ n, (didInput ctxDid normId n).length = inLen n)
    (hOW : Argon2idOneWay passphraseDist saltLookup paramsLookup)
    (hPRF : PseudorandomFunctionOver inLen outLen hmac)
    (A : EnumAdversary) (hA : IsOraclePPT encBool A) :
    Negligible
      (enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId
        publicAux A) ∧
    Negligible
      (enumGuessingAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup
        ctxDid normId publicAux A) := by
  have houtLen : ComputableInPolyTime outLen encUnary encUnary := hPRF.outLen_polyTime hinLen
  have hD_ppt : IsOraclePPT encBool (enumToPrfDistinguisher outLen ctxDid normId publicAux A) :=
    isOraclePPT_enumToPrfDistinguisher houtLen hctx hnorm hpub hA
  have hI_ppt : IsOraclePPT encBits
      (enumToArgonInverter inLen hmac saltLookup paramsLookup ctxDid normId publicAux A) :=
    isOraclePPT_enumToArgonInverter hinLen hPRF.polyTime hsalt hparams hctx hnorm hpub hA
  have hOW_neg := hOW _ hI_ppt
  have hPRF_neg := hPRF.secure _ hD_ppt
  obtain ⟨c, d, hqb⟩ := hA.query_bounds
  have houtPoly : PolynomiallyBounded outLen := by
    obtain ⟨c1, d1, h1⟩ := houtLen.polyBounded_length.exists_le
    refine PolynomiallyBounded.of_forall_le c1 d1 fun n => ?_
    simpa only [length_encUnary_eq] using h1 n
  have hpubPoly : PolynomiallyBounded (fun n => (publicAux n).length) := by
    obtain ⟨c2, d2, h2⟩ := hpub.polyBounded_length.exists_le
    refine PolynomiallyBounded.of_forall_le c2 d2 fun n => ?_
    simpa only [length_encUnary_eq, length_encBits_eq] using h2 n
  let Q : ℕ → ℕ := fun n => c * (n + 2 * outLen n + 2 + (publicAux n).length + 2) ^ d
  have hQ_poly : PolynomiallyBounded Q := by
    have hlin : PolynomiallyBounded (fun n => n + 2 * outLen n + 2 + (publicAux n).length + 2) :=
      (((PolynomiallyBounded.id.add ((PolynomiallyBounded.const 2).mul houtPoly)).add
        (PolynomiallyBounded.const 2)).add hpubPoly).add (PolynomiallyBounded.const 2)
    exact (PolynomiallyBounded.const c).mul (hlin.pow d)
  have herr_neg : Negligible (fun n => (Q n : ℝ≥0) / 2 ^ n) :=
    negligible_poly_div_two_pow hQ_poly
  have hsum_neg := (hOW_neg.add_fun hPRF_neg).add_fun herr_neg
  have hadv_neg : Negligible
      (enumAdvantage inLen outLen hmac passphraseDist saltLookup paramsLookup ctxDid normId
        publicAux A) := by
    refine negligible_of_le hsum_neg fun n => ?_
    refine theorem_enumeration_resistance inLen outLen hmac passphraseDist saltLookup paramsLookup
      ctxDid normId publicAux A n (Q n) (hdin n) hPRF.length_eq fun didStar hlen => ?_
    have hbound := (hqb n (encPair encBits encBits (didStar, publicAux n))).1
    refine hbound.mono ?_
    have hlen_inp : (encPair encBits encBits (didStar, publicAux n)).length ≤
        2 * outLen n + 2 + (publicAux n).length := by
      simp only [length_encPair, encBits, Function.Embedding.refl_apply]
      lia
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by lia) d)
  refine ⟨hadv_neg, negligible_of_le hadv_neg fun n => ?_⟩
  rw [enumAdvantage_eq_two_mul_enumGuessingAdvantage]
  have : (1 : ℝ≥0) ≤ 2 := by norm_num
  simpa using mul_le_mul_of_nonneg_right this (zero_le : (0 : ℝ≥0) ≤ _)

end Papers.arxiv_2603_02690
