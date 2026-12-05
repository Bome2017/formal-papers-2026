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

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.MinEntropy
public import Papers.arxiv_2603_02690.KDFOracle
public import Papers.arxiv_2603_02690.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.Negligible

/-!
# Two-Stage KDF Decoupling and Argon2id One-Wayness Reduction

This module establishes the shared two-stage KDF decoupling theorem for VA-DAR
(`arXiv:2603.02690`, Sections 5, 10, and 11), proving that replacing domain-separated keys
`K_idx = HKDF(K_lookup, "va-dar:discovery:index")` and
`K_reg = HKDF(K_lookup, "va-dar:registry:auth")` (derived from `K_lookup = Argon2id(P, salt,
params)`) with independent uniform `n`-bit keys changes any `Q`-query protocol game by at most:
1. the Argon2id inversion advantage of an explicit monitor inverter plus `Q / 2^n`
   (`kdf_decoupling_advantage_le`), and
2. `Q · 2^(-μ) + Q / 2^n` whenever the passphrase distribution has min-entropy at least `μ`
   (`kdf_decoupling_advantage_le_minEntropy`).

## Main definitions

- `Papers.arxiv_2603_02690.hkdfTargetCache`, `hkdfHitsRoot`: domain-separated HKDF target
  entries for `(discoveryIndexInfo, registryAuthInfo)`.
- `Papers.arxiv_2603_02690.ArgonInverter`, `argon2idInversionGame`, `argon2idOwAdvantage`,
  `Argon2idOneWay`: the memory-hard KDF one-wayness game and asymptotic assumption.
- `Papers.arxiv_2603_02690.kdfMonitorHandler`, `runKdfMonitor`: open oracle handler
  forwarding `Argon2id` queries to an external oracle and extracting any preimage hitting
  the challenge digest.

## Main results

- `Papers.arxiv_2603_02690.uniformList_hkdfTarget_hit_le`: hitting either domain-separated
  HKDF query for a hidden uniform `n`-bit lookup key has probability at most `cH.length / 2^n`.
- `Papers.arxiv_2603_02690.minEntropy_argon_hit_le`: hitting a passphrase with min-entropy
  `≥ μ` via independent `Argon2id` queries has probability at most `cA.length · 2^(-μ)`.
- `Papers.arxiv_2603_02690.monitor_wins_of_argonHit`: any `Argon2id` target query yields an
  inversion win with exact coefficient `1`.
- `Papers.arxiv_2603_02690.kdf_decoupling_advantage_le` and
  `Papers.arxiv_2603_02690.kdf_decoupling_advantage_le_minEntropy`: master KDF decoupling
  bounds used by Theorem 1, Theorem 2 Model (D), and Option A.
- `Papers.arxiv_2603_02690.negligible_poly_div_two_pow`: `Q(n) / 2^n` is `Negligible`.
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Query-list hitting bounds (uniform lookup key and min-entropy passphrase) -/

/-- The domain-separated `HKDF` target entries
`[(encHkdfQuery (k, discoveryIndexInfo), kIdx), (encHkdfQuery (k, registryAuthInfo), kReg)]`. -/
@[expose] def hkdfTargetCache (kLookup kIdx kReg : List Bool) : KdfCache :=
  [(encHkdfQuery (kLookup, discoveryIndexInfo), kIdx),
   (encHkdfQuery (kLookup, registryAuthInfo), kReg)]

/-- Boolean predicate testing whether an `HKDF` cache contains either domain-separated
derivation query for `kLookup`. -/
@[expose] def hkdfHitsRoot (kLookup : List Bool) (cH : KdfCache) : Bool :=
  cH.any fun p =>
    (p.1 == encHkdfQuery (kLookup, discoveryIndexInfo)) ||
    (p.1 == encHkdfQuery (kLookup, registryAuthInfo))

private theorem hkdfTarget_lookup_isSome (kLookup kIdx kReg q : List Bool) :
    ((hkdfTargetCache kLookup kIdx kReg).lookup q).isSome =
      ((q == encHkdfQuery (kLookup, discoveryIndexInfo)) ||
       (q == encHkdfQuery (kLookup, registryAuthInfo))) := by
  simp only [hkdfTargetCache, List.lookup]
  cases q == encHkdfQuery (kLookup, discoveryIndexInfo) <;>
    cases q == encHkdfQuery (kLookup, registryAuthInfo) <;> rfl

/-- Any fixed cache `cH` hits `hkdfHitsRoot kLookup` on at most `cH.length` distinct values
of `kLookup`, so under a uniform `n`-bit `kLookup` the hit probability is at most
`cH.length / 2^n`. -/
theorem uniformList_hkdfTarget_hit_le (n : ℕ) (cH : KdfCache) :
    ((BitString.uniformList n).bind fun kLookup =>
      PMF.pure (hkdfHitsRoot kLookup cH)) true ≤
    (cH.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  classical
  let candSet : Finset (List Bool) := (cH.map fun p => unframe p.1).toFinset
  have hcard : candSet.card ≤ cH.length :=
    (List.toFinset_card_le _).trans (by simp)
  rw [PMF.bind_apply]
  have hbound := Probability.PMF.tsum_mul_le_card_mul_add (BitString.uniformList n)
    (ε := (1 : ℝ≥0∞) / 2 ^ n) (BitString.uniformList_apply_le n) candSet
    (f := fun kLookup => (PMF.pure (hkdfHitsRoot kLookup cH)) true) (B := 0) (fun kLookup => by
      by_cases hmem : kLookup ∈ candSet
      · simp only [hmem, ↓reduceIte, add_zero]; exact PMF.coe_le_one _ _
      · simp only [hmem, ↓reduceIte, add_zero]
        have hfalse : hkdfHitsRoot kLookup cH = false := by
          rw [hkdfHitsRoot, List.any_eq_false]
          intro p hp
          simp only [Bool.or_eq_true, beq_iff_eq, not_or]
          constructor <;> intro heq
          · apply hmem
            rw [List.mem_toFinset, List.mem_map]
            exact ⟨p, hp, by rw [heq, encHkdfQuery_apply, unframe_encPair_encBits]⟩
          · apply hmem
            rw [List.mem_toFinset, List.mem_map]
            exact ⟨p, hp, by rw [heq, encHkdfQuery_apply, unframe_encPair_encBits]⟩
        rw [hfalse, PMF.pure_apply]; simp)
  rw [add_zero] at hbound
  exact hbound.trans (by gcongr)

/-- Under a passphrase distribution `dP` with min-entropy at least `μ`, any independent
`Argon2id` cache `cA` hits `encArgonQuery (P, salt, params)` with probability at most
`cA.length · 2^(-μ)`. -/
theorem minEntropy_argon_hit_le (dP : PMF (List Bool)) {μ : ℝ}
    (hμ : μ ≤ Cslib.Probability.PMF.minEntropy dP)
    (salt : List Bool) (params : Argon2Params) (cA : KdfCache) :
    ((dP.bind fun passphrase =>
      PMF.pure (cA.lookup (encArgonQuery (passphrase, salt, params))).isSome) true).toReal ≤
    (cA.length : ℝ) * 2 ^ (-μ) := by
  classical
  let candSet : Finset (List Bool) := (cA.map fun p => (decArgonQuery.decode p.1).1).toFinset
  have hcard : candSet.card ≤ cA.length :=
    (List.toFinset_card_le _).trans (by simp)
  have hmass : ∀ p, dP p ≤ ENNReal.ofReal (2 ^ (-μ)) := fun p =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr
      ((Cslib.Probability.PMF.le_minEntropy_iff dP).mp hμ p)
  have hbound := Probability.PMF.tsum_mul_le_card_mul_add dP hmass candSet
    (f := fun passphrase =>
      (PMF.pure (cA.lookup (encArgonQuery (passphrase, salt, params))).isSome) true) (B := 0)
    (fun passphrase => by
      by_cases hmem : passphrase ∈ candSet
      · simp only [hmem, ↓reduceIte, add_zero]; exact PMF.coe_le_one _ _
      · simp only [hmem, ↓reduceIte, add_zero]
        have hnone : cA.lookup (encArgonQuery (passphrase, salt, params)) = none := by
          cases hlu : cA.lookup (encArgonQuery (passphrase, salt, params)) with
          | none => rfl
          | some v =>
              exfalso; apply hmem
              rw [List.mem_toFinset, List.mem_map]
              refine ⟨(encArgonQuery (passphrase, salt, params), v),
                mem_of_lookup_eq_some hlu, ?_⟩
              simp [decArgonQuery.decode_enc]
        rw [hnone, Option.isSome_none, PMF.pure_apply]; simp)
  rw [add_zero, ← PMF.bind_apply] at hbound
  have hne_top : (candSet.card : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-μ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  calc _ ≤ ((candSet.card : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-μ))).toReal :=
        ENNReal.toReal_mono hne_top hbound
    _ = (candSet.card : ℝ) * 2 ^ (-μ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    _ ≤ (cA.length : ℝ) * 2 ^ (-μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-! ### Argon2id One-Wayness Game and Explicit Inverter Reduction -/

/-- An oracle-PPT inverter for the memory-hard password KDF `Argon2id` receives the unary
security parameter `n` and target digest `K_lookup`, queries `O_Argon` on channel `Unit`,
and outputs a candidate passphrase `P'`. -/
abbrev ArgonInverter := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- The Argon2id one-wayness (inversion) game in the ideal memory-hard KDF model:
sample `P ← passphraseDist n` and `K_lookup = O_Argon(P, saltLookup n, paramsLookup n)`,
run `inverter n K_lookup` with oracle access to `O_Argon`, and accept iff
`O_Argon(P', saltLookup n, paramsLookup n) = K_lookup`. -/
@[expose] noncomputable def argon2idInversionGame
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (inverter : ArgonInverter) (n : ℕ) : ProbComp Bool := do
  let passphrase ← passphraseDist n
  let targetKey ← BitString.sampleList n
  let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
  let out ← ((inverter n targetKey).runState
    (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
    [(qStar, targetKey)]
  let qCand := encArgonQuery (out.1, saltLookup n, paramsLookup n)
  let check ← memoize (fun _ => BitString.sampleList n) qCand out.2
  return check.1 == targetKey

/-- Expansion of `argon2idInversionGame` into its sampling, inverter execution, and verification
steps. -/
theorem argon2idInversionGame_eq
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (inverter : ArgonInverter) (n : ℕ) :
    argon2idInversionGame passphraseDist saltLookup paramsLookup inverter n = do
      let passphrase ← passphraseDist n
      let targetKey ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let out ← ((inverter n targetKey).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        [(qStar, targetKey)]
      let qCand := encArgonQuery (out.1, saltLookup n, paramsLookup n)
      let check ← memoize (fun _ => BitString.sampleList n) qCand out.2
      return check.1 == targetKey := rfl

/-- Concrete one-wayness advantage `Adv^ow_Argon2id` of `inverter` at security parameter `n`. -/
@[expose] noncomputable def argon2idOwAdvantage
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (inverter : ArgonInverter) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval
    (argon2idInversionGame passphraseDist saltLookup paramsLookup inverter n))

/-- `argon2idOwAdvantage` equals the success probability of `argon2idInversionGame`. -/
theorem argon2idOwAdvantage_eq
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (inverter : ArgonInverter) (n : ℕ) :
    argon2idOwAdvantage passphraseDist saltLookup paramsLookup inverter n =
      Game.succProbability (ProbComp.eval
        (argon2idInversionGame passphraseDist saltLookup paramsLookup inverter n)) := rfl

/-- Asymptotic one-wayness of the ideal memory-hard KDF `Argon2id` against every uniform
oracle-PPT inverter. -/
@[expose] def Argon2idOneWay
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params) : Prop :=
  ∀ inverter : ArgonInverter, IsOraclePPT encBits inverter →
    Negligible (argon2idOwAdvantage passphraseDist saltLookup paramsLookup inverter)

/-- Open handler simulating `(O_Argon, O_HKDF, extra)` inside `argon2idInversionGame`:
forwards every `Argon2id` query to the external `Unit` oracle, checks whether any queried
`(P', saltLookup, paramsLookup)` hashes to `targetKey`, and simulates `O_HKDF` and `extra`
locally. -/
@[expose] noncomputable def kdfMonitorHandler {ExtraOp ExtraState : Type} (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (req : (Bool ⊕ ExtraOp) × List Bool) :
    StateT (Option (List Bool) × KdfCache × ExtraState) (WordOracleComp Unit) (List Bool) :=
  fun ⟨found, cH, e⟩ =>
    match req.1 with
    | .inl false => do
        let v ← ProbOracleComp.query ((), req.2)
        let decoded := decArgonQuery.decode req.2
        let hit := (encArgonQuery (decoded.1, salt, params) == req.2) && (v == targetKey)
        let found' := if hit then some decoded.1 else found
        return (v, found', cH, e)
    | .inl true => do
        let (v, cH') ← ProbOracleComp.sample (memoize (fun _ => BitString.sampleList n) req.2 cH)
        return (v, found, cH', e)
    | .inr op => do
        let (v, e') ← ProbOracleComp.sample (extra (op, req.2) e)
        return (v, found, cH, e')

/-- Run `prog` against `kdfMonitorHandler` and return any extracted passphrase preimage. -/
@[expose] noncomputable def runKdfMonitor {ExtraOp ExtraState α : Type} (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (e0 : ExtraState) :
    WordOracleComp Unit (List Bool) := do
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (kdfMonitorHandler n salt params targetKey extra))
    prog).run (none, [], e0)
  return out.2.1.getD []

/-- Expansion of `runKdfMonitor` via `kdfMonitorHandler`. -/
theorem runKdfMonitor_eq {ExtraOp ExtraState α : Type} (n : ℕ)
    (salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (e0 : ExtraState) :
    runKdfMonitor n salt params targetKey extra prog e0 = do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (kdfMonitorHandler n salt params targetKey extra))
        prog).run (none, [], e0)
      return out.2.1.getD [] := rfl

private theorem monitor_couple {ExtraOp ExtraState α : Type} (n : ℕ)
    (passphrase salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α)
    (cA cH : KdfCache) (e : ExtraState) (b : Bool) (found : Option (List Bool)) :
    (cA.lookup (encArgonQuery (passphrase, salt, params)) = none) →
    (b = true → found.isSome = true) →
    (∀ p', found = some p' →
      ((cA ++ [(encArgonQuery (passphrase, salt, params), targetKey)]).lookup
        (encArgonQuery (p', salt, params))) = some targetKey) →
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (chanProgHandler n extra false
          [(encArgonQuery (passphrase, salt, params), targetKey)])) prog).run
          (cA, cH, e, b)).toOuterMeasure {x | x.2.2.2.2 = true} ≤
    (ProbComp.eval ((((OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (kdfMonitorHandler n salt params targetKey extra))
      prog).run (found, cH, e)).runState
      (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        (cA ++ [(encArgonQuery (passphrase, salt, params), targetKey)]))).toOuterMeasure
      {y | ∃ p', y.1.2.1 = some p' ∧
        y.2.lookup (encArgonQuery (p', salt, params)) = some targetKey} := by
  set qStar := encArgonQuery (passphrase, salt, params)
  induction prog using OracleComp.induction generalizing cA cH e b found with
  | pure a =>
      intro _ hbf hinv
      simp only [OracleComp.run_interpret_pure, ProbOracleComp.runState_pure,
        StateT.run_pure, ProbComp.eval_pure, Probability.PMF.monad_pure_eq_pure,
        PMF.toOuterMeasure_pure_apply]
      by_cases hb : b = true
      · have hf := hbf hb
        cases hfe : found with
        | none => simp [hfe] at hf
        | some p' =>
            have hlu := hinv p' hfe
            simp [hb, hlu]
      · simp [hb]
  | query_bind q cont ih =>
      intro hdisj hbf hinv
      cases q with
      | inl k =>
          simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
            OracleComp.run_interpret_query, OracleComp.sumHandler, StateT.lift,
            ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
            ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
            ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_unifFin,
            ProbComp.unifOracle, Probability.PMF.monad_bind_eq_bind,
            Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.toOuterMeasure_bind_apply]
          exact tsum_le_tsum fun x =>
            mul_le_mul_of_nonneg_left (ih x cA cH e b found hdisj hbf hinv) zero_le
      | inr req =>
          rcases req with ⟨op, arg⟩
          cases op with
          | inl ch =>
              cases ch with
              | false =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler_inl,
                    kdfMonitorHandler, getChan_false, setChan_false, ↓reduceIte,
                    ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
                    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
                    ProbComp.eval_bind, ProbComp.eval_pure,
                    Probability.PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
                  simp only [StateT.run, ProbComp.eval_memoize, BitString.eval_sampleList]
                  by_cases hq : arg = qStar
                  · subst hq
                    have hlu_sing : ([(qStar, targetKey)] : KdfCache).lookup qStar =
                        some targetKey := by simp [List.lookup]
                    have happ : (cA ++ [(qStar, targetKey)]).lookup qStar = some targetKey := by
                      rw [lookup_append_of_none hdisj]; exact hlu_sing
                    have hdec : decArgonQuery.decode qStar = (passphrase, salt, params) :=
                      decArgonQuery.decode_enc _
                    simp only [hlu_sing, memoize_of_some _ _ _ _ happ,
                      Probability.PMF.monad_pure_eq_pure, PMF.pure_bind]
                    have hhit : (encArgonQuery ((decArgonQuery.decode qStar).1, salt, params) ==
                        qStar && targetKey == targetKey) = true := by
                      simp [hdec, qStar]
                    simp only [hhit, ↓reduceIte]
                    exact ih targetKey cA cH e true (some (decArgonQuery.decode qStar).1)
                      hdisj (fun _ => rfl) fun p' hp' => by
                        injection hp' with hp'
                        rw [← hp', hdec]; exact happ
                  · have hlu_sing : ([(qStar, targetKey)] : KdfCache).lookup arg = none := by
                      simp [List.lookup, beq_false_of_ne hq]
                    rw [hlu_sing]
                    cases hc : cA.lookup arg with
                    | some v =>
                        have happ := lookup_append_of_some (l₂ := [(qStar, targetKey)]) hc
                        simp only [memoize_of_some _ _ _ _ hc, memoize_of_some _ _ _ _ happ,
                          Probability.PMF.monad_pure_eq_pure, PMF.bind_map, PMF.pure_bind,
                          Function.comp_def]
                        set hit := (encArgonQuery ((decArgonQuery.decode arg).1, salt, params) ==
                          arg) && (v == targetKey)
                        refine ih v cA cH e b
                          (if hit then some (decArgonQuery.decode arg).1 else found)
                          hdisj ?_ ?_
                        · intro hb; split_ifs <;> [rfl; exact hbf hb]
                        · intro p' hp'
                          split_ifs at hp' with hhit
                          · injection hp' with hp'; subst hp'
                            simp only [hit, Bool.and_eq_true, beq_iff_eq] at hhit
                            rw [hhit.1, happ, hhit.2]
                          · exact hinv p' hp'
                    | none =>
                        have happ : (cA ++ [(qStar, targetKey)]).lookup arg = none := by
                          rw [lookup_append_of_none hc]; exact hlu_sing
                        simp only [memoize_of_none _ _ _ hc, memoize_of_none _ _ _ happ,
                          Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
                          PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
                          PMF.toOuterMeasure_bind_apply]
                        refine tsum_le_tsum fun v => mul_le_mul_of_nonneg_left ?_ zero_le
                        have hdisj' : ((arg, v) :: cA).lookup qStar = none := by
                          simp [List.lookup, beq_false_of_ne (Ne.symm hq), hdisj]
                        set hit := (encArgonQuery ((decArgonQuery.decode arg).1, salt, params) ==
                          arg) && (v == targetKey)
                        refine ih v ((arg, v) :: cA) cH e b
                          (if hit then some (decArgonQuery.decode arg).1 else found)
                          hdisj' ?_ ?_
                        · intro hb; split_ifs <;> [rfl; exact hbf hb]
                        · intro p' hp'
                          split_ifs at hp' with hhit
                          · injection hp' with hp'; subst hp'
                            simp only [hit, Bool.and_eq_true, beq_iff_eq] at hhit
                            rw [hhit.1]; simp [hhit.2]
                          · have hprev := hinv p' hp'
                            have hne : encArgonQuery (p', salt, params) ≠ arg := fun heq => by
                              rw [heq, happ] at hprev; cases hprev
                            simp only [List.cons_append, List.lookup, beq_false_of_ne hne, hprev]
              | true =>
                  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                    OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler_inl,
                    kdfMonitorHandler, getChan_true, setChan_true, Bool.true_eq_false, ↓reduceIte,
                    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift,
                    StateT.run_pure, ProbComp.eval_bind,
                    ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
                    Probability.PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind,
                    PMF.pure_bind, Function.comp_def, PMF.toOuterMeasure_bind_apply]
                  exact tsum_le_tsum fun r =>
                    mul_le_mul_of_nonneg_left (ih r.1 cA r.2 e b found hdisj hbf hinv) zero_le
          | inr eop =>
              simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
                OracleComp.run_interpret_query, OracleComp.sumHandler, chanProgHandler_inr,
                kdfMonitorHandler, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
                ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                ProbComp.eval_bind, ProbComp.eval_pure,
                Probability.PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind,
                PMF.pure_bind, Function.comp_def, PMF.toOuterMeasure_bind_apply]
              exact tsum_le_tsum fun r =>
                mul_le_mul_of_nonneg_left (ih r.1 cA cH r.2 b found hdisj hbf hinv) zero_le

/-- Soundness of `runKdfMonitor`: whenever `prog` queries `qStar` on the `Argon2id` channel
in the `[(qStar, targetKey)]`-seeded run, `runKdfMonitor` extracts a valid preimage whose
cached `Argon2id` digest equals `targetKey`. -/
theorem monitor_wins_of_argonHit {ExtraOp ExtraState α : Type} (n : ℕ)
    (passphrase salt : List Bool) (params : Argon2Params) (targetKey : List Bool)
    (extra : ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : WordOracleComp (Bool ⊕ ExtraOp) α) (e0 : ExtraState) :
    let qStar := encArgonQuery (passphrase, salt, params)
    let argonRun :=
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanProgHandler n extra false [(qStar, targetKey)])) prog).run ([], [], e0, false)
    let invExp : ProbComp Bool := do
      let out ← ((runKdfMonitor n salt params targetKey extra prog e0).runState
        (fun req : Unit × List Bool => memoize (fun _ => BitString.sampleList n) req.2)).run
        [(qStar, targetKey)]
      let qCand := encArgonQuery (out.1, salt, params)
      let check ← memoize (fun _ => BitString.sampleList n) qCand out.2
      return check.1 == targetKey
    argonRun.toOuterMeasure {x | x.2.2.2.2 = true} ≤ (ProbComp.eval invExp) true := by
  intro qStar argonRun invExp
  have hmain := monitor_couple n passphrase salt params targetKey extra prog [] [] e0 false none
    rfl (by simp) (by simp)
  simp only [List.nil_append] at hmain
  refine hmain.trans ?_
  dsimp only [invExp, runKdfMonitor]
  simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_memoize, BitString.eval_sampleList,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : ∃ p', y.1.2.1 = some p' ∧
      y.2.lookup (encArgonQuery (p', salt, params)) = some targetKey
  · rw [Set.indicator_of_mem hy]
    obtain ⟨p', hp', hlu⟩ := hy
    simp [hp', memoize_of_some _ _ _ _ hlu, PMF.pure_bind, qStar]
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

/-! ### Shared KDF Decoupling Reduction Step -/

private noncomputable def kdfRealGame {ExtraOp ExtraState α : Type} (n : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool) : ProbComp Bool := do
  let passphrase ← passphraseDist n
  let kLookup ← BitString.sampleList n
  let kIdx ← BitString.sampleList n
  let kReg ← BitString.sampleList n
  let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
  let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
    [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
  return post kIdx kReg (res.1, res.2.2.2)

private noncomputable def kdfDecoupledGame {ExtraOp ExtraState α : Type} (n : ℕ)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool) : ProbComp Bool := do
  let kIdx ← BitString.sampleList n
  let kReg ← BitString.sampleList n
  let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
  return post kIdx kReg (res.1, res.2.2.2)

private noncomputable def kdfMidGame {ExtraOp ExtraState α : Type} (n : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool) : ProbComp Bool := do
  let passphrase ← passphraseDist n
  let kLookup ← BitString.sampleList n
  let kIdx ← BitString.sampleList n
  let kReg ← BitString.sampleList n
  let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
  let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [(qStar, kLookup)] [] (e0 kIdx kReg)
  return post kIdx kReg (res.1, res.2.2.2)

private noncomputable def argonHitProbVal {ExtraOp ExtraState α : Type} (n : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool) (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState) : ℝ≥0∞ :=
  ((ProbComp.eval (passphraseDist n)).bind fun passphrase =>
    (BitString.uniformList n).bind fun kLookup =>
      (BitString.uniformList n).bind fun kIdx =>
        (BitString.uniformList n).bind fun kReg =>
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
              (chanProgHandler n (extra kIdx kReg) false
                [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]))
            (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).map
              fun x => x.2.2.2.2) true

private theorem kdf_decoupling_split {ExtraOp ExtraState α : Type} (n Q : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool)
    (hq : ∀ kIdx kReg, (prog kIdx kReg).IsQueryBounded Q) :
    let realGame := kdfRealGame n passphraseDist saltLookup paramsLookup extra prog e0 post
    let decoupledGame := kdfDecoupledGame n extra prog e0 post
    (Game.advantage (ProbComp.eval realGame) (ProbComp.eval decoupledGame) : ℝ≥0∞) ≤
      argonHitProbVal n passphraseDist saltLookup paramsLookup extra prog e0 +
        (Q : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  intro realGame decoupledGame
  let argonHitProb := argonHitProbVal n passphraseDist saltLookup paramsLookup extra prog e0
  let midGame := kdfMidGame n passphraseDist saltLookup paramsLookup extra prog e0 post
  have hmid_eq : ProbComp.eval midGame = ProbComp.eval decoupledGame := by
    simp only [midGame, kdfMidGame, decoupledGame, kdfDecoupledGame, ProbComp.eval_bind,
      ProbComp.eval_pure, BitString.eval_sampleList]
    have hinner : ∀ passphrase : List Bool,
        ((BitString.uniformList n).bind fun kLookup =>
          (BitString.uniformList n).bind fun kIdx =>
            (BitString.uniformList n).bind fun kReg =>
              (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg)
                [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)] []
                (e0 kIdx kReg))).bind fun res => PMF.pure (post kIdx kReg (res.1, res.2.2.2))) =
        ((BitString.uniformList n).bind fun kIdx =>
          (BitString.uniformList n).bind fun kReg =>
            (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
              (e0 kIdx kReg))).bind fun res => PMF.pure (post kIdx kReg (res.1, res.2.2.2))) := by
      intro passphrase
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun kIdx _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun kReg _ => ?_
      have hpre := eval_bind_sample_argon_cons_eq n (extra kIdx kReg) (prog kIdx kReg)
        (encArgonQuery (passphrase, saltLookup n, paramsLookup n)) (cA := []) rfl []
        (e0 kIdx kReg)
      have hpost := congrArg (PMF.map fun r => post kIdx kReg (r.1, r.2.2)) hpre
      simpa only [PMF.map_bind, PMF.map_comp, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def] using hpost
    simp_rw [hinner]
    exact PMF.bind_const _ _
  rw [← hmid_eq]
  have hstep1 : Game.advantage (ProbComp.eval realGame) (ProbComp.eval midGame) ≤
      Game.succProbability
        ((ProbComp.eval (passphraseDist n)).bind fun passphrase =>
          (BitString.uniformList n).bind fun kLookup =>
            (BitString.uniformList n).bind fun kIdx =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg)
                  [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)] []
                  (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) := by
    simp only [realGame, kdfRealGame, midGame, kdfMidGame, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList]
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun passphrase => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun kLookup => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun kIdx => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ true fun kReg => ?_
    have hadv := advantage_runKdf_hkdf_program_le n (extra kIdx kReg)
      (hkdfTargetCache kLookup kIdx kReg) (prog kIdx kReg)
      [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]
      (e0 kIdx kReg) (post kIdx kReg)
    simp_rw [hkdfTarget_lookup_isSome] at hadv
    have hmut := Game.apply_true_le_of_advantage_le hadv
    simpa only [Game.coe_succProbability_ennreal, hkdfHitsRoot, ← PMF.bind_pure_comp,
      Function.comp_def] using hmut
  let cleanHkdfProb : ℝ≥0∞ :=
    ((BitString.uniformList n).bind fun kIdx =>
      (BitString.uniformList n).bind fun kReg =>
        (BitString.uniformList n).bind fun kLookup =>
          (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
            (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) true
  have hsplit :
      ((ProbComp.eval (passphraseDist n)).bind fun passphrase =>
        (BitString.uniformList n).bind fun kLookup =>
          (BitString.uniformList n).bind fun kIdx =>
            (BitString.uniformList n).bind fun kReg =>
              (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg)
                [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)] []
                (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) true ≤
      argonHitProb + cleanHkdfProb := by
    have hclean_const : cleanHkdfProb =
        ((ProbComp.eval (passphraseDist n)).bind fun _ =>
          (BitString.uniformList n).bind fun kLookup =>
            (BitString.uniformList n).bind fun kIdx =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) true := by
      dsimp only [cleanHkdfProb]
      rw [PMF.bind_const]
      congr 1
      have hswap1 :
          ((BitString.uniformList n).bind fun kIdx =>
            (BitString.uniformList n).bind fun kReg =>
              (BitString.uniformList n).bind fun kLookup =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) =
          ((BitString.uniformList n).bind fun kIdx =>
            (BitString.uniformList n).bind fun kLookup =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) :=
        PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _
      rw [hswap1, PMF.bind_comm]
    rw [hclean_const]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun passphrase _ => ?_
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun kLookup _ => ?_
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun kIdx _ => ?_
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun kReg _ => ?_
    let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
    have hub := (chanProg_identicalUntilBad n (extra kIdx kReg) false
      [(qStar, kLookup)]).bind_apply_le (prog kIdx kReg) ([], [], e0 kIdx kReg, false)
      (fun r => PMF.pure (hkdfHitsRoot kLookup r.2.2.1)) true
    have hleft :
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanProgHandler n (extra kIdx kReg) false [(qStar, kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).bind
          fun r => PMF.pure (hkdfHitsRoot kLookup r.2.2.1)) =
        ((ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [(qStar, kLookup)] []
          (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) := by
      have hmap := chanProg_map_eq_runKdf n (extra kIdx kReg) false [(qStar, kLookup)]
        (prog kIdx kReg) [] [] (e0 kIdx kReg) false (fun _ _ => rfl)
      simp only [getChan_false, getChan_true, setChan_false, List.nil_append,
        Bool.not_false] at hmap
      change ((_ : PMF (α × KdfCache × KdfCache × ExtraState × Bool)).bind
          (PMF.pure ∘ fun r => hkdfHitsRoot kLookup r.2.2.1)) = _
      rw [PMF.bind_pure_comp]
      have := congrArg (PMF.map fun x => hkdfHitsRoot kLookup x.2.1) hmap
      simpa only [PMF.map_comp, Function.comp_def] using this
    obtain ⟨hclean_map, _⟩ := chanClean_eq_runKdf_map n (extra kIdx kReg) false [(qStar, kLookup)]
      (prog kIdx kReg) [] [] (e0 kIdx kReg)
    have hright :
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanCleanHandler n (extra kIdx kReg) false [(qStar, kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).bind
          fun r => PMF.pure (hkdfHitsRoot kLookup r.2.2.1)) =
        ((ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
          (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) := by
      change ((_ : PMF (α × KdfCache × KdfCache × ExtraState × Bool)).bind
          (PMF.pure ∘ fun r => hkdfHitsRoot kLookup r.2.2.1)) = _
      rw [PMF.bind_pure_comp]
      have := congrArg (PMF.map fun x => hkdfHitsRoot kLookup x.2.2.1) hclean_map
      simpa only [PMF.map_comp, Function.comp_def] using this
    rw [hleft, hright, add_comm] at hub
    have hbad_as_map :
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanProgHandler n (extra kIdx kReg) false [(qStar, kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).toOuterMeasure
            {x | x.2.2.2.2 = true}) =
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanProgHandler n (extra kIdx kReg) false [(qStar, kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).map fun x => x.2.2.2.2) true := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x.2.2.2.2 = true <;> simp [hx]
    rwa [hbad_as_map] at hub
  have hclean_le : cleanHkdfProb ≤ (Q : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
    dsimp only [cleanHkdfProb]
    refine Probability.PMF.bind_apply_le_on_support _ fun kIdx _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun kReg _ => ?_
    have hcomm :
        ((BitString.uniformList n).bind fun kLookup =>
          (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
            (e0 kIdx kReg))).map fun r => hkdfHitsRoot kLookup r.2.2.1) =
        (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
          (e0 kIdx kReg))).bind fun r =>
            (BitString.uniformList n).bind fun kLookup =>
              PMF.pure (hkdfHitsRoot kLookup r.2.2.1) := by
      simp_rw [← PMF.bind_pure_comp]
      rw [PMF.bind_comm]
      rfl
    rw [hcomm]
    refine Probability.PMF.bind_apply_le_on_support _ fun r hr => ?_
    have hlen := (cache_length_le_of_isQueryBounded n (extra kIdx kReg) (hq kIdx kReg)
      [] [] (e0 kIdx kReg) r hr).2
    simp only [List.length_nil, zero_add] at hlen
    exact (uniformList_hkdfTarget_hit_le n r.2.2.1).trans (by gcongr)
  calc (Game.advantage (ProbComp.eval realGame) (ProbComp.eval midGame) : ℝ≥0∞)
      ≤ _ := by
          have := ENNReal.coe_le_coe.mpr hstep1
          rwa [Game.coe_succProbability_ennreal] at this
    _ ≤ argonHitProb + cleanHkdfProb := hsplit
    _ ≤ argonHitProb + (Q : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := add_le_add le_rfl hclean_le

/-! ### Master KDF Decoupling Theorems -/

/-- **Master KDF Decoupling Theorem (One-Wayness Form)**:
Replacing domain-separated `(K_idx, K_reg)` derived from `(O_Argon, O_HKDF)` by independent
uniform `n`-bit keys changes any `Q`-query protocol game by at most the Argon2id inversion
advantage of the explicit monitor inverter plus `Q / 2^n`. -/
theorem kdf_decoupling_advantage_le {ExtraOp ExtraState α : Type} (n Q : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool)
    (hq : ∀ kIdx kReg, (prog kIdx kReg).IsQueryBounded Q) :
    let realGame : ProbComp Bool := do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
      return post kIdx kReg (res.1, res.2.2.2)
    let decoupledGame : ProbComp Bool := do
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
      return post kIdx kReg (res.1, res.2.2.2)
    let inverter : ArgonInverter := fun _ targetKey => do
      let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
      let kReg ← ProbOracleComp.sample (BitString.sampleList n)
      runKdfMonitor n (saltLookup n) (paramsLookup n) targetKey
        (extra kIdx kReg) (prog kIdx kReg) (e0 kIdx kReg)
    Game.advantage (ProbComp.eval realGame) (ProbComp.eval decoupledGame) ≤
      argon2idOwAdvantage passphraseDist saltLookup paramsLookup inverter n +
        (Q : ℝ≥0) / 2 ^ n := by
  intro realGame decoupledGame inverter
  have hsplit := kdf_decoupling_split n Q passphraseDist saltLookup paramsLookup
    extra prog e0 post hq
  have hargon_le :
      argonHitProbVal n passphraseDist saltLookup paramsLookup extra prog e0 ≤
      (ProbComp.eval (argon2idInversionGame passphraseDist saltLookup paramsLookup inverter n))
        true := by
    dsimp only [argonHitProbVal, argon2idInversionGame, inverter]
    simp only [ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      StateT.run_bind, StateT.run_lift,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun passphrase _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun kLookup _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun kIdx _ => ?_
    refine Probability.PMF.bind_apply_mono_on_support _ true fun kReg _ => ?_
    have hmon := monitor_wins_of_argonHit n passphrase (saltLookup n) (paramsLookup n) kLookup
      (extra kIdx kReg) (prog kIdx kReg) (e0 kIdx kReg)
    have hbad_as_map :
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanProgHandler n (extra kIdx kReg) false
              [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).map fun x => x.2.2.2.2) true =
        (((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
            (chanProgHandler n (extra kIdx kReg) false
              [(encArgonQuery (passphrase, saltLookup n, paramsLookup n), kLookup)]))
          (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)).toOuterMeasure
            {x | x.2.2.2.2 = true}) := by
      rw [PMF.toOuterMeasure_apply, PMF.map_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : x.2.2.2.2 = true <;> simp [hx]
    rw [hbad_as_map]
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using hmon
  rw [← ENNReal.coe_le_coe]
  calc (Game.advantage (ProbComp.eval realGame) (ProbComp.eval decoupledGame) : ℝ≥0∞)
      ≤ _ := hsplit
    _ ≤ (ProbComp.eval (argon2idInversionGame passphraseDist saltLookup paramsLookup
          inverter n)) true + (Q : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) :=
        add_le_add hargon_le le_rfl
    _ = _ := by
        rw [ENNReal.coe_add, argon2idOwAdvantage, Game.coe_succProbability_ennreal]
        congr 1
        rw [ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ n ≠ 0), ENNReal.coe_natCast,
          ENNReal.coe_pow, ENNReal.coe_ofNat, mul_one_div]

/-- **Master KDF Decoupling Theorem (Min-Entropy Passphrase-Guessing Form)**:
When the passphrase distribution has min-entropy `H_∞(P) ≥ μ`, the KDF decoupling advantage
is bounded explicitly by `Q · 2^(-μ) + Q / 2^n`, directly capturing the memory-hard
brute-force passphrase-guessing baseline of Definition 1 and Theorem 1. -/
theorem kdf_decoupling_advantage_le_minEntropy {ExtraOp ExtraState α : Type} (n Q : ℕ)
    (passphraseDist : ℕ → ProbComp (List Bool))
    (saltLookup : ℕ → List Bool)
    (paramsLookup : ℕ → Argon2Params)
    (extra : List Bool → List Bool → ExtraOp × List Bool → StateT ExtraState ProbComp (List Bool))
    (prog : List Bool → List Bool → WordOracleComp (Bool ⊕ ExtraOp) α)
    (e0 : List Bool → List Bool → ExtraState)
    (post : List Bool → List Bool → α × ExtraState → Bool)
    (hq : ∀ kIdx kReg, (prog kIdx kReg).IsQueryBounded Q)
    {μ : ℝ} (hμ : μ ≤ Cslib.Probability.PMF.minEntropy (ProbComp.eval (passphraseDist n))) :
    let realGame : ProbComp Bool := do
      let passphrase ← passphraseDist n
      let kLookup ← BitString.sampleList n
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg)
        [(qStar, kLookup)] (hkdfTargetCache kLookup kIdx kReg) (e0 kIdx kReg)
      return post kIdx kReg (res.1, res.2.2.2)
    let decoupledGame : ProbComp Bool := do
      let kIdx ← BitString.sampleList n
      let kReg ← BitString.sampleList n
      let res ← runKdf n (extra kIdx kReg) (prog kIdx kReg) [] [] (e0 kIdx kReg)
      return post kIdx kReg (res.1, res.2.2.2)
    (Game.advantage (ProbComp.eval realGame) (ProbComp.eval decoupledGame) : ℝ) ≤
      (Q : ℝ) * 2 ^ (-μ) + (Q : ℝ) / 2 ^ n := by
  intro realGame decoupledGame
  have hsplit := kdf_decoupling_split n Q passphraseDist saltLookup paramsLookup
    extra prog e0 post hq
  have hargon_enn :
      argonHitProbVal n passphraseDist saltLookup paramsLookup extra prog e0 ≤
      ENNReal.ofReal ((Q : ℝ) * 2 ^ (-μ)) := by
    have hclean_argon :
        argonHitProbVal n passphraseDist saltLookup paramsLookup extra prog e0 ≤
        ((ProbComp.eval (passphraseDist n)).bind fun passphrase =>
          (BitString.uniformList n).bind fun _ =>
            (BitString.uniformList n).bind fun kIdx =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r =>
                    (r.2.1.lookup
                      (encArgonQuery (passphrase, saltLookup n, paramsLookup n))).isSome) true := by
      dsimp only [argonHitProbVal]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun passphrase _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ true fun kLookup _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ true fun kIdx _ => ?_
      refine Probability.PMF.bind_apply_mono_on_support _ true fun kReg _ => ?_
      let qStar := encArgonQuery (passphrase, saltLookup n, paramsLookup n)
      have hbad := (chanProg_identicalUntilBad n (extra kIdx kReg) false
        [(qStar, kLookup)]).bad_eq (prog kIdx kReg) ([], [], e0 kIdx kReg, false)
      obtain ⟨hcm, hcs⟩ := chanClean_eq_runKdf_map n (extra kIdx kReg) false [(qStar, kLookup)]
        (prog kIdx kReg) [] [] (e0 kIdx kReg)
      have hmap_to_om : ∀ (ν : PMF (α × KdfCache × KdfCache × ExtraState × Bool)),
          (ν.map fun x => x.2.2.2.2) true = ν.toOuterMeasure {x | x.2.2.2.2 = true} := fun ν => by
        rw [PMF.map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : x.2.2.2.2 = true <;> simp [hx]
      rw [hmap_to_om, hbad]
      set μ := (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (chanCleanHandler n (extra kIdx kReg) false [(qStar, kLookup)]))
        (prog kIdx kReg)).run ([], [], e0 kIdx kReg, false)
      rw [← hcm, PMF.map_comp, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hmem : x ∈ μ.support
      · by_cases hx : x.2.2.2.2 = true
        · obtain ⟨p, hp, hhit⟩ := hcs x hmem hx
          simp only [getChan_false] at hp
          simp only [List.lookup] at hhit
          have hpeq : p.1 = qStar := by
            cases hbeq : p.1 == qStar
            · simp [hbeq] at hhit
            · exact eq_of_beq hbeq
          have his : (x.2.1.lookup qStar).isSome = true := by
            have hmem_key : ∀ {l : KdfCache} {q : List Bool × List Bool},
                q ∈ l → q.1 = qStar → (l.lookup qStar).isSome = true := by
              intro l q hq hqe
              induction l with
              | nil => cases hq
              | cons hd tl ih =>
                  simp only [List.lookup]
                  cases hbeq : (qStar == hd.1)
                  · rcases List.mem_cons.mp hq with rfl | htl
                    · simp [hqe] at hbeq
                    · exact ih htl
                  · rfl
            exact hmem_key hp hpeq
          dsimp only [qStar] at his
          simp [hx, his]
        · simp [hx]
      · simp [(PMF.apply_eq_zero_iff μ x).mpr hmem]
    refine hclean_argon.trans ?_
    have hdrop :
        ((ProbComp.eval (passphraseDist n)).bind fun passphrase =>
          (BitString.uniformList n).bind fun _ =>
            (BitString.uniformList n).bind fun kIdx =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r =>
                    (r.2.1.lookup
                      (encArgonQuery (passphrase, saltLookup n, paramsLookup n))).isSome) =
        ((BitString.uniformList n).bind fun kIdx =>
          (BitString.uniformList n).bind fun kReg =>
            (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
              (e0 kIdx kReg))).bind fun r =>
                (ProbComp.eval (passphraseDist n)).bind fun passphrase =>
                  PMF.pure (r.2.1.lookup
                    (encArgonQuery (passphrase, saltLookup n, paramsLookup n))).isSome) := by
      have h1 : ∀ passphrase : List Bool,
          ((BitString.uniformList n).bind fun _ =>
            (BitString.uniformList n).bind fun kIdx =>
              (BitString.uniformList n).bind fun kReg =>
                (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                  (e0 kIdx kReg))).map fun r =>
                    (r.2.1.lookup
                      (encArgonQuery (passphrase, saltLookup n, paramsLookup n))).isSome) =
          ((BitString.uniformList n).bind fun kIdx =>
            (BitString.uniformList n).bind fun kReg =>
              (ProbComp.eval (runKdf n (extra kIdx kReg) (prog kIdx kReg) [] []
                (e0 kIdx kReg))).map fun r =>
                  (r.2.1.lookup
                    (encArgonQuery (passphrase, saltLookup n, paramsLookup n))).isSome) := fun _ =>
        PMF.bind_const _ _
      simp_rw [h1]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun kIdx _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun kReg _ => ?_
      simp_rw [← PMF.bind_pure_comp]
      rw [PMF.bind_comm]
      rfl
    rw [hdrop]
    refine Probability.PMF.bind_apply_le_on_support _ fun kIdx _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun kReg _ => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun r hr => ?_
    have hlen := (cache_length_le_of_isQueryBounded n (extra kIdx kReg) (hq kIdx kReg)
      [] [] (e0 kIdx kReg) r hr).1
    simp only [List.length_nil, zero_add] at hlen
    have hme := minEntropy_argon_hit_le (ProbComp.eval (passphraseDist n)) hμ
      (saltLookup n) (paramsLookup n) r.2.1
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr
      (hme.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)))
  have hne2 : (Q : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity))
  have htot := hsplit.trans (add_le_add hargon_enn le_rfl)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne2⟩) htot
  rw [ENNReal.coe_toReal, ENNReal.toReal_add ENNReal.ofReal_ne_top hne2,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    mul_one_div] at hreal
  exact hreal

/-! ### Negligibility of the random-oracle key-guessing error -/

/-- For any polynomially bounded query count `Q(n)`, the unqueried-key guessing error
`Q(n) / 2^n` is `Negligible` in the security parameter `n`. -/
theorem negligible_poly_div_two_pow {Q : ℕ → ℕ} (hQ : PolynomiallyBounded Q) :
    Negligible (fun n => (Q n : ℝ≥0) / 2 ^ n) := by
  have hgeom : Negligible (fun n => ((2 : ℝ≥0)⁻¹) ^ n) :=
    negligible_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  have hmul : Negligible (fun n => (Q n : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ n) :=
    Negligible.polynomiallyBounded_mul hgeom hQ
  refine negligible_of_le hmul fun n => ?_
  rw [div_eq_mul_inv, inv_pow]

end Papers.arxiv_2603_02690
