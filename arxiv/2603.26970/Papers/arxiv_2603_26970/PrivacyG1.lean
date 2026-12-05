module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "HFIPay:
   Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers",
   arXiv:2603.26970, https://arxiv.org/abs/2603.26970. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Papers.arxiv_2603_26970.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# HFIPay Enumeration Resistance (G1) — Section 5.2 (`prop:enum`)

Formalizes Definition (G1 Metadata-Conditioned Challenge) (`main.tex:715-737`), Proposition 5.1
(Enumeration Resistance, `prop:enum`, `main.tex:739-753`), and the naive direct-mapping contrast
(`main.tex:755`) of `arXiv:2603.26970`.

## Main definitions

* `Papers.arxiv_2603_26970.g1Branch`, `g1ChallengeGame`, `g1Advantage`: exact G1
  metadata-conditioned bit-guessing challenge and advantage $|\Pr[b' = b] - 1/2|$
  (`main.tex:715-737`), wired directly to `Cslib.Crypto.Game.guessingAdvantage`.
* `Papers.arxiv_2603_26970.g1RealVsRandomGame`, `g1RealVsRandomAdvantage`,
  `g1PrfReduction`: real-vs-random G1 challenge and 1-query `Cslib.Crypto.PRF.Adversary`.
* `Papers.arxiv_2603_26970.g1RomChallengeGame`, `g1RomAdvantage`: Random Oracle Model G1
  challenge against adaptive `q`-query observers.
* `Papers.arxiv_2603_26970.naiveDirectAddress`, `naiveEnumObserver`,
  `naiveG1Advantage`: naive deterministic address mapping contrast (`main.tex:755`).

## Main results

* `Papers.arxiv_2603_26970.g1Advantage_eq_zero_of_same_handleDist`: exact zero enumeration
  advantage whenever target and comparison hidden handles follow the same uncompromised secret
  distribution independent of `(e_B, m)`.
* `Papers.arxiv_2603_26970.g1RealVsRandomAdvantage_le_prf`: concrete PRF reduction bounding
  real-vs-random G1 advantage by `PRF.advantage / 2`.
* `Papers.arxiv_2603_26970.g1RomAdvantage_le` and `g1RomAdvantage_negligible`: concrete
  Random Oracle Model bound `(q : ℝ≥0) / (2 * 2 ^ κ)` and asymptotic `Cslib.Crypto.Negligible`
  guarantee in `min(λ, κ)` (`main.tex:745`).
* `Papers.arxiv_2603_26970.naiveG1Advantage_eq`: exact non-negligible enumeration advantage
  `(1 - p_col) / 2` (and `1 / 2` for distinct derived addresses) against the naive scheme.
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Definition (G1 Metadata-Conditioned Challenge, `main.tex:715-737`) -/

/-- One branch (`b = 0` or `b = 1`) of the G1 metadata-conditioned challenge (`main.tex:715-737`):
sample hidden handle `u ← handleDist`, fresh `intentId ← intentIdDist`, compute deterministic
`α = deriveAddr m.chain intentId` and blinded binding `ρ = bindFn u intentId`, and pass
`(e_B, intentId, α, ρ, m)` to observer `obs`. -/
noncomputable def g1Branch {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : Game :=
  handleDist.bind fun u =>
    intentIdDist.bind fun id =>
      ProbComp.eval (obs targetEmail id (deriveAddr metadata.chain id) (bindFn u id) metadata)

/-- Full bit-guessing G1 experiment (`main.tex:721-736`): sample uniform `b ∈ {false, true}`
(`false` = target handle $u_{B,e}$, `true` = comparison handle $u_{B',e}$), run the corresponding
branch, and output whether the observer's guess `b'` equals `b`. -/
noncomputable def g1ChallengeGame {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetHandleDist compHandleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (g1Branch bindFn deriveAddr (if b then compHandleDist else targetHandleDist)
      intentIdDist targetEmail metadata obs).map (· == b)

/-- Enumeration advantage $\mathsf{Adv}^{\mathsf{enum}}_{\mathsf{HFIPay},\mathcal{O}}
= |\Pr[b' = b] - \frac{1}{2}|$ (`main.tex:733-736`), using `Cslib.Crypto.Game.guessingAdvantage`.
-/
noncomputable def g1Advantage {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetHandleDist compHandleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : ℝ≥0 :=
  Game.guessingAdvantage
    (g1ChallengeGame bindFn deriveAddr targetHandleDist compHandleDist intentIdDist
      targetEmail metadata obs)

/-- Coercion identity matching `main.tex:733-736`:
`(g1Advantage ... : ℝ) = |(Pr[b' = b] : ℝ) - 1 / 2|`. -/
theorem coe_g1Advantage {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetHandleDist compHandleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) :
    (g1Advantage bindFn deriveAddr targetHandleDist compHandleDist intentIdDist
        targetEmail metadata obs : ℝ) =
      |(Game.succProbability (g1ChallengeGame bindFn deriveAddr targetHandleDist compHandleDist
          intentIdDist targetEmail metadata obs) : ℝ) - 1 / 2| :=
  Game.coe_guessingAdvantage _

/-- Proposition 5.1 (Enumeration Resistance, unconditional symmetry bound, `prop:enum`,
`main.tex:739-753`): when the relay directory is uncompromised and target and comparison hidden
handles follow the same secret distribution independent of `(e_B, m)`, every observer (even
computationally unbounded) has exact enumeration advantage `0`. -/
theorem g1Advantage_eq_zero_of_same_handleDist {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) :
    g1Advantage bindFn deriveAddr handleDist handleDist intentIdDist
      targetEmail metadata obs = 0 := by
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => g1Branch bindFn deriveAddr (if b then handleDist else handleDist)
      intentIdDist targetEmail metadata obs)
  simp only [ite_self, Game.advantage_self] at h2
  have hzero : 2 * g1Advantage bindFn deriveAddr handleDist handleDist intentIdDist
      targetEmail metadata obs = 0 := by
    simpa only [g1Advantage, g1ChallengeGame, ite_self] using h2.symm
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- Asymptotic corollary of `g1Advantage_eq_zero_of_same_handleDist`: the enumeration advantage is
`Cslib.Crypto.Negligible` in any security-parameter schedule. -/
theorem g1Advantage_negligible_of_same_handleDist
    {Handle IntentId Digest : ℕ → Type}
    (bindFn : ∀ n, Handle n → IntentId n → Digest n)
    (deriveAddr : ∀ n, List Byte → IntentId n → List Byte)
    (handleDist : ∀ n, PMF (Handle n))
    (intentIdDist : ∀ n, PMF (IntentId n))
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : ∀ n, List Byte → IntentId n → List Byte → Digest n → PublicMetadata → ProbComp Bool) :
    Negligible fun n =>
      g1Advantage (bindFn n) (deriveAddr n) (handleDist n) (handleDist n)
        (intentIdDist n) targetEmail metadata (obs n) := by
  have hfun : (fun n => g1Advantage (bindFn n) (deriveAddr n) (handleDist n) (handleDist n)
      (intentIdDist n) targetEmail metadata (obs n)) = fun _ => 0 := by
    funext n
    exact g1Advantage_eq_zero_of_same_handleDist _ _ _ _ _ _ _
  rw [hfun]
  exact negligible_zero

/-! ### Stronger Real-vs-Random G1 Security via Finite PRF (`Cslib.Crypto.PRF.Finite`) -/

/-- Ideal uniform-binding branch for real-vs-random G1: sample `intentId` uniformly and sample
`ρ` uniformly from `Digest` independently of all recipient identities. -/
noncomputable def g1IdealBranch {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId] [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype IntentId).bind fun id =>
    (PMF.uniformOfFintype Digest).bind fun rho =>
      ProbComp.eval (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)

/-- Real-vs-random G1 bit-guessing challenge: `b = false` uses `bindFn u id` for a uniform secret
handle `u`, while `b = true` uses an independent uniform `ρ ∈ Digest`. -/
noncomputable def g1RealVsRandomGame {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle]
    [Fintype IntentId] [Nonempty IntentId]
    [Fintype Digest] [Nonempty Digest]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      g1IdealBranch deriveAddr targetEmail metadata obs
    else
      g1Branch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) targetEmail metadata obs).map (· == b)

/-- Guessing advantage in the real-vs-random G1 challenge. -/
noncomputable def g1RealVsRandomAdvantage {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle]
    [Fintype IntentId] [Nonempty IntentId]
    [Fintype Digest] [Nonempty Digest]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) : ℝ≥0 :=
  Game.guessingAdvantage
    (g1RealVsRandomGame bindFn deriveAddr targetEmail metadata obs)

/-- 1-query `Cslib.Crypto.PRF.Adversary` reducing real-vs-random G1 to PRF security of
`bindFn : Handle → IntentId → Digest`. -/
noncomputable def g1PrfReduction {IntentId Digest : Type}
    [Fintype IntentId] [Nonempty IntentId]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) :
    ProbOracleComp (fun _ : IntentId => Digest) Bool := do
  let id ← ProbOracleComp.sample (ProbComp.uniform IntentId)
  let rho ← ProbOracleComp.query id
  ProbOracleComp.sample (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)

/-- Real-vs-random G1 enumeration resistance under PRF security (`prop:enum`, `main.tex:739-753`):
the guessing advantage of any observer distinguishing `H("hfipay:bind" || u || intentId)` from
an independent uniform digest equals `PRF.advantage bindFn (g1PrfReduction ...) / 2`. -/
theorem g1RealVsRandomAdvantage_eq_half_prf {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) :
    2 * g1RealVsRandomAdvantage bindFn deriveAddr targetEmail metadata obs =
      PRF.advantage bindFn (g1PrfReduction deriveAddr targetEmail metadata obs) := by
  have hreal :
      ProbComp.eval (PRF.realExperiment bindFn
        (g1PrfReduction deriveAddr targetEmail metadata obs)) =
      g1Branch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) targetEmail metadata obs := by
    rw [PRF.eval_realExperiment]
    simp only [g1PrfReduction, g1Branch, OracleComp.interpret_bind,
      ProbOracleComp.interpret_sample, ProbOracleComp.interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    refine congrArg _ (funext fun u => ?_)
    have heval : ∀ {α : Type} (p : ProbComp α),
        OracleComp.interpret ProbComp.unifOracle p = ProbComp.eval p :=
      fun p => (OracleComp.evalWith_eq_interpret ProbComp.unifOracle p).symm
    simp only [heval, ProbComp.eval_uniform]
  have hideal :
      ProbComp.eval (PRF.idealExperiment
        (g1PrfReduction deriveAddr targetEmail metadata obs)) =
      g1IdealBranch deriveAddr targetEmail metadata obs := by
    rw [PRF.eval_idealExperiment_eq_runWith_memoize]
    unfold g1PrfReduction g1IdealBranch
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbComp.eval_uniform, memoize, List.lookup_nil,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun id => congrArg _ (funext fun rho => ?_))
    exact PMF.map_id _
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      g1IdealBranch deriveAddr targetEmail metadata obs
    else
      g1Branch bindFn deriveAddr (PMF.uniformOfFintype Handle)
        (PMF.uniformOfFintype IntentId) targetEmail metadata obs)
  have hbit' :
      Game.advantage
        (g1Branch bindFn deriveAddr (PMF.uniformOfFintype Handle)
          (PMF.uniformOfFintype IntentId) targetEmail metadata obs)
        (g1IdealBranch deriveAddr targetEmail metadata obs) =
      2 * g1RealVsRandomAdvantage bindFn deriveAddr targetEmail metadata obs := by
    simpa only [g1RealVsRandomAdvantage, g1RealVsRandomGame, Bool.false_eq_true, ↓reduceIte]
      using hbit
  rw [← hbit', ← hreal, ← hideal]

/-! ### Random Oracle Model G1 Bound in `min(λ, κ)` (`main.tex:739-753`) -/

/-- Random Oracle query type for the domain-separated binding hash
`H("hfipay:bind" || u || intentId)`. -/
abbrev BindROQuery (Handle IntentId : Type) := Handle × IntentId

/-- Real ROM branch of real-vs-random G1: sample uniform secret handle `u`, uniform `intentId`,
and uniform digest `rho`, plant `((u, intentId), rho)` in the lazy random oracle cache, and run
the adaptive oracle observer `obs`. -/
noncomputable def g1RomRealBranch {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata →
      OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool) : Game :=
  (PMF.uniformOfFintype Handle).bind fun u =>
    (PMF.uniformOfFintype IntentId).bind fun id =>
      (PMF.uniformOfFintype Digest).bind fun rho =>
        ((OracleComp.interpret
          (memoize fun _ : BindROQuery Handle IntentId => PMF.uniformOfFintype Digest)
          (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)).run
            [((u, id), rho)]).map Prod.fst

/-- Ideal ROM branch of real-vs-random G1: sample `intentId` and `rho` uniformly and run `obs`
against an **empty** lazy random oracle cache (completely independent of any hidden handle `u`). -/
noncomputable def g1RomIdealBranch {Handle IntentId Digest : Type}
    [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata →
      OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool) : Game :=
  (PMF.uniformOfFintype IntentId).bind fun id =>
    (PMF.uniformOfFintype Digest).bind fun rho =>
      ((OracleComp.interpret
        (memoize fun _ : BindROQuery Handle IntentId => PMF.uniformOfFintype Digest)
        (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)).run []).map Prod.fst

/-- Bit-guessing Random Oracle Model G1 game (`b = false` real planted binding, `b = true`
independent uniform binding). -/
noncomputable def g1RomChallengeGame {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata →
      OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      g1RomIdealBranch deriveAddr targetEmail metadata obs
    else
      g1RomRealBranch deriveAddr targetEmail metadata obs).map (· == b)

/-- Guessing advantage of a Random Oracle observer in the G1 real-vs-random challenge. -/
noncomputable def g1RomAdvantage {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata →
      OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool) : ℝ≥0 :=
  Game.guessingAdvantage (g1RomChallengeGame deriveAddr targetEmail metadata obs)

private theorem uniform_hit_trace_le {Handle IntentId Value : Type}
    [Fintype Handle] [Nonempty Handle]
    (id : IntentId) (q : ℕ)
    (tr : List (Σ _ : Handle × IntentId, Value)) (hlen : tr.length ≤ q) :
    (PMF.uniformOfFintype Handle).toOuterMeasure
        {u : Handle | ∃ entry ∈ tr, entry.1 = (u, id)} ≤
      (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
  classical
  let S : Finset Handle := (tr.map (fun e => e.1.1)).toFinset
  have hsub : {u : Handle | ∃ entry ∈ tr, entry.1 = (u, id)} ⊆ (S : Set Handle) := by
    intro u hu
    rcases hu with ⟨entry, hmem, heq⟩
    simp only [Finset.mem_coe, S, List.mem_toFinset, List.mem_map]
    exact ⟨entry, hmem, congrArg Prod.fst heq⟩
  have hcard : S.card ≤ q := by
    calc S.card ≤ (tr.map (fun e => e.1.1)).length := List.toFinset_card_le _
      _ = tr.length := List.length_map _
      _ ≤ q := hlen
  calc (PMF.uniformOfFintype Handle).toOuterMeasure
        {u : Handle | ∃ entry ∈ tr, entry.1 = (u, id)}
      ≤ (PMF.uniformOfFintype Handle).toOuterMeasure (S : Set Handle) :=
        MeasureTheory.OuterMeasure.mono _ hsub
    _ = ∑ u ∈ S, (PMF.uniformOfFintype Handle) u := by
        rw [PMF.toOuterMeasure_apply_finset]
    _ = (S.card : ℝ≥0∞) * (Fintype.card Handle : ℝ≥0∞)⁻¹ := by
        simp [PMF.uniformOfFintype_apply]
    _ = (S.card : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
        rw [div_eq_mul_inv]
    _ ≤ (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
        gcongr

/-- Concrete Random Oracle Model bound for Proposition 5.1 (`prop:enum`, `main.tex:739-753`):
for any adaptive observer making at most `q` queries to the random oracle `H("hfipay:bind" || ·)`,
the real-vs-random G1 advantage is bounded by `q / (2 * |Handle|)`. -/
theorem g1RomAdvantage_le {Handle IntentId Digest : Type}
    [Fintype Handle] [Nonempty Handle] [DecidableEq Handle]
    [Fintype IntentId] [Nonempty IntentId] [DecidableEq IntentId]
    [Fintype Digest] [Nonempty Digest]
    (deriveAddr : List Byte → IntentId → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : List Byte → IntentId → List Byte → Digest → PublicMetadata →
      OracleComp (fun _ : BindROQuery Handle IntentId => Digest) Bool)
    (q : ℕ)
    (hq : ∀ id rho, OracleComp.IsQueryBounded
      (obs targetEmail id (deriveAddr metadata.chain id) rho metadata) q) :
    2 * g1RomAdvantage deriveAddr targetEmail metadata obs ≤
      (q : ℝ≥0) / (Fintype.card Handle : ℝ≥0) := by
  have hbit := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      g1RomIdealBranch deriveAddr targetEmail metadata obs
    else
      g1RomRealBranch deriveAddr targetEmail metadata obs)
  simp only [Bool.false_eq_true, ↓reduceIte] at hbit
  have hgoal : 2 * g1RomAdvantage deriveAddr targetEmail metadata obs =
      Game.advantage (g1RomRealBranch deriveAddr targetEmail metadata obs)
        (g1RomIdealBranch deriveAddr targetEmail metadata obs) := by
    simpa only [g1RomAdvantage, g1RomChallengeGame] using hbit.symm
  rw [hgoal]
  have hclose : CloseTo
      (g1RomRealBranch deriveAddr targetEmail metadata obs)
      (g1RomIdealBranch deriveAddr targetEmail metadata obs)
      ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
    have hrew : g1RomIdealBranch deriveAddr targetEmail metadata obs =
        (PMF.uniformOfFintype IntentId).bind fun id =>
          (PMF.uniformOfFintype Digest).bind fun rho =>
            (PMF.uniformOfFintype Handle).bind fun _ =>
              ((OracleComp.interpret
                (memoize fun _ : BindROQuery Handle IntentId => PMF.uniformOfFintype Digest)
                (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)).run []).map
                  Prod.fst := by
      simp [g1RomIdealBranch, PMF.bind_const]
    have hcomm : g1RomRealBranch deriveAddr targetEmail metadata obs =
        (PMF.uniformOfFintype IntentId).bind fun id =>
          (PMF.uniformOfFintype Digest).bind fun rho =>
            (PMF.uniformOfFintype Handle).bind fun u =>
              ((OracleComp.interpret
                (memoize fun _ : BindROQuery Handle IntentId => PMF.uniformOfFintype Digest)
                (obs targetEmail id (deriveAddr metadata.chain id) rho metadata)).run
                  [((u, id), rho)]).map Prod.fst := by
      unfold g1RomRealBranch
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun id => ?_)
      rw [PMF.bind_comm]
    rw [hcomm, hrew]
    refine CloseTo.bind_right (PMF.uniformOfFintype IntentId) fun id _ => ?_
    refine CloseTo.bind_right (PMF.uniformOfFintype Digest) fun rho _ => ?_
    let prog := obs targetEmail id (deriveAddr metadata.chain id) rho metadata
    let dist : BindROQuery Handle IntentId → PMF Digest :=
      fun _ => PMF.uniformOfFintype Digest
    have hstep : ∀ u : Handle,
        CloseTo
          (((OracleComp.interpret (memoize dist) prog).run [((u, id), rho)]).map Prod.fst)
          (((OracleComp.interpret (memoize dist) prog).run []).map Prod.fst)
          (((OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run
            ([], [])).toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1 = (u, id)}) :=
      fun u => RandomOracle.closeTo_run_interpret_memoize_cons dist (u, id) rho prog []
    have hbind := CloseTo.bind_right_tsum (PMF.uniformOfFintype Handle) (fun u _ => hstep u)
    refine hbind.mono ?_
    let ν := (OracleComp.interpret (OracleComp.withTranscript (memoize dist)) prog).run ([], [])
    calc ∑' u : Handle, (PMF.uniformOfFintype Handle) u *
            ν.toOuterMeasure {out | ∃ entry ∈ out.2.2, entry.1 = (u, id)}
        = ∑' u : Handle, (PMF.uniformOfFintype Handle) u *
            ∑' out, if ∃ entry ∈ out.2.2, entry.1 = (u, id) then ν out else 0 := by
          refine tsum_congr fun u => ?_
          rw [PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun out => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      _ = ∑' out, ν out *
            ∑' u : Handle, if ∃ entry ∈ out.2.2, entry.1 = (u, id)
              then (PMF.uniformOfFintype Handle) u else 0 := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun out => ?_
          refine tsum_congr fun u => ?_
          split_ifs <;> ring
      _ = ∑' out, ν out *
            (PMF.uniformOfFintype Handle).toOuterMeasure
              {u : Handle | ∃ entry ∈ out.2.2, entry.1 = (u, id)} := by
          refine tsum_congr fun out => ?_
          rw [PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun u => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      _ ≤ ∑' out, ν out * ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
          refine tsum_le_tsum fun out => ?_
          by_cases hmem : out ∈ ν.support
          · have hlen := (hq id rho).length_transcript_le (memoize dist) hmem
            have hhit := uniform_hit_trace_le id q out.2.2 hlen
            gcongr
          · have hz : ν out = 0 := by simpa [PMF.mem_support_iff] using hmem
            simp [hz]
      _ = (∑' out, ν out) * ((q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_right]
      _ = (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
          rw [ν.tsum_coe, one_mul]
  have hcast : (((q : ℝ≥0) / (Fintype.card Handle : ℝ≥0) : ℝ≥0) : ℝ≥0∞) =
      (q : ℝ≥0∞) / (Fintype.card Handle : ℝ≥0∞) := by
    have hpos : (Fintype.card Handle : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.coe_div hpos, ENNReal.coe_natCast, ENNReal.coe_natCast]
  rw [← hcast] at hclose
  have hadv := (Game.closeTo_iff_forall_advantage_map_le.mp hclose) id
  simpa only [PMF.map_id] using hadv

/-- Asymptotic Random Oracle Model Proposition 5.1 (`prop:enum`, `main.tex:739-753`):
for `BitString (κ n)` hidden handles and `BitString (λ n)` intent IDs with `n ≤ min (λ n) (κ n)`,
any polynomially query-bounded observer has `Cslib.Crypto.Negligible` G1 advantage. -/
theorem g1RomAdvantage_negligible
    (lam kap q : ℕ → ℕ)
    (hmin : ∀ n, n ≤ min (lam n) (kap n))
    (hqPoly : PolynomiallyBounded q)
    (deriveAddr : ∀ n, List Byte → BitString (lam n) → List Byte)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : ∀ n, List Byte → BitString (lam n) → List Byte → BitString (kap n) → PublicMetadata →
      OracleComp (fun _ : BindROQuery (BitString (kap n)) (BitString (lam n)) =>
        BitString (kap n)) Bool)
    (hq : ∀ n id rho, OracleComp.IsQueryBounded
      (obs n targetEmail id (deriveAddr n metadata.chain id) rho metadata) (q n)) :
    Negligible fun n =>
      g1RomAdvantage (deriveAddr n) targetEmail metadata (obs n) := by
  have hneg : Negligible (fun n => (q n : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
    hqPoly.negligible_div_two_pow
  refine negligible_of_le (hneg.div_const_right 2) fun n => ?_
  have hbound := g1RomAdvantage_le (deriveAddr n) targetEmail metadata (obs n) (q n) (hq n)
  have hcard : Fintype.card (BitString (kap n)) = 2 ^ (kap n) := by
    simp [BitString]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hbound
  have hkn : n ≤ kap n := le_trans (hmin n) (min_le_right _ _)
  have hpow : (2 : ℝ≥0) ^ n ≤ (2 : ℝ≥0) ^ (kap n) :=
    pow_le_pow_right₀ (by norm_num) hkn
  have hdiv : (q n : ℝ≥0) / ((2 : ℝ≥0) ^ (kap n)) ≤ (q n : ℝ≥0) / ((2 : ℝ≥0) ^ n) := by
    gcongr
  have hle : 2 * g1RomAdvantage (deriveAddr n) targetEmail metadata (obs n) ≤
      (q n : ℝ≥0) / (2 : ℝ≥0) ^ n := le_trans hbound hdiv
  calc g1RomAdvantage (deriveAddr n) targetEmail metadata (obs n)
      = (2 * g1RomAdvantage (deriveAddr n) targetEmail metadata (obs n)) / 2 := by
        rw [mul_div_cancel_left₀ _ (by norm_num)]
    _ ≤ ((q n : ℝ≥0) / (2 : ℝ≥0) ^ n) / 2 := by gcongr

/-! ### Contrast: Naive Direct Mapping Breaks Enumeration Resistance (`main.tex:755`) -/

/-- Naive deterministic address derivation $\alpha = \mathsf{DeriveAddress}(c, H(e_B))$
(`main.tex:755`). -/
@[expose] def naiveDirectAddress (deriveAddr : List Byte → List Byte → List Byte)
    (H : List Byte → List Byte) (chain email : List Byte) : List Byte :=
  deriveAddr chain (H email)

/-- Trivial $O(1)$ enumeration observer against the naive scheme (`main.tex:755`): checks whether
the on-chain address matches `naiveDirectAddress deriveAddr H chain targetEmail` and guesses
`false` ($b = 0$, target) if so, else `true` ($b = 1$, comparison). -/
@[expose] def naiveEnumObserver (deriveAddr : List Byte → List Byte → List Byte)
    (H : List Byte → List Byte) (chain targetEmail observedAddr : List Byte) : Bool :=
  !decide (observedAddr = naiveDirectAddress deriveAddr H chain targetEmail)

/-- G1 bit-guessing experiment for the naive deterministic-address scheme (`main.tex:755`). -/
noncomputable def naiveG1Game (deriveAddr : List Byte → List Byte → List Byte)
    (H : List Byte → List Byte) (chain targetEmail : List Byte)
    (compEmailDist : PMF (List Byte)) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    if b then
      compEmailDist.map fun e' =>
        (naiveEnumObserver deriveAddr H chain targetEmail
          (naiveDirectAddress deriveAddr H chain e') == true)
    else
      PMF.pure (naiveEnumObserver deriveAddr H chain targetEmail
        (naiveDirectAddress deriveAddr H chain targetEmail) == false)

/-- Against the naive deterministic scheme (`main.tex:755`), `naiveEnumObserver` achieves exact
enumeration advantage `1 / 2` whenever comparison identifiers map to distinct addresses from
`targetEmail`. -/
theorem naive_scheme_enumeration_advantage_eq_half
    (deriveAddr : List Byte → List Byte → List Byte)
    (H : List Byte → List Byte) (chain targetEmail : List Byte)
    (compEmailDist : PMF (List Byte))
    (hDisj : ∀ e' ∈ compEmailDist.support,
      naiveDirectAddress deriveAddr H chain e' ≠
        naiveDirectAddress deriveAddr H chain targetEmail) :
    Game.guessingAdvantage (naiveG1Game deriveAddr H chain targetEmail compEmailDist) = 1 / 2 := by
  have h1 : compEmailDist.map (fun e' =>
      naiveEnumObserver deriveAddr H chain targetEmail
        (naiveDirectAddress deriveAddr H chain e') == true) = PMF.pure true := by
    ext x
    rw [PMF.map_apply, PMF.pure_apply]
    trans (∑' e', if x = true then compEmailDist e' else 0)
    · refine tsum_congr fun e' => ?_
      by_cases hmem : e' ∈ compEmailDist.support
      · have hne := hDisj e' hmem
        simp [naiveEnumObserver, hne]
      · have hz : compEmailDist e' = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [hz]
    · split_ifs with hx
      · exact compEmailDist.tsum_coe
      · exact tsum_zero
  have h0 : naiveEnumObserver deriveAddr H chain targetEmail
      (naiveDirectAddress deriveAddr H chain targetEmail) = false := by
    simp [naiveEnumObserver]
  have hgame : naiveG1Game deriveAddr H chain targetEmail compEmailDist = PMF.pure true := by
    unfold naiveG1Game
    have hbranch : (fun b : Bool =>
        if b then
          compEmailDist.map fun e' =>
            (naiveEnumObserver deriveAddr H chain targetEmail
              (naiveDirectAddress deriveAddr H chain e') == true)
        else
          PMF.pure (naiveEnumObserver deriveAddr H chain targetEmail
            (naiveDirectAddress deriveAddr H chain targetEmail) == false)) =
        fun _ => PMF.pure true := by
      funext b
      cases b
      · simp [h0]
      · exact h1
    rw [hbranch, PMF.bind_const]
  rw [hgame]
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  have hsucc : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  rw [hsucc]
  norm_num

end Papers.arxiv_2603_26970
