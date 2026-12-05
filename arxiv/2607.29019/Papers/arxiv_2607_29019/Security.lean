module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Gao, Gang Quan, Scott Piersall, Qian
   Lou, Dongdong Wang, Liqiang Wang, "GoldenRetriever: Non-Interactive Homomorphic Encrypted
   Retrieval for Privacy-Preserving RAG", arXiv:2607.29019, https://arxiv.org/abs/2607.29019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2607_29019.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PPT
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# GoldenRetriever: Security Analysis (Query, Score, and Selection Privacy)

Formalization of Section 3 (*Problem Setup and Threat Model*, `main.tex`, lines 122–137),
Section 4.5 (*Full-Structure Return* and *Security Considerations*, lines 339–360), and
Section 5.2 (*Security Analysis*, lines 394–416) of `arXiv:2607.29019`, built directly on
`CslibFrontier.Crypto` (`PKE`, `ExplicitCoinPKE`, `Encryption.INDCPAOn`, `Game.Indistinguishable`,
and `Protocols.MPC`).

## Main definitions

- `Papers.arxiv_2607_29019.concreteServerViewGame`, `concreteServerViewReduction`:
  concrete retrieval-server view experiment and exact two-stage IND-CPA reduction.
- `Papers.arxiv_2607_29019.ServerViewAdversary`, `serverViewGameOn`, `serverViewToCpa`:
  asymptotic uniform strict PPT retrieval-server adversary and CPA reduction.
- `Papers.arxiv_2607_29019.goldenRetrieverSchedule`, `goldenRetrieverProtocol`,
  `goldenRetrieverServerSimulator`: three-party non-interactive GoldenRetriever protocol
  (LLM Server, Client, Retrieval Server) instantiated in `Cslib.Crypto.Protocols.MPC`.

## Main results

- `Papers.arxiv_2607_29019.concreteServerView_advantage_eq_cpa`:
  exact equality between the honest-but-curious retrieval server's distinguishing advantage
  (covering query confidentiality, encrypted intermediate similarity scores, and full-structure
  `B × T` masked token extraction) and the underlying PKE's IND-CPA advantage.
- `Papers.arxiv_2607_29019.indcpa_implies_serverView_indistinguishable`:
  uniform strict PPT IND-CPA security (`Cslib.Crypto.Encryption.INDCPAOn`) implies negligible
  server-view distinguishing advantage against every uniform strict PPT adversary.
- `Papers.arxiv_2607_29019.goldenRetrieverProtocol_semiHonestAdvantage_eq_cpaAdvantage`:
  Goldreich joint view-and-output semi-honest privacy (`MPC.semiHonestAdvantage`) for the
  honest-but-curious retrieval server equals the explicit-coin PKE's CPA advantage.
- `Papers.arxiv_2607_29019.variableLength_access_pattern_leakage`:
  sharpness result showing that omitting non-selected rows (returning a variable-length list
  rather than the full `B × T` structure) leaks selection cardinality with advantage `1`.
- `Papers.arxiv_2607_29019.security_protocol_nonvacuity_witness`:
  unconditional non-degenerate witness inhabiting protocol correctness, zero semi-honest
  advantage, and the full-structure-return sharpness separation.
-/

public section

namespace Papers.arxiv_2607_29019

open Cslib Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Part 1: Concrete Exact IND-CPA Reduction for Server View (`main.tex`, Section 5.2) -/

section ConcreteReduction

variable {PK SK QueryMsg Ciphertext Corpus ServerTrace : Type}

/-- The honest-but-curious retrieval server's view game on a fixed corpus and query `q`:
the LLM server runs `E.keyGen`, the client encrypts `q` under `pk`, the retrieval server runs its
homomorphic evaluation pipeline `serverEval corpus pk ct` (producing encrypted similarity scores,
masks, and the full `B × T` masked token ciphertexts), and distinguisher `D` inspects
`(pk, ct, trace)`. The secret key `sk` is never exposed to the retrieval server. -/
noncomputable def concreteServerViewGame (E : PKE PK SK QueryMsg Ciphertext)
    (serverEval : Corpus → PK → Ciphertext → ProbComp ServerTrace)
    (corpus : Corpus) (q : QueryMsg)
    (D : PK → Ciphertext → ServerTrace → ProbComp Bool) : Game :=
  ProbComp.eval do
    let keys ← E.keyGen
    let ct ← E.encrypt keys.1 q
    let trace ← serverEval corpus keys.1 ct
    D keys.1 ct trace

/-- Explicit two-stage IND-CPA reduction `R(D)` simulating the honest-but-curious retrieval server
using only the public key `pk` and plaintext `corpus` (`main.tex`, Section 5.2). -/
def concreteServerViewReduction
    (serverEval : Corpus → PK → Ciphertext → ProbComp ServerTrace)
    (corpus : Corpus) (q₀ q₁ : QueryMsg)
    (D : PK → Ciphertext → ServerTrace → ProbComp Bool) :
    TwoStage PK (MessagePair QueryMsg) Ciphertext Bool PK where
  choose pk := pure (⟨q₀, q₁⟩, pk)
  guess pk ct := do
    let trace ← serverEval corpus pk ct
    D pk ct trace

/-- **Exact IND-CPA reduction for query, score, and selection confidentiality (`main.tex`,
Section 5.2, lines 398–408)**: for any two admissible queries `q₀, q₁` (including queries
yielding distinct similarity score vectors and distinct selected document index sets) and any
server-view distinguisher `D`, the retrieval server's advantage between `q₀` and `q₁` equals the
exact IND-CPA advantage of `concreteServerViewReduction` against `E`. -/
theorem concreteServerView_advantage_eq_cpa (E : PKE PK SK QueryMsg Ciphertext)
    (valid : PK → QueryMsg → QueryMsg → Bool)
    (serverEval : Corpus → PK → Ciphertext → ProbComp ServerTrace)
    (corpus : Corpus) (q₀ q₁ : QueryMsg)
    (hvalid : ∀ pk, valid pk q₀ q₁ = true)
    (D : PK → Ciphertext → ServerTrace → ProbComp Bool) :
    Game.advantage (concreteServerViewGame E serverEval corpus q₀ D)
        (concreteServerViewGame E serverEval corpus q₁ D) =
      Experiment.advantage
        (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) false)
        (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) true) := by
  have h0 : ProbComp.eval
      (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) false) =
      concreteServerViewGame E serverEval corpus q₀ D := by
    simp only [PKE.cpaExperiment, lrExperiment, concreteServerViewReduction,
      concreteServerViewGame, pure_bind, MessagePair.select_false, hvalid, ↓reduceIte]
  have h1 : ProbComp.eval
      (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) true) =
      concreteServerViewGame E serverEval corpus q₁ D := by
    simp only [PKE.cpaExperiment, lrExperiment, concreteServerViewReduction,
      concreteServerViewGame, pure_bind, MessagePair.select_true, hvalid, ↓reduceIte]
  rw [Experiment.advantage, h0, h1]

/-- **Full-structure trace specialization (`main.tex`, Section 4.5 & Section 5.2)**:
when `serverEval` returns the tuple `(encryptedScores, encryptedMask, encryptedPolarizedMask,
encryptedFullMatrix)` of fixed dimensions `Fin B` and `Fin B × Fin T`, query confidentiality,
score confidentiality, and selection/access-pattern privacy all reduce simultaneously with zero
loss to `E`'s IND-CPA security. -/
theorem fullStructure_trace_advantage_eq_cpa {B T : ℕ}
    (E : PKE PK SK QueryMsg Ciphertext)
    (valid : PK → QueryMsg → QueryMsg → Bool)
    (evalScores : Corpus → PK → Ciphertext → ProbComp (Fin B → Ciphertext))
    (evalThreshold : Corpus → PK → (Fin B → Ciphertext) → ProbComp (Fin B → Ciphertext))
    (evalPolarize : PK → (Fin B → Ciphertext) → ProbComp (Fin B → Ciphertext))
    (evalExtract : Corpus → PK → (Fin B → Ciphertext) →
      ProbComp (Matrix (Fin B) (Fin T) Ciphertext))
    (corpus : Corpus) (q₀ q₁ : QueryMsg)
    (hvalid : ∀ pk, valid pk q₀ q₁ = true)
    (D : PK → Ciphertext →
      ((Fin B → Ciphertext) × (Fin B → Ciphertext) × (Fin B → Ciphertext) ×
        Matrix (Fin B) (Fin T) Ciphertext) → ProbComp Bool) :
    let serverEval : Corpus → PK → Ciphertext →
        ProbComp ((Fin B → Ciphertext) × (Fin B → Ciphertext) × (Fin B → Ciphertext) ×
          Matrix (Fin B) (Fin T) Ciphertext) :=
      fun c pk ct => do
        let scores ← evalScores c pk ct
        let mask ← evalThreshold c pk scores
        let pol ← evalPolarize pk mask
        let out ← evalExtract c pk pol
        return (scores, mask, pol, out)
    Game.advantage (concreteServerViewGame E serverEval corpus q₀ D)
        (concreteServerViewGame E serverEval corpus q₁ D) =
      Experiment.advantage
        (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) false)
        (E.cpaExperiment valid (concreteServerViewReduction serverEval corpus q₀ q₁ D) true) :=
  concreteServerView_advantage_eq_cpa E valid _ corpus q₀ q₁ hvalid D

end ConcreteReduction

/-! ### Part 2: Asymptotic Uniform Strict PPT Security (`INDCPAOn` Reduction) -/

section AsymptoticPPT

/-- Input encoding `(1^n, pk, corpus, ct)` for a uniform strict PPT homomorphic server evaluator. -/
abbrev encServerEvalInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Choice output encoding `((q₀, q₁), (corpus, aux))` for a retrieval-server view adversary. -/
abbrev encServerChoiceOut {Msg : Type} (encMsg : Msg ↪ List Bool) :
    (Msg × Msg) × (List Bool × List Bool) ↪ List Bool :=
  encPair (encPair encMsg encMsg) (encPair encBits encBits)

/-- Two-stage honest-but-curious retrieval server adversary over query space `Msg`:
after seeing the public/evaluation key `pk`, it chooses two challenge queries `(q₀, q₁)`, a
plaintext document corpus `corpus`, and auxiliary state `aux`; it then receives the encrypted
query `ct` and the complete homomorphic evaluation trace `trace` produced by `serverEval` and
outputs a distinguishing guess. -/
structure ServerViewAdversary (Msg : Type) where
  /-- Select challenge queries `(q₀, q₁)`, plaintext corpus, and auxiliary saved state. -/
  choose : ℕ → List Bool → ProbComp ((Msg × Msg) × (List Bool × List Bool))
  /-- Distinguish `q₀` vs. `q₁` from `(n, aux, ct, trace)`. -/
  guess : ℕ → List Bool → List Bool → List Bool → ProbComp Bool

/-- Uniform strict PPT admissibility for a `ServerViewAdversary`. -/
structure ServerViewAdversary.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adv : ServerViewAdversary Msg) : Prop where
  /-- Choice stage is uniform strict PPT. -/
  choose : Probability.IsPPT (encServerChoiceOut encMsg) adv.choose
  /-- Guessing stage is uniform strict PPT on `(1^n, aux, ct, trace)`. -/
  guess : IsPPTOn encServerEvalInput encBool
    (fun ⟨n, aux, ct, trace⟩ => adv.guess n aux ct trace)

/-- The asymptotic retrieval-server view experiment with challenge-pair admissibility predicate
`valid` and homomorphic server evaluator `serverEval`. -/
def serverViewGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adv : ServerViewAdversary Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let choice ← adv.choose n keys.1
  if valid n keys.1 choice.1.1 choice.1.2 then
    let ct ← encrypt n keys.1 (if bit then choice.1.2 else choice.1.1)
    let trace ← serverEval n keys.1 choice.2.1 ct
    adv.guess n choice.2.2 ct trace
  else
    return false

/-- Uniform strict PPT reduction turning any `ServerViewAdversary` into a standard `INDCPAOn`
adversary (`Cslib.Crypto.Encryption.AdversaryOf`), framing `(pk, (corpus, aux))` into the
saved word state and simulating `serverEval` locally in the guessing stage. -/
def serverViewToCpa {Msg : Type}
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adv : ServerViewAdversary Msg) : AdversaryOf Msg where
  choose n pk := do
    let choice ← adv.choose n pk
    return (choice.1, encPair encBits (encPair encBits encBits) (pk, choice.2))
  guess n packed ct := do
    let pk := unframe packed
    let rest := dropFrame packed
    let corpus := unframe rest
    let aux := dropFrame rest
    let trace ← serverEval n pk corpus ct
    adv.guess n aux ct trace

/-- The CPA reduction `serverViewToCpa` preserves uniform strict PPT whenever `serverEval` is
uniform strict PPT. -/
theorem serverViewToCpa_isPPT {Msg : Type} {encMsg : Msg ↪ List Bool}
    {serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    (hEval : IsPPTOn encServerEvalInput encBits
      (fun ⟨n, pk, corpus, ct⟩ => serverEval n pk corpus ct))
    {adv : ServerViewAdversary Msg} (hAdv : adv.IsPPT encMsg) :
    (serverViewToCpa serverEval adv).IsPPT encMsg where
  choose := by
    have hchoose : IsPPTOn (encPair encUnary encBits) (encServerChoiceOut encMsg)
        (fun x => adv.choose x.1 x.2) := hAdv.choose.on
    have hmap : IsPPTOn (encPair encUnary encBits) (encChoiceOut encMsg)
        (fun x => (fun choice =>
          (choice.1, encPair encBits (encPair encBits encBits) (x.2, choice.2))) <$>
            adv.choose x.1 x.2) := by
      refine hchoose.map_with ?_
      have hfst : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ((Msg × Msg) × (List Bool × List Bool)) => p.2.1)
          (encPair (encPair encUnary encBits) (encServerChoiceOut encMsg))
          (encPair encMsg encMsg) :=
        ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
      have hpk : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ((Msg × Msg) × (List Bool × List Bool)) => p.1.2)
          (encPair (encPair encUnary encBits) (encServerChoiceOut encMsg)) encBits :=
        ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      have hst : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ((Msg × Msg) × (List Bool × List Bool)) => p.2.2)
          (encPair (encPair encUnary encBits) (encServerChoiceOut encMsg))
          (encPair encBits encBits) :=
        ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
      have hpack : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ((Msg × Msg) × (List Bool × List Bool)) =>
            encPair encBits (encPair encBits encBits) (p.1.2, p.2.2))
          (encPair (encPair encUnary encBits) (encServerChoiceOut encMsg)) encBits :=
        ComputableInPolyTime.encoding_comp (hpk.prod hst)
      exact hfst.prod hpack
    simpa only [serverViewToCpa, bind_pure_comp] using IsPPTOn.isPPT hmap
  guess := by
    have hguess := hAdv.guess
    have hn : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.1)
        encGuessInput encUnary :=
      ComputableInPolyTime.fst' ComputableInPolyTime.id'
    have hpacked : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.1)
        encGuessInput encBits :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hct : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
        encGuessInput encBits :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hpk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => unframe x.2.1)
        encGuessInput encBits :=
      ComputableInPolyTime.unframe.comp hpacked
    have hrest : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => dropFrame x.2.1)
        encGuessInput encBits :=
      ComputableInPolyTime.dropFrame.comp hpacked
    have hcorpus : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => unframe (dropFrame x.2.1))
        encGuessInput encBits :=
      ComputableInPolyTime.unframe.comp hrest
    have hstep1 : IsPPTOn encGuessInput encBits
        (fun x : ℕ × List Bool × List Bool =>
          serverEval x.1 (unframe x.2.1) (unframe (dropFrame x.2.1)) x.2.2) :=
      hEval.preprocess (hn.prod (hpk.prod (hcorpus.prod hct)))
    refine hstep1.bind_with ?_
    have hn' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => p.1.1)
        (encPair encGuessInput encBits) encUnary :=
      hn.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hrest' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => dropFrame p.1.2.1)
        (encPair encGuessInput encBits) encBits :=
      hrest.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have haux' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => dropFrame (dropFrame p.1.2.1))
        (encPair encGuessInput encBits) encBits :=
      ComputableInPolyTime.dropFrame.comp hrest'
    have hct' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => p.1.2.2)
        (encPair encGuessInput encBits) encBits :=
      hct.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have htrace' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => p.2)
        (encPair encGuessInput encBits) encBits :=
      ComputableInPolyTime.snd' ComputableInPolyTime.id'
    exact hguess.preprocess (hn'.prod (haux'.prod (hct'.prod htrace')))

/-- The reduced CPA game has the exact same output distribution as `serverViewGameOn`. -/
theorem eval_gameOn_serverViewToCpa {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adv : ServerViewAdversary Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid keyGen encrypt (serverViewToCpa serverEval adv) bit n) =
      ProbComp.eval (serverViewGameOn valid keyGen encrypt serverEval adv bit n) := by
  simp only [gameOn, serverViewGameOn, serverViewToCpa, ChoiceOut.msg₀, ChoiceOut.msg₁,
    ChoiceOut.msgs, bind_assoc, pure_bind, unframe_encPair, dropFrame_encPair, encBits_apply]
  congr 1
  apply congrArg (Bind.bind (keyGen n))
  funext keys
  apply congrArg (Bind.bind (adv.choose n keys.1))
  funext ⟨⟨q₀, q₁⟩, ⟨corpus, aux⟩⟩
  simp only [unframe_encPair, dropFrame_encPair, encBits_apply]

/-- **Asymptotic uniform strict PPT security (`main.tex`, Section 5.2)**:
if the underlying public-key encryption scheme satisfies `Cslib.Crypto.Encryption.INDCPAOn`
(semantic security) and the retrieval server's homomorphic evaluation `serverEval` is uniform
strict PPT, then the retrieval server's complete view on challenge queries `q₀` and `q₁` is
computationally indistinguishable (`Cslib.Crypto.Game.Indistinguishable`) against every uniform
strict PPT adversary. -/
theorem indcpa_implies_serverView_indistinguishable {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    (hCPA : INDCPAOn valid encMsg keyGen encrypt)
    (hEval : IsPPTOn encServerEvalInput encBits
      (fun ⟨n, pk, corpus, ct⟩ => serverEval n pk corpus ct)) :
    Game.Indistinguishable
      (fun adv n => ProbComp.eval (serverViewGameOn valid keyGen encrypt serverEval adv false n))
      (fun adv n => ProbComp.eval (serverViewGameOn valid keyGen encrypt serverEval adv true n))
      (ServerViewAdversary.IsPPT encMsg) := by
  refine Game.Indistinguishable.of_reduction hCPA (serverViewToCpa serverEval)
    (fun adv hAdv => serverViewToCpa_isPPT hEval hAdv) fun adv _ => ?_
  have hzero : Negligible (fun _ : ℕ => (0 : ℝ≥0)) := fun _ => by simp
  refine ⟨fun _ => 1, fun _ => 0, PolynomiallyBounded.const 1, hzero, fun n => ?_⟩
  simp only [Nat.cast_one, one_mul, add_zero, eval_gameOn_serverViewToCpa]
  exact le_rfl

end AsymptoticPPT

/-! ### Part 3: Three-Party Non-Interactive Protocol in `Cslib.Crypto.Protocols.MPC` -/

section ThreePartyMPC

variable {PK SK QueryMsg R CT Corpus CTOut Result : Type}

/-- Party index `0`: the LLM Server (holds `(pk, sk)` and decrypts the masked token matrix). -/
abbrev partyLLM : Fin 3 := 0

/-- Party index `1`: the Client (holds query `q` and encryption coins `r`). -/
abbrev partyClient : Fin 3 := 1

/-- Party index `2`: the honest-but-curious Retrieval Server (holds plaintext `corpus`). -/
abbrev partyServer : Fin 3 := 2

/-- Party input types for the 3-party GoldenRetriever architecture (`main.tex`, Section 3). -/
abbrev goldenRetrieverIn (QueryMsg Corpus : Type) : Fin 3 → Type
  | ⟨0, _⟩ => Unit
  | ⟨1, _⟩ => QueryMsg
  | ⟨2, _⟩ => Corpus

/-- Party coin types: LLM server samples `(pk, sk)`, Client samples encryption coins `r`,
Retrieval server is deterministic (`Unit`). -/
abbrev goldenRetrieverCoins (PK SK R : Type) : Fin 3 → Type
  | ⟨0, _⟩ => PK × SK
  | ⟨1, _⟩ => R
  | ⟨2, _⟩ => Unit

/-- Party output types: only the LLM Server outputs the decrypted retrieval `Result`; Client and
Retrieval Server output `Unit` (`main.tex`, Section 3). -/
abbrev goldenRetrieverOut (Result : Type) : Fin 3 → Type
  | ⟨0, _⟩ => Result
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit

/-- The 4-message non-interactive communication schedule of GoldenRetriever (`main.tex`,
Sections 3 and 4.1):
1. `LLM → Client`: public key `pk`
2. `LLM → Server`: public/evaluation key `pk`
3. `Client → Server`: encrypted query `ct` (single-pass non-interactive!)
4. `Server → LLM`: full-structure encrypted masked token matrix `ctOut`. -/
abbrev goldenRetrieverSchedule (PK CT CTOut : Type) : Schedule 3 noOracleSpec :=
  [ .message partyLLM partyClient PK,
    .message partyLLM partyServer PK,
    .message partyClient partyServer CT,
    .message partyServer partyLLM CTOut ]

/-- Independent coin samplers for the 3-party GoldenRetriever protocol. -/
def goldenRetrieverSampleCoins (P : ExplicitCoinPKE PK SK QueryMsg R CT) :
    (i : Fin 3) → ProbComp (goldenRetrieverCoins PK SK R i)
  | ⟨0, _⟩ => P.keyGen
  | ⟨1, _⟩ => P.sampleCoins
  | ⟨2, _⟩ => pure ()

/-- The three-party GoldenRetriever protocol instantiated in `Cslib.Crypto.Protocols.MPC.Protocol`
for an explicit-coin public-key encryption scheme `P`, homomorphic server evaluator `serverEval`,
and LLM decryption/reconstruction routine `decryptOut`. -/
def goldenRetrieverProtocol (P : ExplicitCoinPKE PK SK QueryMsg R CT)
    (serverEval : Corpus → PK → CT → CTOut) (decryptOut : SK → CTOut → Result) :
    Protocol 3 noOracleSpec (goldenRetrieverSchedule PK CT CTOut)
      (goldenRetrieverIn QueryMsg Corpus)
      (goldenRetrieverCoins PK SK R)
      (goldenRetrieverOut Result) where
  sampleCoins := goldenRetrieverSampleCoins P
  steps :=
    -- Round 1: LLM sends pk to Client.
    .message (sender := partyLLM) (receiver := partyClient) (Msg := PK)
      (fun st => st.2.1) <|
    -- Round 2: LLM sends pk (and evaluation keys) to Retrieval Server.
    .message (sender := partyLLM) (receiver := partyServer) (Msg := PK)
      (fun st => st.1.2.1) <|
    -- Round 3: Client encrypts its query under pk with its coins r and sends ct to Server.
    .message (sender := partyClient) (receiver := partyServer) (Msg := CT)
      (fun st => P.encDet (st.1.2 rfl) st.1.1.1 st.1.1.2) <|
    -- Round 4: Server runs homomorphic retrieval on (corpus, pk, ct) and returns ctOut to LLM.
    .message (sender := partyServer) (receiver := partyLLM) (Msg := CTOut)
      (fun st => serverEval st.1.1.1.1 (st.1.2 rfl) (st.2 rfl)) <|
    -- Output extraction: LLM decrypts ctOut with sk.
    .done fun i st =>
      match i with
      | ⟨0, _⟩ => decryptOut st.1.1.1.1.2.2 (st.2 rfl)
      | ⟨1, _⟩ => ()
      | ⟨2, _⟩ => ()

/-- Ideal deterministic 3-party retrieval functionality: LLM receives `idealRetrieve q corpus`,
while Client and Retrieval Server receive `Unit`. -/
def goldenRetrieverIdealFunc (idealRetrieve : QueryMsg → Corpus → Result) :
    ((i : Fin 3) → goldenRetrieverIn QueryMsg Corpus i) →
      (i : Fin 3) → goldenRetrieverOut Result i :=
  fun x i =>
    match i with
    | ⟨0, _⟩ => idealRetrieve (x partyClient) (x partyServer)
    | ⟨1, _⟩ => ()
    | ⟨2, _⟩ => ()

/-- Assemble the honest-but-curious Retrieval Server's `PartyView` from its corpus, public key
`pk`, and received query ciphertext `ct`. -/
def mkServerView (corpus : Corpus) (pk : PK) (ct : CT) :
    PartyView (goldenRetrieverIn QueryMsg Corpus) (goldenRetrieverCoins PK SK R)
      (goldenRetrieverSchedule PK CT CTOut) partyServer where
  input := corpus
  coins := ()
  received :=
    ( fun h => (by decide : partyServer ≠ partyClient) h |>.elim,
      fun _ => pk,
      fun _ => ct,
      fun h => (by decide : partyServer ≠ partyLLM) h |>.elim,
      () )

/-- Semi-honest simulator for the corrupted Retrieval Server coalition `{partyServer}`:
using ONLY the server's plaintext `corpus` and a fixed dummy query `qDummy`, it samples a fresh
key pair and encryption coins and outputs the simulated `PartyView`. -/
def goldenRetrieverServerSimulator (P : ExplicitCoinPKE PK SK QueryMsg R CT) (qDummy : QueryMsg) :
    CoalitionSimulator (goldenRetrieverSchedule PK CT CTOut)
      (goldenRetrieverIn QueryMsg Corpus)
      (goldenRetrieverCoins PK SK R)
      (goldenRetrieverOut Result) {partyServer} :=
  fun x _ => do
    let keys ← P.keyGen
    let r ← P.sampleCoins
    return singletonView (mkServerView (x ⟨partyServer, Finset.mem_singleton_self _⟩)
      keys.1 (P.encDet keys.1 qDummy r))

/-- Two-stage CPA reduction corresponding to a Goldreich joint view-and-output distinguisher `D`
against the corrupted Retrieval Server `{partyServer}`. -/
def mpcServerCpaReduction (idealRetrieve : QueryMsg → Corpus → Result)
    (qDummy : QueryMsg)
    (x : (i : Fin 3) → goldenRetrieverIn QueryMsg Corpus i)
    (D : ((i : ({partyServer} : Finset (Fin 3))) →
        PartyView (goldenRetrieverIn QueryMsg Corpus) (goldenRetrieverCoins PK SK R)
          (goldenRetrieverSchedule PK CT CTOut) i) ×
        ((i : Fin 3) → goldenRetrieverOut Result i) → ProbComp Bool) :
    TwoStage PK (MessagePair QueryMsg) CT Bool PK where
  choose pk := pure (⟨qDummy, x partyClient⟩, pk)
  guess pk ct :=
    D (singletonView (mkServerView (x partyServer) pk ct),
      goldenRetrieverIdealFunc idealRetrieve x)

/-- Assemble the 3-party coin tuple from LLM keys `keys` and Client coins `r`. -/
private def mkGoldenCoins (keys : PK × SK) (r : R) :
    (i : Fin 3) → goldenRetrieverCoins PK SK R i :=
  Fin.cons (α := goldenRetrieverCoins PK SK R) keys
    (Fin.cons (α := fun j : Fin 2 => goldenRetrieverCoins PK SK R j.succ) r
      (Fin.cons (α := fun j : Fin 1 => goldenRetrieverCoins PK SK R j.succ.succ) ()
        (fun i => i.elim0)))

/-- Helper: `PMF.bind` depends only on the continuation over the support of the base PMF. -/
private theorem pmf_bind_congr_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

/-- Unfold `OracleComp.pi` for the 3-party GoldenRetriever coin samplers into `(keys, r)`. -/
private theorem eval_pi_goldenRetrieverCoins (P : ExplicitCoinPKE PK SK QueryMsg R CT) :
    ProbComp.eval (OracleComp.pi (goldenRetrieverSampleCoins P)) =
      (ProbComp.eval P.keyGen).bind fun keys =>
        (ProbComp.eval P.sampleCoins).map fun r => mkGoldenCoins keys r := by
  have hpi : OracleComp.pi (goldenRetrieverSampleCoins P) =
      (P.keyGen >>= fun keys =>
        Fin.cons keys <$> (P.sampleCoins >>= fun r =>
          Fin.cons r <$> ((pure () : ProbComp Unit) >>= fun u =>
            Fin.cons u <$> (pure fun i : Fin 0 => i.elim0)))) := rfl
  rw [hpi]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind,
    PMF.map_bind, PMF.pure_map]
  rfl

/-- **Goldreich semi-honest privacy of the 3-party GoldenRetriever protocol (`main.tex`,
Sections 3 and 5.2)**: assuming homomorphic retrieval correctness on supported keys and coins,
the honest-but-curious Retrieval Server's Goldreich joint view-and-output `MPC.semiHonestAdvantage`
(with dummy-query simulator `goldenRetrieverServerSimulator`) equals the exact two-stage IND-CPA
advantage `P.cpaAdvantage` of `mpcServerCpaReduction` against `P`. -/
theorem goldenRetrieverProtocol_semiHonestAdvantage_eq_cpaAdvantage
    (P : ExplicitCoinPKE PK SK QueryMsg R CT)
    (serverEval : Corpus → PK → CT → CTOut)
    (decryptOut : SK → CTOut → Result)
    (idealRetrieve : QueryMsg → Corpus → Result)
    (hCorrect : ∀ keys ∈ (ProbComp.eval P.keyGen).support,
      ∀ r ∈ (ProbComp.eval P.sampleCoins).support,
      ∀ q corpus,
        decryptOut keys.2 (serverEval corpus keys.1 (P.encDet keys.1 q r)) =
          idealRetrieve q corpus)
    (qDummy : QueryMsg)
    (x : (i : Fin 3) → goldenRetrieverIn QueryMsg Corpus i)
    (D : ((i : ({partyServer} : Finset (Fin 3))) →
        PartyView (goldenRetrieverIn QueryMsg Corpus) (goldenRetrieverCoins PK SK R)
          (goldenRetrieverSchedule PK CT CTOut) i) ×
        ((i : Fin 3) → goldenRetrieverOut Result i) → ProbComp Bool) :
    MPC.semiHonestAdvantage
        (goldenRetrieverProtocol P serverEval decryptOut) noOracleWorld
        (Functionality.ofDeterministic (goldenRetrieverIdealFunc idealRetrieve))
        {partyServer} (goldenRetrieverServerSimulator P qDummy) x D =
      P.cpaAdvantage (mpcServerCpaReduction idealRetrieve qDummy x D) := by
  have hIdeal : ProbComp.eval
      (idealJoint (Functionality.ofDeterministic (goldenRetrieverIdealFunc idealRetrieve))
        {partyServer} (goldenRetrieverServerSimulator P qDummy) x >>= D) =
      ProbComp.eval
        (P.toPKE.cpaExperiment (fun _ _ _ => true)
          (mpcServerCpaReduction idealRetrieve qDummy x D) false) := by
    simp only [idealJoint, Functionality.ofDeterministic, goldenRetrieverServerSimulator,
      PKE.cpaExperiment, ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, lrExperiment,
      mpcServerCpaReduction, pure_bind, bind_assoc, MessagePair.select_false, ↓reduceIte]
    rfl
  have hReal : ((goldenRetrieverProtocol P serverEval decryptOut).realJoint noOracleWorld
        {partyServer} x).bind (fun res => ProbComp.eval (D res)) =
      ProbComp.eval
        (P.toPKE.cpaExperiment (fun _ _ _ => true)
          (mpcServerCpaReduction idealRetrieve qDummy x D) true) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq]
    simp only [goldenRetrieverProtocol, PMF.map_bind, PMF.bind_map, eval_pi_goldenRetrieverCoins,
      PMF.bind_bind, Function.comp_def]
    rw [PKE.cpaExperiment]
    simp only [ExplicitCoinPKE.toPKE, ExplicitCoinPKE.encrypt, lrExperiment, mpcServerCpaReduction,
      pure_bind, bind_assoc, MessagePair.select_true, ↓reduceIte, ProbComp.eval_bind]
    refine pmf_bind_congr_on_support (ProbComp.eval P.keyGen) _ _ fun keys hkeys => ?_
    refine pmf_bind_congr_on_support (ProbComp.eval P.sampleCoins) _ _ fun r hr => ?_
    rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_message,
      Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
    congr 2
    refine Prod.ext ?_ ?_
    · funext ⟨j, hj⟩
      obtain rfl := Finset.mem_singleton.mp hj
      apply PartyView.ext
      · rfl
      · rfl
      · refine Prod.ext (Round.received_message_eq_of_ne
            (show (⟨partyServer, hj⟩ : ({partyServer} : Finset (Fin 3))).1 ≠ partyClient by
              dsimp only; decide) _ _) ?_
        refine Prod.ext (Round.received_message_ext fun _ => rfl) ?_
        refine Prod.ext (Round.received_message_ext fun _ => rfl) ?_
        refine Prod.ext (Round.received_message_eq_of_ne
          (show (⟨partyServer, hj⟩ : ({partyServer} : Finset (Fin 3))).1 ≠ partyLLM by
            dsimp only; decide) _ _) rfl
    · funext i
      fin_cases i
      · exact hCorrect keys hkeys r hr (x partyClient) (x partyServer)
      · rfl
      · rfl
  rw [MPC.semiHonestAdvantage, ExplicitCoinPKE.cpaAdvantage, Experiment.advantage, hIdeal, hReal]

end ThreePartyMPC

/-! ### Part 4: Sharpness — Access-Pattern Leakage Without Full-Structure Return -/

/-- **Sharpness of Full-Structure Return (`main.tex`, Sections 4.5 and 5.2)**:
if an encrypted retrieval server returns only the ciphertexts of selected documents as a
variable-length list of length `selectedCount q` (rather than returning the full `B × T` masked
structure), then for any two queries `q₀, q₁` selecting different numbers of documents, an
explicit length-inspecting distinguisher achieves advantage `1` even under any underlying
encryption scheme (including a perfectly hiding scheme with zero IND-CPA advantage). -/
theorem variableLength_access_pattern_leakage {PK SK QueryMsg Ciphertext OutElem : Type}
    (E : PKE PK SK QueryMsg Ciphertext)
    (leakyEval : PK → Ciphertext → QueryMsg → ProbComp (List OutElem))
    (selectedCount : QueryMsg → ℕ)
    (hlen : ∀ pk ct q, ∀ out ∈ (ProbComp.eval (leakyEval pk ct q)).support,
      out.length = selectedCount q)
    {q₀ q₁ : QueryMsg} (hne : selectedCount q₀ ≠ selectedCount q₁) :
    ∃ D : List OutElem → ProbComp Bool,
      Game.advantage
        (ProbComp.eval do
          let keys ← E.keyGen
          let ct ← E.encrypt keys.1 q₀
          let out ← leakyEval keys.1 ct q₀
          D out)
        (ProbComp.eval do
          let keys ← E.keyGen
          let ct ← E.encrypt keys.1 q₁
          let out ← leakyEval keys.1 ct q₁
          D out) = 1 := by
  refine ⟨fun out => pure (decide (out.length = selectedCount q₀)), ?_⟩
  have h0 : ProbComp.eval (do
      let keys ← E.keyGen
      let ct ← E.encrypt keys.1 q₀
      let out ← leakyEval keys.1 ct q₀
      pure (decide (out.length = selectedCount q₀))) = PMF.pure true := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have hinner : ∀ pk ct,
        (ProbComp.eval (leakyEval pk ct q₀)).bind
          (fun out => PMF.pure (decide (out.length = selectedCount q₀))) = PMF.pure true := by
      intro pk ct
      change (ProbComp.eval (leakyEval pk ct q₀)).map
          (fun out => decide (out.length = selectedCount q₀)) = PMF.pure true
      have hmap : (ProbComp.eval (leakyEval pk ct q₀)).map
          (fun out => decide (out.length = selectedCount q₀)) =
          (ProbComp.eval (leakyEval pk ct q₀)).map (Function.const _ true) :=
        PMF.map_congr_on_support _ _ _ fun out hout => by simp [hlen pk ct q₀ out hout]
      rw [hmap, PMF.map_const]
    simp [hinner, PMF.bind_const]
  have h1 : ProbComp.eval (do
      let keys ← E.keyGen
      let ct ← E.encrypt keys.1 q₁
      let out ← leakyEval keys.1 ct q₁
      pure (decide (out.length = selectedCount q₀))) = PMF.pure false := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have hinner : ∀ pk ct,
        (ProbComp.eval (leakyEval pk ct q₁)).bind
          (fun out => PMF.pure (decide (out.length = selectedCount q₀))) = PMF.pure false := by
      intro pk ct
      change (ProbComp.eval (leakyEval pk ct q₁)).map
          (fun out => decide (out.length = selectedCount q₀)) = PMF.pure false
      have hmap : (ProbComp.eval (leakyEval pk ct q₁)).map
          (fun out => decide (out.length = selectedCount q₀)) =
          (ProbComp.eval (leakyEval pk ct q₁)).map (Function.const _ false) :=
        PMF.map_congr_on_support _ _ _ fun out hout => by
          simp [hlen pk ct q₁ out hout, hne.symm]
      rw [hmap, PMF.map_const]
    simp [hinner, PMF.bind_const]
  rw [h0, h1, Game.advantage_pure_false, Game.succProbability]
  simp

/-! ### Part 5: Unconditional Non-Degenerate Intended-Domain Witness (ElGamal over `(ZMod 7)ˣ`) -/

/-- Generator `3` of the cyclic multiplicative group `(ZMod 7)ˣ`. -/
private def elGamalGen : (ZMod 7)ˣ :=
  Units.mkOfMulEqOne 3 5 (by decide)

/-- Concrete ElGamal `ExplicitCoinPKE` over `(ZMod 7)ˣ` supporting homomorphic
ciphertext–plaintext multiplication (`(g^r, pk^r * m) ↦ (g^r, pk^r * m * c_i)`). -/
private noncomputable def elGamalWitnessPKE :
    ExplicitCoinPKE (ZMod 7)ˣ (Fin 6) (ZMod 7)ˣ (Fin 6) ((ZMod 7)ˣ × (ZMod 7)ˣ) where
  keyGen := do
    let sk ← ProbComp.uniform (Fin 6)
    return (elGamalGen ^ (sk : ℕ), sk)
  sampleCoins := ProbComp.uniform (Fin 6)
  encDet pk m r := (elGamalGen ^ (r : ℕ), pk ^ (r : ℕ) * m)
  dec sk ct := some (ct.2 * (ct.1 ^ (sk : ℕ))⁻¹)

/-- Unconditional non-degenerate witness inhabiting the 3-party GoldenRetriever protocol over
multiplicative ElGamal on `(ZMod 7)ˣ` with a `B = 3` corpus where two distinct queries produce
different selected document counts (`1` vs. `2`), verifying exact protocol correctness, the
exact Goldreich semi-honest CPA reduction, and the selection-count separation. -/
theorem security_protocol_nonvacuity_witness :
    ∃ (P : ExplicitCoinPKE (ZMod 7)ˣ (Fin 6) (ZMod 7)ˣ (Fin 6) ((ZMod 7)ˣ × (ZMod 7)ˣ))
      (serverEval : (Fin 3 → (ZMod 7)ˣ) → (ZMod 7)ˣ → ((ZMod 7)ˣ × (ZMod 7)ˣ) →
        (Fin 3 → (ZMod 7)ˣ × (ZMod 7)ˣ))
      (decryptOut : Fin 6 → (Fin 3 → (ZMod 7)ˣ × (ZMod 7)ˣ) → (Fin 3 → (ZMod 7)ˣ))
      (idealRetrieve : (ZMod 7)ˣ → (Fin 3 → (ZMod 7)ˣ) → (Fin 3 → (ZMod 7)ˣ))
      (corpus : Fin 3 → (ZMod 7)ˣ)
      (q₀ q₁ : (ZMod 7)ˣ),
      q₀ ≠ q₁ ∧
      (∀ keys ∈ (ProbComp.eval P.keyGen).support,
        ∀ r ∈ (ProbComp.eval P.sampleCoins).support,
        ∀ q c,
          decryptOut keys.2 (serverEval c keys.1 (P.encDet keys.1 q r)) =
            idealRetrieve q c) ∧
      (∀ D,
        MPC.semiHonestAdvantage
            (goldenRetrieverProtocol P serverEval decryptOut) noOracleWorld
            (Functionality.ofDeterministic (goldenRetrieverIdealFunc idealRetrieve))
            {partyServer} (goldenRetrieverServerSimulator P q₀)
            (fun i => match i with | ⟨0, _⟩ => () | ⟨1, _⟩ => q₁ | ⟨2, _⟩ => corpus) D =
          P.cpaAdvantage
            (mpcServerCpaReduction idealRetrieve q₀
              (fun i => match i with | ⟨0, _⟩ => () | ⟨1, _⟩ => q₁ | ⟨2, _⟩ => corpus) D)) ∧
      (Finset.univ.filter (fun i : Fin 3 => idealRetrieve q₀ corpus i = 1)).card ≠
        (Finset.univ.filter (fun i : Fin 3 => idealRetrieve q₁ corpus i = 1)).card := by
  let corpus : Fin 3 → (ZMod 7)ˣ :=
    fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => elGamalGen | ⟨2, _⟩ => elGamalGen
  let idealRetrieve : (ZMod 7)ˣ → (Fin 3 → (ZMod 7)ˣ) → (Fin 3 → (ZMod 7)ˣ) :=
    fun q c i => q * c i
  let serverEval : (Fin 3 → (ZMod 7)ˣ) → (ZMod 7)ˣ → ((ZMod 7)ˣ × (ZMod 7)ˣ) →
      (Fin 3 → (ZMod 7)ˣ × (ZMod 7)ˣ) :=
    fun c _ ct i => (ct.1, ct.2 * c i)
  let decryptOut : Fin 6 → (Fin 3 → (ZMod 7)ˣ × (ZMod 7)ˣ) → (Fin 3 → (ZMod 7)ˣ) :=
    fun sk ctOut i => (ctOut i).2 * ((ctOut i).1 ^ (sk : ℕ))⁻¹
  let q₀ : (ZMod 7)ˣ := 1
  let q₁ : (ZMod 7)ˣ := elGamalGen⁻¹
  have hCorrect : ∀ keys ∈ (ProbComp.eval elGamalWitnessPKE.keyGen).support,
      ∀ r ∈ (ProbComp.eval elGamalWitnessPKE.sampleCoins).support,
      ∀ q c,
        decryptOut keys.2 (serverEval c keys.1 (elGamalWitnessPKE.encDet keys.1 q r)) =
          idealRetrieve q c := by
    intro keys hkeys r _ q c
    simp only [elGamalWitnessPKE, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
    obtain ⟨sk, _, rfl⟩ := hkeys
    funext i
    simp only [decryptOut, serverEval, idealRetrieve, elGamalWitnessPKE]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (sk : ℕ) (r : ℕ)]
    have hcancel : ∀ a b d : (ZMod 7)ˣ, a * b * d * a⁻¹ = b * d := fun a b d => by
      rw [mul_assoc a b d, mul_comm a (b * d), mul_assoc, mul_inv_cancel, mul_one]
    exact hcancel _ _ _
  refine ⟨elGamalWitnessPKE, serverEval, decryptOut, idealRetrieve, corpus, q₀, q₁,
    ?_, hCorrect, ?_, ?_⟩
  · decide
  · intro D
    exact goldenRetrieverProtocol_semiHonestAdvantage_eq_cpaAdvantage elGamalWitnessPKE
      serverEval decryptOut idealRetrieve hCorrect q₀
      (fun i => match i with | ⟨0, _⟩ => () | ⟨1, _⟩ => q₁ | ⟨2, _⟩ => corpus) D
  · decide

end Papers.arxiv_2607_29019

