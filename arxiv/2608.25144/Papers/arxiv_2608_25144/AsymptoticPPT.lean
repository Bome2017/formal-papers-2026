module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Diikun, "CA-less Mutual Co-Signing
   of Documents over a Unidirectional Visual Channel with Transported Hardware Attestation",
   arXiv:2608.25144, https://arxiv.org/abs/2608.25144. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2608_25144.Protocol

/-!
# Uniform Strict PPT Security under `Cslib.Crypto.HashFamily` and `WordSignatureScheme.EUFCMA`

This module complements the concrete byte-level reductions in `AnchorBinding`, `Inseparability`,
and `TamperEvidence` by proving uniform strict PPT (`IsPPT` / `IsOraclePPT`) security directly
against the upstream `CslibFrontier` cryptographic definitions `Cslib.Crypto.HashFamily`
(`CollisionResistant`) and `Cslib.Crypto.WordSignatureScheme.EUFCMA`.

## Main definitions

* `Papers.arxiv_2608_25144.wordAnchor1`, `wordAnchor2`, `wordMsgA`, `wordMsgB`: prefix-free
  bit-word instantiations of the two-stage hash anchors and role-separated chained signing
  messages.
* `Papers.arxiv_2608_25144.wordBindGame`, `wordBindToCR`: uniform PPT anchor-binding game and
  reduction to `Cslib.Crypto.collisionGame`.
* `Papers.arxiv_2608_25144.wordInsepGame`, `wordInsepToForger`: uniform oracle-PPT
  co-signature inseparability game and reduction to `Cslib.Crypto.WordSignatureScheme.eufCmaGame`.
* `Papers.arxiv_2608_25144.wordTamperGame`, `wordTamperToForger`, `wordTamperToCR`: uniform
  oracle-PPT tamper-evidence game and reductions to `WordSignatureScheme.eufCmaGame` and
  `collisionGame`.

## Main results

* `Papers.arxiv_2608_25144.theorem1_word_anchor_binding_ppt`: `HashFamily H` implies negligible
  anchor-binding advantage for every strict PPT adversary (`IsPPT`).
* `Papers.arxiv_2608_25144.theorem2_word_inseparability_ppt`: `WordSignatureScheme.EUFCMA S`
  and `HashFamily H` imply negligible inseparability advantage for every strict oracle-PPT
  adversary (`IsOraclePPT`).
* `Papers.arxiv_2608_25144.theorem3_word_tamper_evidence_ppt`: `WordSignatureScheme.EUFCMA S`
  and `HashFamily H` imply negligible tamper-evidence advantage for every strict oracle-PPT
  adversary (`IsOraclePPT`).
-/

public section

namespace Papers.arxiv_2608_25144

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Prefix-free bit-word anchors and chained messages -/

/-- Bit-word first-anchor preimage `encPair(ver, c)`. -/
@[expose] def wordAnchor1Pre (ver c : List Bool) : List Bool :=
  encPair encBits encBits (ver, c)

/-- Bit-word first anchor `h_1(c) = H(k, encPair(ver, c))`. -/
@[expose] def wordAnchor1 (H : List Bool → List Bool → List Bool)
    (ver k c : List Bool) : List Bool :=
  H k (wordAnchor1Pre ver c)

/-- Bit-word second-anchor preimage `encPair(ver, encPair(h_1, id_B))`. -/
@[expose] def wordAnchor2Pre (ver h1 idB : List Bool) : List Bool :=
  encPair encBits (encPair encBits encBits) (ver, (h1, idB))

/-- Bit-word second anchor `h_2(h_1, id_B) = H(k, encPair(ver, encPair(h_1, id_B)))`. -/
@[expose] def wordAnchor2 (H : List Bool → List Bool → List Bool)
    (ver k h1 idB : List Bool) : List Bool :=
  H k (wordAnchor2Pre ver h1 idB)

/-- Role-separated initiator message `m_A = false :: encPair(id, h_1)`. -/
@[expose] def wordMsgA (id h1 : List Bool) : List Bool :=
  false :: encPair encBits encBits (id, h1)

/-- Role-separated chained responder message
`m_B = true :: encPair(id, encPair(h_2, encPair(pk_A, σ_A)))`. -/
@[expose] def wordMsgB (id h2 pkA sigA : List Bool) : List Bool :=
  true :: encPair encBits (encPair encBits (encPair encBits encBits)) (id, (h2, (pkA, sigA)))

theorem wordMsgA_ne_wordMsgB (id₁ h1 id₂ h2 pkA sigA : List Bool) :
    wordMsgA id₁ h1 ≠ wordMsgB id₂ h2 pkA sigA := by
  intro h
  cases h

theorem wordMsgA_injective {id₁ h₁ id₂ h₂ : List Bool}
    (heq : wordMsgA id₁ h₁ = wordMsgA id₂ h₂) : id₁ = id₂ ∧ h₁ = h₂ := by
  have hpair := (encPair encBits encBits).injective (List.cons.inj heq).2
  exact Prod.mk.inj hpair

theorem wordMsgB_injective {id₁ h₁ pk₁ σ₁ id₂ h₂ pk₂ σ₂ : List Bool}
    (heq : wordMsgB id₁ h₁ pk₁ σ₁ = wordMsgB id₂ h₂ pk₂ σ₂) :
    id₁ = id₂ ∧ h₁ = h₂ ∧ pk₁ = pk₂ ∧ σ₁ = σ₂ := by
  have hpair := (encPair encBits (encPair encBits (encPair encBits encBits))).injective
    (List.cons.inj heq).2
  have ⟨hid, hrest⟩ := Prod.mk.inj hpair
  have ⟨hh, hrest2⟩ := Prod.mk.inj hrest
  have ⟨hpk, hsig⟩ := Prod.mk.inj hrest2
  exact ⟨hid, hh, hpk, hsig⟩

private theorem computableInPolyTime_wordAnchor1Pre {γ : Type} {encIn : γ ↪ List Bool}
    (ver : List Bool) {c : γ → List Bool} (hc : ComputableInPolyTime c encIn encBits) :
    ComputableInPolyTime (fun x => wordAnchor1Pre ver (c x)) encIn encBits :=
  ((ComputableInPolyTime.const ver).prod hc).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_wordAnchor2Pre {γ : Type} {encIn : γ ↪ List Bool}
    (ver : List Bool) {h1 idB : γ → List Bool}
    (hh1 : ComputableInPolyTime h1 encIn encBits)
    (hidB : ComputableInPolyTime idB encIn encBits) :
    ComputableInPolyTime (fun x => wordAnchor2Pre ver (h1 x) (idB x)) encIn encBits :=
  ((ComputableInPolyTime.const ver).prod (hh1.prod hidB)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_wordMsgA {γ : Type} {encIn : γ ↪ List Bool}
    {id h1 : γ → List Bool}
    (hid : ComputableInPolyTime id encIn encBits)
    (hh1 : ComputableInPolyTime h1 encIn encBits) :
    ComputableInPolyTime (fun x => wordMsgA (id x) (h1 x)) encIn encBits := by
  have hpair : ComputableInPolyTime (fun x => encPair encBits encBits (id x, h1 x))
      encIn encBits := (hid.prod hh1).of_enc_eq fun _ => rfl
  simpa [wordMsgA] using ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) hpair

private theorem computableInPolyTime_wordMsgB {γ : Type} {encIn : γ ↪ List Bool}
    {id h2 pkA sigA : γ → List Bool}
    (hid : ComputableInPolyTime id encIn encBits)
    (hh2 : ComputableInPolyTime h2 encIn encBits)
    (hpkA : ComputableInPolyTime pkA encIn encBits)
    (hsigA : ComputableInPolyTime sigA encIn encBits) :
    ComputableInPolyTime (fun x => wordMsgB (id x) (h2 x) (pkA x) (sigA x)) encIn encBits := by
  have hpair : ComputableInPolyTime
      (fun x => encPair encBits (encPair encBits (encPair encBits encBits))
        (id x, (h2 x, (pkA x, sigA x)))) encIn encBits :=
    (hid.prod (hh2.prod (hpkA.prod hsigA))).of_enc_eq fun _ => rfl
  simpa [wordMsgB] using ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hpair

/-! ### Uniform Strict PPT Theorem 1 (Anchor Binding under `Cslib.Crypto.HashFamily`) -/

/-- Output of a word-level anchor-binding adversary: `tag = false` denotes stage-1 `(c₁, c₂)`
encoded as `(c₁, _)` and `(c₂, _)`; `tag = true` denotes stage-2 `((h₁, idB₁), (h₁', idB₂))`. -/
abbrev WordBindOutput := Bool × (List Bool × List Bool) × (List Bool × List Bool)

/-- Canonical bit-string encoding of `WordBindOutput`. -/
abbrev encWordBindOutput : WordBindOutput ↪ List Bool :=
  encPair encBool (encPair (encPair encBits encBits) (encPair encBits encBits))

/-- Winning test for the bit-word anchor-binding game (Definition 1). -/
def wordBindWins (H : List Bool → List Bool → List Bool) (ver k : List Bool)
    (out : WordBindOutput) : Bool :=
  if out.1 then
    ((out.2.1.1 != out.2.2.1) || (out.2.1.2 != out.2.2.2)) &&
      (wordAnchor2 H ver k out.2.1.1 out.2.1.2 == wordAnchor2 H ver k out.2.2.1 out.2.2.2)
  else
    (out.2.1.1 != out.2.2.1) &&
      (wordAnchor1 H ver k out.2.1.1 == wordAnchor1 H ver k out.2.2.1)

/-- Uniform keyed anchor-binding experiment against a `HashFamily`. -/
noncomputable def wordBindGame (H : List Bool → List Bool → List Bool) (ver : List Bool)
    (adversary : ℕ → List Bool → ProbComp WordBindOutput) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let out ← adversary n k
  return wordBindWins H ver k out

/-- Deterministic collision extraction from `WordBindOutput`. -/
def wordBindExtract (ver : List Bool) (out : WordBindOutput) : List Bool × List Bool :=
  if out.1 then
    (wordAnchor2Pre ver out.2.1.1 out.2.1.2, wordAnchor2Pre ver out.2.2.1 out.2.2.2)
  else
    (wordAnchor1Pre ver out.2.1.1, wordAnchor1Pre ver out.2.2.1)

/-- Black-box uniform PPT collision finder reduced from a word-level anchor-binding adversary. -/
def wordBindToCR (ver : List Bool)
    (adversary : ℕ → List Bool → ProbComp WordBindOutput) : CollisionFinder :=
  fun n k => wordBindExtract ver <$> adversary n k

/-- `wordBindToCR` preserves uniform strict PPT (`IsPPT`). -/
theorem isPPT_wordBindToCR (ver : List Bool)
    {adversary : ℕ → List Bool → ProbComp WordBindOutput}
    (hPPT : IsPPT encWordBindOutput adversary) :
    IsPPT (encPair encBits encBits) (wordBindToCR ver adversary) := by
  have hextract : ComputableInPolyTime (wordBindExtract ver) encWordBindOutput
      (encPair encBits encBits) := by
    have htag := ComputableInPolyTime.fst encBool
      (encPair (encPair encBits encBits) (encPair encBits encBits))
    have hbody := ComputableInPolyTime.snd encBool
      (encPair (encPair encBits encBits) (encPair encBits encBits))
    have h1 := hbody.fst'
    have h2 := hbody.snd'
    have hstage2 : ComputableInPolyTime
        (fun out : WordBindOutput =>
          (wordAnchor2Pre ver out.2.1.1 out.2.1.2, wordAnchor2Pre ver out.2.2.1 out.2.2.2))
        encWordBindOutput (encPair encBits encBits) :=
      (computableInPolyTime_wordAnchor2Pre ver h1.fst' h1.snd').prod
        (computableInPolyTime_wordAnchor2Pre ver h2.fst' h2.snd')
    have hstage1 : ComputableInPolyTime
        (fun out : WordBindOutput =>
          (wordAnchor1Pre ver out.2.1.1, wordAnchor1Pre ver out.2.2.1))
        encWordBindOutput (encPair encBits encBits) :=
      (computableInPolyTime_wordAnchor1Pre ver h1.fst').prod
        (computableInPolyTime_wordAnchor1Pre ver h2.fst')
    exact (ComputableInPolyTime.cond' htag hstage2 hstage1).of_enc_eq fun out => by
      rcases out with ⟨b, x, y⟩
      cases b <;> rfl
  exact (hPPT.on.map hextract).isPPT

/-- **Uniform Strict PPT Theorem 1 (Anchor Binding)**: if `H` is a `Cslib.Crypto.HashFamily`,
every uniform strict PPT anchor-binding adversary has negligible advantage. -/
theorem theorem1_word_anchor_binding_ppt {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (ver : List Bool)
    (adversary : ℕ → List Bool → ProbComp WordBindOutput)
    (hPPT : IsPPT encWordBindOutput adversary) :
    Negligible fun n => Game.succProbability (ProbComp.eval (wordBindGame H ver adversary n)) := by
  refine negligible_of_le
    (hH.collisionResistant.negligible (wordBindToCR ver adversary) (isPPT_wordBindToCR ver hPPT))
    fun n => ?_
  apply Game.succProbability_mono
  simp only [wordBindGame, collisionGame, wordBindToCR, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ _ fun k _ =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  by_cases hwin : wordBindWins H ver k out = true
  · have hcol : isCollision H (fun _ _ => true) n k
        (wordBindExtract ver out).1 (wordBindExtract ver out).2 = true := by
      rw [isCollision_eq_true_iff]
      refine ⟨rfl, rfl, ?_⟩
      cases htag : out.1
      · simp only [wordBindWins, htag, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bne_iff_ne, beq_iff_eq] at hwin
        simp only [wordBindExtract, htag, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun heq => hwin.1 ?_, hwin.2⟩
        exact (Prod.mk.inj ((encPair encBits encBits).injective heq)).2
      · simp only [wordBindWins, htag, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          bne_iff_ne, beq_iff_eq] at hwin
        simp only [wordBindExtract, htag, ↓reduceIte]
        refine ⟨fun heq => ?_, hwin.2⟩
        have h2 := (Prod.mk.inj ((encPair encBits (encPair encBits encBits)).injective heq)).2
        have ⟨ha, hb⟩ := Prod.mk.inj h2
        rcases hwin.1 with hne1 | hne2
        · exact hne1 ha
        · exact hne2 hb
    rw [hwin, hcol]
  · rw [Bool.eq_false_iff.mpr hwin]
    simp

/-! ### Uniform Strict PPT Theorem 2 (Inseparability under `WordSignatureScheme.EUFCMA`) -/

/-- Decoded word-level inseparability query `(id, C, id_B, pk_A, σ_A)`. -/
abbrev WordInsepQuery := List Bool × List Bool × List Bool × List Bool × List Bool

/-- Canonical encoding of `WordInsepQuery`. -/
abbrev encWordInsepQuery : WordInsepQuery ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))

/-- Total polynomial-time decoder for `WordInsepQuery`. -/
def wordInsepQueryDecoder : Decoder encWordInsepQuery :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))

/-- Output of a word-level inseparability adversary `(id*, C*, id_B*, pk_A*, σ_A*, σ_B*)`. -/
abbrev WordInsepOutput := List Bool × List Bool × List Bool × List Bool × List Bool × List Bool

/-- Canonical encoding of `WordInsepOutput`. -/
abbrev encWordInsepOutput : WordInsepOutput ↪ List Bool :=
  encPair encBits
    (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits))))

/-- Adaptive word-level inseparability adversary: receives `(n, encPair(k, pk_B))`, queries `O_B`
with encoded `WordInsepQuery` words, and outputs `WordInsepOutput`. -/
abbrev WordInsepAdversary := ℕ → List Bool → WordOracleComp Unit WordInsepOutput

/-- Stateful `O_B` oracle for the word-level inseparability game (Definition 2). -/
def wordInsepOracle (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver k skB : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool × List Bool × List Bool)) ProbComp (List Bool) :=
  fun Q =>
    let (id, C, idB, pkA, sigA) := wordInsepQueryDecoder.decode request.2
    let h1 := wordAnchor1 H ver k C
    let mA := wordMsgA id h1
    if S.verify pkA mA sigA then do
      let h2 := wordAnchor2 H ver k h1 idB
      let mB := wordMsgB id h2 pkA sigA
      let sigB ← S.sign skB mB
      return (sigB, (id, h2, pkA, sigA) :: Q)
    else
      return ([], Q)

/-- Uniform word-level co-signature inseparability experiment (Definition 2). -/
noncomputable def wordInsepGame (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver : List Bool) (adversary : WordInsepAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let (pkB, skB) ← S.keyGen n
  let (out, Q) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (wordInsepOracle S H ver k skB))
    (adversary n (encPair encBits encBits (k, pkB)))).run []
  let (id, C, idB, pkA, sigA, sigB) := out
  let h1 := wordAnchor1 H ver k C
  let mA := wordMsgA id h1
  let h2 := wordAnchor2 H ver k h1 idB
  let mB := wordMsgB id h2 pkA sigA
  return S.verify pkA mA sigA && S.verify pkB mB sigB && !Q.contains (id, h2, pkA, sigA)

/-- Handler forwarding valid word-level `O_B` queries to the EUF-CMA signing oracle, truncating
replies to the scheme's polynomial signature-length bound `bound`. -/
private def wordInsepHandler (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver : List Bool) (bound : ℕ → ℕ → ℕ)
    (caller : ℕ × List Bool × List Bool) (request : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  let (id, C, idB, pkA, sigA) := wordInsepQueryDecoder.decode request.2
  let h1 := wordAnchor1 H ver caller.2.1 C
  let mA := wordMsgA id h1
  if S.verify pkA mA sigA then
    let h2 := wordAnchor2 H ver caller.2.1 h1 idB
    let mB := wordMsgB id h2 pkA sigA
    List.take (bound caller.1 mB.length) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mB)
  else
    pure []

/-- Uniform oracle-PPT EUF-CMA reduction `B(A)` for Theorem 2: samples `k ← {0,1}^n` internally,
forwards valid `O_B` queries to `O_Sign`, and outputs `(m_B*, σ_B*)`. -/
noncomputable def wordInsepToForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (ver : List Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : WordInsepAdversary) : Forger :=
  fun n pkB => do
    let k ← ProbOracleComp.sample (BitString.sampleList n)
    let out ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (wordInsepHandler S H ver bound (n, k, pkB)))
      (adversary n (encPair encBits encBits (k, pkB)))
    let (id, C, idB, pkA, sigA, sigB) := out
    let h1 := wordAnchor1 H ver k C
    let h2 := wordAnchor2 H ver k h1 idB
    return (wordMsgB id h2 pkA sigA, sigB)

/-- `wordInsepToForger` preserves uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_wordInsepToForger (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) (ver : List Bool)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : WordInsepAdversary} (hadversary : IsOraclePPT encWordInsepOutput adversary) :
    IsOraclePPT (encPair encBits encBits) (wordInsepToForger S H ver bound adversary) := by
  let encCaller : ℕ × List Bool × List Bool ↪ List Bool :=
    encPair encUnary (encPair encBits encBits)
  let encCallIn := encPair encCaller (encPair encUnit encBits)
  have hcal : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) => p.1)
      encCallIn encCaller := ComputableInPolyTime.fst _ _
  have hreq : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) => p.2.2)
      encCallIn encBits := (ComputableInPolyTime.snd _ _).snd'
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        wordInsepQueryDecoder.decode p.2.2)
      encCallIn encWordInsepQuery :=
    wordInsepQueryDecoder.computableInPolyTime.comp hreq
  have hid := hdec.fst'
  have hC := hdec.snd'.fst'
  have hidB := hdec.snd'.snd'.fst'
  have hpkA := hdec.snd'.snd'.snd'.fst'
  have hsigA := hdec.snd'.snd'.snd'.snd'
  have hk := hcal.snd'.fst'
  have hn := hcal.fst'
  have hh1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        wordAnchor1 H ver p.1.2.1 (wordInsepQueryDecoder.decode p.2.2).2.1)
      encCallIn encBits :=
    hH.polyTime.comp (hk.prod (computableInPolyTime_wordAnchor1Pre ver hC))
  have hmA := computableInPolyTime_wordMsgA hid hh1
  have hver : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        let q := wordInsepQueryDecoder.decode p.2.2
        S.verify q.2.2.2.1 (wordMsgA q.1 (wordAnchor1 H ver p.1.2.1 q.2.1)) q.2.2.2.2)
      encCallIn encBool :=
    S.computableInPolyTime_verify_comp hpkA hmA hsigA
  have hh2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        let q := wordInsepQueryDecoder.decode p.2.2
        wordAnchor2 H ver p.1.2.1 (wordAnchor1 H ver p.1.2.1 q.2.1) q.2.2.1)
      encCallIn encBits :=
    hH.polyTime.comp (hk.prod (computableInPolyTime_wordAnchor2Pre ver hh1 hidB))
  have hmB := computableInPolyTime_wordMsgB hid hh2 hpkA hsigA
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        let q := wordInsepQueryDecoder.decode p.2.2
        let h1 := wordAnchor1 H ver p.1.2.1 q.2.1
        let h2 := wordAnchor2 H ver p.1.2.1 h1 q.2.2.1
        bound p.1.1 (wordMsgB q.1 h2 q.2.2.2.1 q.2.2.2.2).length)
      encCallIn encUnary :=
    hbound.comp (hn.prod (ComputableInPolyTime.length_bits.comp hmB))
  have hhandlerPPT : IsOraclePPTOn encCallIn encBits
      (fun p => wordInsepHandler S H ver bound p.1 p.2) :=
    IsOraclePPTOn.cond hver
      (IsOraclePPTOn.query_take () hmB hlim)
      ((ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn (Operation := Unit))
  -- Resource bound for `interpret_preprocess_open'`: compute `bound caller.1 mB.length`.
  let encResIn := encPair encCaller encBits
  have hresCal : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × List Bool => p.1)
      encResIn encCaller := ComputableInPolyTime.fst _ _
  have hresDec : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool => wordInsepQueryDecoder.decode p.2)
      encResIn encWordInsepQuery :=
    wordInsepQueryDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hresH1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        wordAnchor1 H ver p.1.2.1 (wordInsepQueryDecoder.decode p.2).2.1)
      encResIn encBits :=
    hH.polyTime.comp
      (hresCal.snd'.fst'.prod (computableInPolyTime_wordAnchor1Pre ver hresDec.snd'.fst'))
  have hresH2 : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let q := wordInsepQueryDecoder.decode p.2
        wordAnchor2 H ver p.1.2.1 (wordAnchor1 H ver p.1.2.1 q.2.1) q.2.2.1)
      encResIn encBits :=
    hH.polyTime.comp (hresCal.snd'.fst'.prod
      (computableInPolyTime_wordAnchor2Pre ver hresH1 hresDec.snd'.snd'.fst'))
  have hresMB := computableInPolyTime_wordMsgB hresDec.fst' hresH2
    hresDec.snd'.snd'.snd'.fst' hresDec.snd'.snd'.snd'.snd'
  have hresPoly : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let q := wordInsepQueryDecoder.decode p.2
        let h1 := wordAnchor1 H ver p.1.2.1 q.2.1
        let h2 := wordAnchor2 H ver p.1.2.1 h1 q.2.2.1
        bound p.1.1 (wordMsgB q.1 h2 q.2.2.2.1 q.2.2.2.2).length)
      encResIn encUnary :=
    hbound.comp (hresCal.fst'.prod (ComputableInPolyTime.length_bits.comp hresMB))
  have hprep : ComputableInPolyTime
      (fun c : ℕ × List Bool × List Bool => (c.1, encPair encBits encBits (c.2.1, c.2.2)))
      encCaller (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl)
  have hrun : IsOraclePPTOn encCaller encWordInsepOutput
      (fun c => OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (wordInsepHandler S H ver bound c))
        (adversary c.1 (encPair encBits encBits (c.2.1, c.2.2)))) :=
    hadversary.on.interpret_preprocess_open' (operationEncoding := encUnit)
      (handler := wordInsepHandler S H ver bound) (prepare := _)
      (resources := fun c w =>
        let q := wordInsepQueryDecoder.decode w
        let h1 := wordAnchor1 H ver c.2.1 q.2.1
        let h2 := wordAnchor2 H ver c.2.1 h1 q.2.2.1
        bound c.1 (wordMsgB q.1 h2 q.2.2.2.1 q.2.2.2.2).length)
      hprep hhandlerPPT hresPoly fun c req reply hreply => by
        dsimp only [wordInsepHandler] at hreply
        split_ifs at hreply
        · obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
          exact List.length_take_le _ _
        · rw [OracleComp.eq_of_mem_supportWith_pure hreply]
          exact Nat.zero_le _
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × WordInsepOutput =>
        let (id, C, idB, pkA, sigA, sigB) := p.2
        let h1 := wordAnchor1 H ver p.1.2.1 C
        let h2 := wordAnchor2 H ver p.1.2.1 h1 idB
        (wordMsgB id h2 pkA sigA, sigB))
      (encPair encCaller encWordInsepOutput) (encPair encBits encBits) := by
    have hp1 := ComputableInPolyTime.fst encCaller encWordInsepOutput
    have hp2 := ComputableInPolyTime.snd encCaller encWordInsepOutput
    have h1 := hH.polyTime.comp
      (hp1.snd'.fst'.prod (computableInPolyTime_wordAnchor1Pre ver hp2.snd'.fst'))
    have h2 := hH.polyTime.comp
      (hp1.snd'.fst'.prod (computableInPolyTime_wordAnchor2Pre ver h1 hp2.snd'.snd'.fst'))
    exact (computableInPolyTime_wordMsgB hp2.fst' h2 hp2.snd'.snd'.snd'.fst'
      hp2.snd'.snd'.snd'.snd'.fst').prod hp2.snd'.snd'.snd'.snd'.snd'
  have hinner : IsOraclePPTOn encCaller (encPair encBits encBits)
      (fun c => do
        let out ← OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (wordInsepHandler S H ver bound c))
          (adversary c.1 (encPair encBits encBits (c.2.1, c.2.2)))
        let (id, C, idB, pkA, sigA, sigB) := out
        let h1 := wordAnchor1 H ver c.2.1 C
        let h2 := wordAnchor2 H ver c.2.1 h1 idB
        return (wordMsgB id h2 pkA sigA, sigB)) := by
    simpa [bind_pure_comp] using hrun.map_with hpost
  have hsample : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Unit)
  exact (hsample.bind_with (hinner.preprocess
    (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2, p.1.2))
    (by
      have ha := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
      have hb := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
      exact ha.fst'.prod (hb.prod ha.snd')))).isOraclePPT

private theorem eval_wordInsep_sim (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (ver : List Bool)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (k pkB skB : List Bool)
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skB msg)).support →
      sig.length ≤ bound n msg.length)
    (prog : WordOracleComp Unit WordInsepOutput) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordInsepOracle S H ver k skB)) prog).run [])).map
      (fun (out, Q) => (out, Q.map fun t => wordMsgB t.1 t.2.1 t.2.2.1 t.2.2.2)) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.signingOracle skB))
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (wordInsepHandler S H ver bound (n, k, pkB))) prog)).run []) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_interpret_sumHandler]
  refine ProbOracleComp.runWith_map_state
    (fun req Q => ProbComp.eval (wordInsepOracle S H ver k skB req Q))
    (fun req logged => ProbOracleComp.runWith
      (fun r l => ProbComp.eval (S.signingOracle skB r l))
      (wordInsepHandler S H ver bound (n, k, pkB) req) logged)
    (fun Q => Q.map fun t => wordMsgB t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun req Q => ?_) prog []
  unfold wordInsepOracle wordInsepHandler
  dsimp only
  by_cases hv : S.verify (wordInsepQueryDecoder.decode req.2).2.2.2.1
      (wordMsgA (wordInsepQueryDecoder.decode req.2).1
        (wordAnchor1 H ver k (wordInsepQueryDecoder.decode req.2).2.1))
      (wordInsepQueryDecoder.decode req.2).2.2.2.2 = true
  · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    simp [List.take_of_length_le (hbound _ sig hsig)]
  · simp [hv, ProbComp.eval_pure]

/-- **Uniform Strict PPT Theorem 2 (Co-signature inseparability, `thm:insep`)**:
if `S` is a `WordSignatureScheme` satisfying `S.EUFCMA` and `H` is a `HashFamily`, then every
uniform strict oracle-PPT adversary (`IsOraclePPT`) has negligible inseparability advantage. -/
theorem theorem2_word_inseparability_ppt (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) (hEUF : S.EUFCMA)
    (ver : List Bool) (adversary : WordInsepAdversary)
    (hadversary : IsOraclePPT encWordInsepOutput adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (wordInsepGame S H ver adversary n)) := by
  obtain ⟨bound, hbound_poly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  refine negligible_of_le
    (hEUF.negligible (wordInsepToForger S H ver bound adversary)
      (isOraclePPT_wordInsepToForger S hH ver hbound_poly hadversary))
    fun n => ?_
  apply Game.succProbability_mono
  simp only [wordInsepGame, WordSignatureScheme.eufCmaGame, wordInsepToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_comm (ProbComp.eval (BitString.sampleList n)) (ProbComp.eval (S.keyGen n))]
  refine PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  have hsampleBind : ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.signingOracle keys.2))
      (do
        let k ← ProbOracleComp.sample (BitString.sampleList n)
        let out ← OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (wordInsepHandler S H ver bound (n, k, keys.1)))
          (adversary n (encPair encBits encBits (k, keys.1)))
        let (id, C, idB, pkA, sigA, sigB) := out
        let h1 := wordAnchor1 H ver k C
        let h2 := wordAnchor2 H ver k h1 idB
        return (wordMsgB id h2 pkA sigA, sigB))).run []) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (wordInsepOracle S H ver k keys.2))
          (adversary n (encPair encBits encBits (k, keys.1)))).run [])).map
          fun (out, Q) =>
            let (id, C, idB, pkA, sigA, sigB) := out
            let h1 := wordAnchor1 H ver k C
            let h2 := wordAnchor2 H ver k h1 idB
            ((wordMsgB id h2 pkA sigA, sigB),
              Q.map fun t => wordMsgB t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    rw [OracleComp.interpret_bind, StateT.run_bind]
    have hlift : (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (S.signingOracle keys.2))
        (ProbOracleComp.sample (BitString.sampleList n))).run [] =
        (fun k => (k, ([] : List (List Bool)))) <$> BitString.sampleList n := by
      change ((ProbOracleComp.sample (BitString.sampleList n)).runState
        (S.signingOracle keys.2)).run [] = _
      rw [ProbOracleComp.runState_sample]
      simp [StateT.lift, StateT.run, bind_pure_comp]
    rw [hlift, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
    congr 1 with k : 1
    dsimp only [Function.comp_def]
    have hmap : (do
        let out ← OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (wordInsepHandler S H ver bound (n, k, keys.1)))
          (adversary n (encPair encBits encBits (k, keys.1)))
        let (id, C, idB, pkA, sigA, sigB) := out
        let h1 := wordAnchor1 H ver k C
        let h2 := wordAnchor2 H ver k h1 idB
        return (wordMsgB id h2 pkA sigA, sigB)) =
      (fun out : WordInsepOutput =>
        let (id, C, idB, pkA, sigA, sigB) := out
        let h1 := wordAnchor1 H ver k C
        let h2 := wordAnchor2 H ver k h1 idB
        (wordMsgB id h2 pkA sigA, sigB)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (wordInsepHandler S H ver bound (n, k, keys.1)))
        (adversary n (encPair encBits encBits (k, keys.1))) := by
      rw [← bind_pure_comp]
    rw [hmap, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
      ← eval_wordInsep_sim S H ver bound n k keys.1 keys.2 (hbound n keys hkeys), PMF.map_comp]
    rfl
  rw [hsampleBind, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun k _ => ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨out, Q⟩ _ => ?_
  rcases out with ⟨id, C, idB, pkA, sigA, sigB⟩
  dsimp only [Function.comp_def]
  by_cases hwin : (S.verify pkA (wordMsgA id (wordAnchor1 H ver k C)) sigA &&
      S.verify keys.1 (wordMsgB id (wordAnchor2 H ver k (wordAnchor1 H ver k C) idB) pkA sigA)
        sigB &&
      !Q.contains (id, wordAnchor2 H ver k (wordAnchor1 H ver k C) idB, pkA, sigA)) = true
  · have hwin' := hwin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin'
    obtain ⟨⟨_, hvB⟩, hnotQ⟩ := hwin'
    have hnotQ' : (id, wordAnchor2 H ver k (wordAnchor1 H ver k C) idB, pkA, sigA) ∉ Q := by
      simpa using hnotQ
    have hfresh : (!(Q.map fun t => wordMsgB t.1 t.2.1 t.2.2.1 t.2.2.2).contains
        (wordMsgB id (wordAnchor2 H ver k (wordAnchor1 H ver k C) idB) pkA sigA)) = true := by
      have hnotMem : wordMsgB id (wordAnchor2 H ver k (wordAnchor1 H ver k C) idB) pkA sigA ∉
          Q.map fun t => wordMsgB t.1 t.2.1 t.2.2.1 t.2.2.2 := by
        rw [List.mem_map]
        rintro ⟨⟨id', h2', pkA', sigA'⟩, hmem, hmsgEq⟩
        obtain ⟨rfl, h2eq, rfl, rfl⟩ := wordMsgB_injective hmsgEq
        dsimp only at h2eq hnotQ'
        rw [h2eq] at hmem
        exact hnotQ' hmem
      simpa using hnotMem
    rw [hwin, hvB, hfresh]
    simp
  · rw [Bool.eq_false_iff.mpr hwin]
    simp

/-! ### Uniform Strict PPT Theorem 3 (Tamper Evidence under `EUFCMA` and `HashFamily`) -/

/-- Decoded word-level tamper query `(id, C)`. -/
abbrev WordTamperQuery := List Bool × List Bool

/-- Canonical encoding of `WordTamperQuery`. -/
abbrev encWordTamperQuery : WordTamperQuery ↪ List Bool :=
  encPair encBits encBits

/-- Total polynomial-time decoder for `WordTamperQuery`. -/
def wordTamperQueryDecoder : Decoder encWordTamperQuery :=
  Decoder.bits.pair Decoder.bits

/-- Output of a word-level tamper adversary `(id*, C*, σ_A*)`. -/
abbrev WordTamperOutput := List Bool × List Bool × List Bool

/-- Canonical encoding of `WordTamperOutput`. -/
abbrev encWordTamperOutput : WordTamperOutput ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- Adaptive word-level tamper adversary: receives `(n, encPair(k, pk_A))`, queries `O_A` with
encoded `(id, C)` words, and outputs `(id*, C*, σ_A*)`. -/
abbrev WordTamperAdversary := ℕ → List Bool → WordOracleComp Unit WordTamperOutput

/-- Stateful `O_A` oracle for the word-level tamper-evidence game (Definition 4). -/
def wordTamperOracle (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver k skA : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun QA => do
    let (id, C) := wordTamperQueryDecoder.decode request.2
    let mA := wordMsgA id (wordAnchor1 H ver k C)
    let sigA ← S.sign skA mA
    return (sigA, (id, C) :: QA)

/-- Uniform word-level tamper-evidence experiment (Definition 4). -/
noncomputable def wordTamperGame (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver : List Bool) (adversary : WordTamperAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let (pkA, skA) ← S.keyGen n
  let (out, QA) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (wordTamperOracle S H ver k skA))
    (adversary n (encPair encBits encBits (k, pkA)))).run []
  let (id, C, sigA) := out
  let mA := wordMsgA id (wordAnchor1 H ver k C)
  return S.verify pkA mA sigA && !(QA.map Prod.snd).contains C

/-- Uniform oracle-PPT EUF-CMA reduction `B₁(A)` for Theorem 3 (handles Event `E₁`). -/
noncomputable def wordTamperToForger (H : List Bool → List Bool → List Bool) (ver : List Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : WordTamperAdversary) : Forger :=
  fun n pkA => do
    let k ← ProbOracleComp.sample (BitString.sampleList n)
    let out ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (fun req : Unit × List Bool =>
          let (id, C) := wordTamperQueryDecoder.decode req.2
          let mA := wordMsgA id (wordAnchor1 H ver k C)
          List.take (bound n mA.length) <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)))
      (adversary n (encPair encBits encBits (k, pkA)))
    return (wordMsgA out.1 (wordAnchor1 H ver k out.2.1), out.2.2)

/-- Deterministic collision extraction for `B₂(A)` on Event `E₂`. -/
def wordTamperExtract (H : List Bool → List Bool → List Bool) (ver k : List Bool)
    (out : WordTamperOutput) (QA : List (List Bool × List Bool)) : List Bool × List Bool :=
  match QA.find? fun q =>
      (q.2 != out.2.1) &&
        (wordMsgA q.1 (wordAnchor1 H ver k q.2) ==
          wordMsgA out.1 (wordAnchor1 H ver k out.2.1)) with
  | some q => (wordAnchor1Pre ver q.2, wordAnchor1Pre ver out.2.1)
  | none => ([], [])

/-- Uniform PPT collision finder `B₂(A)` for Theorem 3 (handles Event `E₂`). -/
def wordTamperToCR (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (ver : List Bool) (adversary : WordTamperAdversary) : CollisionFinder :=
  fun n k => do
    let (pkA, skA) ← S.keyGen n
    let (out, QA) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordTamperOracle S H ver k skA))
      (adversary n (encPair encBits encBits (k, pkA)))).run []
    return wordTamperExtract H ver k out QA

/-- `wordTamperToForger` preserves uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_wordTamperToForger {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (ver : List Bool) {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    {adversary : WordTamperAdversary} (hadversary : IsOraclePPT encWordTamperOutput adversary) :
    IsOraclePPT (encPair encBits encBits) (wordTamperToForger H ver bound adversary) := by
  let encCaller : ℕ × List Bool × List Bool ↪ List Bool :=
    encPair encUnary (encPair encBits encBits)
  let encCallIn := encPair encCaller (encPair encUnit encBits)
  have hcal : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) => p.1)
      encCallIn encCaller := ComputableInPolyTime.fst _ _
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × (Unit × List Bool) =>
        wordTamperQueryDecoder.decode p.2.2)
      encCallIn encWordTamperQuery :=
    wordTamperQueryDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _).snd'
  have hh1 := hH.polyTime.comp
    (hcal.snd'.fst'.prod (computableInPolyTime_wordAnchor1Pre ver hdec.snd'))
  have hmA := computableInPolyTime_wordMsgA hdec.fst' hh1
  have hlim := hbound.comp (hcal.fst'.prod (ComputableInPolyTime.length_bits.comp hmA))
  let encResIn := encPair encCaller encBits
  have hresCal : ComputableInPolyTime (fun p : (ℕ × List Bool × List Bool) × List Bool => p.1)
      encResIn encCaller := ComputableInPolyTime.fst _ _
  have hresDec : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool => wordTamperQueryDecoder.decode p.2)
      encResIn encWordTamperQuery :=
    wordTamperQueryDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hresH1 := hH.polyTime.comp
    (hresCal.snd'.fst'.prod (computableInPolyTime_wordAnchor1Pre ver hresDec.snd'))
  have hresMA := computableInPolyTime_wordMsgA hresDec.fst' hresH1
  have hresPoly := hbound.comp (hresCal.fst'.prod (ComputableInPolyTime.length_bits.comp hresMA))
  have hprep : ComputableInPolyTime
      (fun c : ℕ × List Bool × List Bool => (c.1, encPair encBits encBits (c.2.1, c.2.2)))
      encCaller (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl)
  have hrun := hadversary.on.interpret_preprocess_open' (operationEncoding := encUnit)
    (handler := fun (c : ℕ × List Bool × List Bool) (req : Unit × List Bool) =>
      let q := wordTamperQueryDecoder.decode req.2
      let mA := wordMsgA q.1 (wordAnchor1 H ver c.2.1 q.2)
      List.take (bound c.1 mA.length) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA))
    (prepare := _)
    (resources := fun c w =>
      let q := wordTamperQueryDecoder.decode w
      bound c.1 (wordMsgA q.1 (wordAnchor1 H ver c.2.1 q.2)).length)
    hprep (IsOraclePPTOn.query_take () hmA hlim) hresPoly fun _ _ _ hreply => by
      obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
      exact List.length_take_le _ _
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × WordTamperOutput =>
        (wordMsgA p.2.1 (wordAnchor1 H ver p.1.2.1 p.2.2.1), p.2.2.2))
      (encPair encCaller encWordTamperOutput) (encPair encBits encBits) := by
    have hp1 := ComputableInPolyTime.fst encCaller encWordTamperOutput
    have hp2 := ComputableInPolyTime.snd encCaller encWordTamperOutput
    have h1 := hH.polyTime.comp
      (hp1.snd'.fst'.prod (computableInPolyTime_wordAnchor1Pre ver hp2.snd'.fst'))
    exact (computableInPolyTime_wordMsgA hp2.fst' h1).prod hp2.snd'.snd'
  have hinner : IsOraclePPTOn encCaller (encPair encBits encBits)
      (fun c => do
        let out ← OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (fun req : Unit × List Bool =>
              let (id, C) := wordTamperQueryDecoder.decode req.2
              let mA := wordMsgA id (wordAnchor1 H ver c.2.1 C)
              List.take (bound c.1 mA.length) <$>
                ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)))
          (adversary c.1 (encPair encBits encBits (c.2.1, c.2.2)))
        return (wordMsgA out.1 (wordAnchor1 H ver c.2.1 out.2.1), out.2.2)) := by
    simpa [bind_pure_comp] using hrun.map_with hpost
  have hsample : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (isPPTOn_sampleList.preprocess (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Unit)
  exact (hsample.bind_with (hinner.preprocess
    (prepare := fun p : (ℕ × List Bool) × List Bool => (p.1.1, p.2, p.1.2))
    (by
      have ha := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
      have hb := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
      exact ha.fst'.prod (hb.prod ha.snd')))).isOraclePPT

/-- `wordTamperToCR` preserves uniform strict PPT (`IsPPT`). -/
theorem isPPT_wordTamperToCR (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) (ver : List Bool)
    {adversary : WordTamperAdversary} (hadversary : IsOraclePPT encWordTamperOutput adversary) :
    IsPPT (encPair encBits encBits) (wordTamperToCR S H ver adversary) := by
  obtain ⟨cs, ds, hsignLen⟩ := S.sign_ppt.length_le
  obtain ⟨tH, _, htH, -, hHcomp⟩ := hH.polyTime
  obtain ⟨ch, dh, htHLe⟩ := polynomiallyBounded_iff_le.mp htH
  have hHLen : ∀ p : List Bool × List Bool,
      (H p.1 p.2).length ≤ ch * ((encPair encBits encBits p).length + 1) ^ dh := fun p => by
    simpa [encBits_apply] using (hHcomp.length_le p).trans (htHLe _)
  let encState : List (List Bool × List Bool) ↪ List Bool := encList (encPair encBits encBits)
  let encCaller : (ℕ × List Bool) × (List Bool × List Bool) ↪ List Bool :=
    encPair (encPair encUnary encBits) (encPair encBits encBits)
  let encCallIn := encPair encCaller (encPair (encPair encUnit encBits) encState)
  have hcal : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          ((Unit × List Bool) × List (List Bool × List Bool)) => p.1)
      encCallIn encCaller := ComputableInPolyTime.fst _ _
  have hst : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          ((Unit × List Bool) × List (List Bool × List Bool)) => p.2)
      encCallIn (encPair (encPair encUnit encBits) encState) :=
    ComputableInPolyTime.snd _ _
  have hdec : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          ((Unit × List Bool) × List (List Bool × List Bool)) =>
        wordTamperQueryDecoder.decode p.2.1.2)
      encCallIn encWordTamperQuery :=
    wordTamperQueryDecoder.computableInPolyTime.comp hst.fst'.snd'
  have hh1 := hH.polyTime.comp
    (hcal.fst'.snd'.prod (computableInPolyTime_wordAnchor1Pre ver hdec.snd'))
  have hmA := computableInPolyTime_wordMsgA hdec.fst' hh1
  have hsignStep : IsPPTOn encCallIn (encPair encBits encState)
      (fun p => wordTamperOracle S H ver p.1.1.2 p.1.2.2 p.2.1 p.2.2) := by
    have h1 := S.isPPTOn_sign_comp hcal.snd'.snd' hmA
    have h2 : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            ((Unit × List Bool) × List (List Bool × List Bool))) × List Bool =>
          (x.2, wordTamperQueryDecoder.decode x.1.2.1.2 :: x.1.2.2))
        (encPair encCallIn encBits) (encPair encBits encState) :=
      (ComputableInPolyTime.snd _ _).prod
        (ComputableInPolyTime.cons' (hdec.comp (ComputableInPolyTime.fst _ _))
          (hst.snd'.comp (ComputableInPolyTime.fst _ _)))
    exact h1.bind_with h2.isPPTOn
  -- Polynomial bound on `wordTamperQueryDecoder.decode` encoded output length.
  obtain ⟨tdec, _, htdec, -, hdecComp⟩ := wordTamperQueryDecoder.computableInPolyTime
  obtain ⟨cdec, ddec, htdecLe⟩ := polynomiallyBounded_iff_le.mp htdec
  have hdecLen : ∀ w : List Bool,
      (encPair encBits encBits (wordTamperQueryDecoder.decode w)).length ≤
        cdec * (w.length + 1) ^ ddec :=
    fun w => (hdecComp.length_le w).trans (by simpa [encBits_apply] using htdecLe w.length)
  let resFun : ((ℕ × List Bool) × (List Bool × List Bool)) → List Bool → ℕ :=
    fun caller req =>
      let qLen := cdec * (req.length + 1) ^ ddec
      let preLen := 2 * ver.length + qLen + 2
      let hLen := ch * (2 * caller.1.2.length + preLen + 2) ^ dh
      let mLen := 2 * qLen + hLen + 4
      cs * (2 * caller.2.2.length + mLen + 2) ^ ds + 2 * qLen + 4
  have hresPoly : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => resFun p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    unfold resFun
    fun_prop
  have hprep : ComputableInPolyTime
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) =>
        (c.1.1, encPair encBits encBits (c.1.2, c.2.1)))
      encCaller (encPair encUnary encBits) :=
    (ComputableInPolyTime.fst _ _).fst'.prod
      (((ComputableInPolyTime.fst _ _).snd'.prod
        (ComputableInPolyTime.snd _ _).fst').of_enc_eq fun _ => rfl)
  have hrun : IsPPTOn encCaller (encPair encWordTamperOutput encState)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordTamperOracle S H ver c.1.2 c.2.2))
        (adversary c.1.1 (encPair encBits encBits (c.1.2, c.2.1)))).run []) := by
    apply hadversary.run_interpret_preprocess (operationEncoding := encUnit)
      (handler := fun c req st => wordTamperOracle S H ver c.1.2 c.2.2 req st)
      (prepare := _) (initial := fun _ => ([] : List (List Bool × List Bool)))
      (resources := resFun) hprep hsignStep (.const []) (fun _ _ => True) (fun _ => trivial)
      hresPoly
    intro caller req st _ result hresult
    simp only [wordTamperOracle, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hresult
    obtain ⟨sig, hsig, rfl⟩ := hresult
    set q := wordTamperQueryDecoder.decode req.2
    have hqLen : (encPair encBits encBits q).length ≤ cdec * (req.2.length + 1) ^ ddec := by
      simpa [encBits_apply] using hdecLen req.2
    have hq1 : q.1.length ≤ cdec * (req.2.length + 1) ^ ddec := by
      simp only [length_encPair, encBits_apply] at hqLen; omega
    have hq2 : q.2.length ≤ cdec * (req.2.length + 1) ^ ddec := by
      simp only [length_encPair, encBits_apply] at hqLen; omega
    have hpre : (wordAnchor1Pre ver q.2).length ≤
        2 * ver.length + cdec * (req.2.length + 1) ^ ddec + 2 := by
      simp only [wordAnchor1Pre, length_encPair, encBits_apply]; omega
    have hh1Len : (wordAnchor1 H ver caller.1.2 q.2).length ≤
        ch * (2 * caller.1.2.length + (2 * ver.length + cdec * (req.2.length + 1) ^ ddec + 2) +
          2) ^ dh := by
      have h0 := hHLen (caller.1.2, wordAnchor1Pre ver q.2)
      simp only [length_encPair, encBits_apply] at h0
      exact h0.trans (Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (by omega) dh))
    have hmLen : (wordMsgA q.1 (wordAnchor1 H ver caller.1.2 q.2)).length ≤
        2 * (cdec * (req.2.length + 1) ^ ddec) +
          ch * (2 * caller.1.2.length +
            (2 * ver.length + cdec * (req.2.length + 1) ^ ddec + 2) + 2) ^ dh + 4 := by
      simp only [wordMsgA, List.length_cons, length_encPair, encBits_apply]; omega
    have hsLen : sig.length ≤
        cs * (2 * caller.2.2.length + (2 * (cdec * (req.2.length + 1) ^ ddec) +
          ch * (2 * caller.1.2.length +
            (2 * ver.length + cdec * (req.2.length + 1) ^ ddec + 2) + 2) ^ dh + 4) + 2) ^ ds := by
      have h0 := hsignLen (caller.2.2, wordMsgA q.1 (wordAnchor1 H ver caller.1.2 q.2)) sig hsig
      simp only [length_encPair, encBits_apply] at h0
      exact h0.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
    refine ⟨trivial, ?_, ?_⟩
    · dsimp only [resFun]; omega
    · simp only [encState, encList_cons, List.length_append, length_frame, resFun]
      change 2 * (encPair encBits encBits q).length + 1 + _ ≤ _
      omega
  have hpost : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (WordTamperOutput × List (List Bool × List Bool)) =>
        wordTamperExtract H ver p.1.1.2 p.2.1 p.2.2)
      (encPair encCaller (encPair encWordTamperOutput encState)) (encPair encBits encBits) := by
    have hP1 := ComputableInPolyTime.fst encCaller (encPair encWordTamperOutput encState)
    have hP2 := ComputableInPolyTime.snd encCaller (encPair encWordTamperOutput encState)
    have hK := hP1.fst'.snd'
    have hOut := hP2.fst'
    have hQA := hP2.snd'
    have hT1 := ComputableInPolyTime.fst
      (encPair encCaller (encPair encWordTamperOutput encState)) (encPair encBits encBits)
    have hT2 := ComputableInPolyTime.snd
      (encPair encCaller (encPair encWordTamperOutput encState)) (encPair encBits encBits)
    have hTK := hK.comp hT1
    have hTOut := hOut.comp hT1
    have hTpred : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            (WordTamperOutput × List (List Bool × List Bool))) × (List Bool × List Bool) =>
          (x.2.2 != x.1.2.1.2.1) &&
            (wordMsgA x.2.1 (wordAnchor1 H ver x.1.1.1.2 x.2.2) ==
              wordMsgA x.1.2.1.1 (wordAnchor1 H ver x.1.1.1.2 x.1.2.1.2.1)))
        (encPair (encPair encCaller (encPair encWordTamperOutput encState))
          (encPair encBits encBits)) encBool := by
      have hne : ComputableInPolyTime
          (fun x : (((ℕ × List Bool) × (List Bool × List Bool)) ×
              (WordTamperOutput × List (List Bool × List Bool))) × (List Bool × List Bool) =>
            !(x.2.2 == x.1.2.1.2.1))
          (encPair (encPair encCaller (encPair encWordTamperOutput encState))
            (encPair encBits encBits)) encBool :=
        ComputableInPolyTime.bool_not.comp (hT2.snd'.beq hTOut.snd'.fst')
      have hne' : ComputableInPolyTime
          (fun x : (((ℕ × List Bool) × (List Bool × List Bool)) ×
              (WordTamperOutput × List (List Bool × List Bool))) × (List Bool × List Bool) =>
            x.2.2 != x.1.2.1.2.1)
          (encPair (encPair encCaller (encPair encWordTamperOutput encState))
            (encPair encBits encBits)) encBool := hne.of_enc_eq fun x => by simp [bne]
      have hm1 := computableInPolyTime_wordMsgA hT2.fst'
        (hH.polyTime.comp (hTK.prod (computableInPolyTime_wordAnchor1Pre ver hT2.snd')))
      have hm2 := computableInPolyTime_wordMsgA hTOut.fst'
        (hH.polyTime.comp (hTK.prod (computableInPolyTime_wordAnchor1Pre ver hTOut.snd'.fst')))
      exact hne'.bool_and' (hm1.beq hm2)
    have hfind := ComputableInPolyTime.findWithInput
      (test := fun (a : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (WordTamperOutput × List (List Bool × List Bool))) (b : List Bool × List Bool) =>
        (b.2 != a.2.1.2.1) &&
          (wordMsgA b.1 (wordAnchor1 H ver a.1.1.2 b.2) ==
            wordMsgA a.2.1.1 (wordAnchor1 H ver a.1.1.2 a.2.1.2.1)))
      hQA hTpred
    have hsomeBranch : ComputableInPolyTime
        (fun y : (((ℕ × List Bool) × (List Bool × List Bool)) ×
            (WordTamperOutput × List (List Bool × List Bool))) × (List Bool × List Bool) =>
          (wordAnchor1Pre ver y.2.2, wordAnchor1Pre ver y.1.2.1.2.1))
        (encPair (encPair encCaller (encPair encWordTamperOutput encState))
          (encPair encBits encBits)) (encPair encBits encBits) :=
      (computableInPolyTime_wordAnchor1Pre ver (ComputableInPolyTime.snd _ _).snd').prod
        (computableInPolyTime_wordAnchor1Pre ver
          ((ComputableInPolyTime.fst _ _).snd'.fst'.snd'.fst'))
    exact (ComputableInPolyTime.optionElimWithInput hfind (.const ([], []))
      hsomeBranch).of_enc_eq fun x => by
        unfold wordTamperExtract
        cases h : x.2.2.find? _ <;> rfl
  have hrunPost : IsPPTOn (encPair (encPair encUnary encBits) (encPair encBits encBits))
      (encPair encBits encBits)
      (fun c : (ℕ × List Bool) × (List Bool × List Bool) => do
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (wordTamperOracle S H ver c.1.2 c.2.2))
          (adversary c.1.1 (encPair encBits encBits (c.1.2, c.2.1)))).run []
        return wordTamperExtract H ver c.1.2 res.1 res.2) := by
    simpa [bind_pure_comp] using hrun.map_with hpost
  have hfull := (S.isPPTOn_keyGen_comp (ComputableInPolyTime.fst encUnary encBits)).bind_with
    (second := fun (nk : ℕ × List Bool) (keys : List Bool × List Bool) => do
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordTamperOracle S H ver nk.2 keys.2))
        (adversary nk.1 (encPair encBits encBits (nk.2, keys.1)))).run []
      return wordTamperExtract H ver nk.2 res.1 res.2)
    hrunPost
  exact hfull.isPPT

private theorem eval_wordTamper_sim (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (ver : List Bool)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (k skA : List Bool)
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skA msg)).support →
      sig.length ≤ bound n msg.length)
    (prog : WordOracleComp Unit WordTamperOutput) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (wordTamperOracle S H ver k skA)) prog).run [])).map
      (fun (out, QA) => (out, QA.map fun q => wordMsgA q.1 (wordAnchor1 H ver k q.2))) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (S.signingOracle skA))
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (fun req : Unit × List Bool =>
            let (id, C) := wordTamperQueryDecoder.decode req.2
            let mA := wordMsgA id (wordAnchor1 H ver k C)
            List.take (bound n mA.length) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)))
        prog)).run []) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_interpret_sumHandler]
  refine ProbOracleComp.runWith_map_state
    (fun req QA => ProbComp.eval (wordTamperOracle S H ver k skA req QA))
    (fun req logged => ProbOracleComp.runWith
      (fun r l => ProbComp.eval (S.signingOracle skA r l))
      (let q := wordTamperQueryDecoder.decode req.2
       let mA := wordMsgA q.1 (wordAnchor1 H ver k q.2)
       List.take (bound n mA.length) <$>
         ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)) logged)
    (fun QA => QA.map fun q => wordMsgA q.1 (wordAnchor1 H ver k q.2))
    (fun req QA => ?_) prog []
  simp only [wordTamperOracle, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
  simp [List.take_of_length_le (hbound _ sig hsig)]

/-- **Uniform Strict PPT Theorem 3 (Post-signing tamper evidence, `thm:tamper`)**:
if `S` is a `WordSignatureScheme` satisfying `S.EUFCMA` and `H` is a `HashFamily`, then every
uniform strict oracle-PPT adversary (`IsOraclePPT`) has negligible tamper-evidence advantage. -/
theorem theorem3_word_tamper_evidence_ppt (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) (hEUF : S.EUFCMA)
    (ver : List Bool) (adversary : WordTamperAdversary)
    (hadversary : IsOraclePPT encWordTamperOutput adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (wordTamperGame S H ver adversary n)) := by
  obtain ⟨bound, hbound_poly, hbound⟩ := S.toSignatureScheme.exists_sign_length_bound
  have hB1 := hEUF.negligible (wordTamperToForger H ver bound adversary)
    (isOraclePPT_wordTamperToForger hH ver hbound_poly hadversary)
  have hB2 := hH.collisionResistant.negligible (wordTamperToCR S H ver adversary)
    (isPPT_wordTamperToCR S hH ver hadversary)
  refine negligible_of_le (hB1.add hB2) fun n => ?_
  let μ : PMF (List Bool × (List Bool × List Bool) ×
      (WordTamperOutput × List (List Bool × List Bool))) :=
    (ProbComp.eval (BitString.sampleList n)).bind fun k =>
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (wordTamperOracle S H ver k keys.2))
          (adversary n (encPair encBits encBits (k, keys.1)))).run [])).map
          fun res => (k, keys, res)
  have htamper : ProbComp.eval (wordTamperGame S H ver adversary n) =
      μ.bind fun ⟨k, ⟨pkA, _⟩, ⟨out, QA⟩⟩ =>
        PMF.pure (S.verify pkA (wordMsgA out.1 (wordAnchor1 H ver k out.2.1)) out.2.2 &&
          !(QA.map Prod.snd).contains out.2.1) := by
    simp only [wordTamperGame, μ, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
  have hcr : ProbComp.eval (collisionGame H (fun _ _ => true)
        (wordTamperToCR S H ver adversary) n) =
      μ.bind fun ⟨k, _, ⟨out, QA⟩⟩ =>
        PMF.pure (isCollision H (fun _ _ => true) n k
          (wordTamperExtract H ver k out QA).1 (wordTamperExtract H ver k out QA).2) := by
    simp only [collisionGame, wordTamperToCR, μ, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  have heuf : ProbComp.eval (S.eufCmaGame (wordTamperToForger H ver bound adversary) n) =
      μ.bind fun ⟨k, ⟨pkA, _⟩, ⟨out, QA⟩⟩ =>
        PMF.pure (!(QA.map fun q => wordMsgA q.1 (wordAnchor1 H ver k q.2)).contains
            (wordMsgA out.1 (wordAnchor1 H ver k out.2.1)) &&
          S.verify pkA (wordMsgA out.1 (wordAnchor1 H ver k out.2.1)) out.2.2) := by
    simp only [WordSignatureScheme.eufCmaGame, wordTamperToForger, μ, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind]
    rw [PMF.bind_comm (ProbComp.eval (BitString.sampleList n)) (ProbComp.eval (S.keyGen n))]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [OracleComp.interpret_bind, StateT.run_bind]
    have hlift : (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (S.signingOracle keys.2))
        (ProbOracleComp.sample (BitString.sampleList n))).run [] =
        (fun k => (k, ([] : List (List Bool)))) <$> BitString.sampleList n := by
      change ((ProbOracleComp.sample (BitString.sampleList n)).runState
        (S.signingOracle keys.2)).run [] = _
      rw [ProbOracleComp.runState_sample]
      simp [StateT.lift, StateT.run, bind_pure_comp]
    rw [hlift, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.bind_bind]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    dsimp only [Function.comp_def]
    have hmap : (do
        let out ← OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (fun req : Unit × List Bool =>
              let (id, C) := wordTamperQueryDecoder.decode req.2
              let mA := wordMsgA id (wordAnchor1 H ver k C)
              List.take (bound n mA.length) <$>
                ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)))
          (adversary n (encPair encBits encBits (k, keys.1)))
        return (wordMsgA out.1 (wordAnchor1 H ver k out.2.1), out.2.2)) =
      (fun out : WordTamperOutput =>
        (wordMsgA out.1 (wordAnchor1 H ver k out.2.1), out.2.2)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (fun req : Unit × List Bool =>
            let (id, C) := wordTamperQueryDecoder.decode req.2
            let mA := wordMsgA id (wordAnchor1 H ver k C)
            List.take (bound n mA.length) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), mA)))
        (adversary n (encPair encBits encBits (k, keys.1))) := by
      rw [← bind_pure_comp]
    rw [hmap, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
      ← eval_wordTamper_sim S H ver bound n k keys.2 (hbound n keys hkeys),
      PMF.map_comp, PMF.bind_map, PMF.bind_map]
    rfl
  dsimp only [Pi.add_apply]
  rw [htamper, heuf, hcr]
  refine succProbability_bind_pure_le_add μ _ _ _ fun ⟨k, ⟨pkA, _⟩, ⟨out, QA⟩⟩ _ hwin => ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin
  obtain ⟨hvA, hnotC⟩ := hwin
  have hnotC' : out.2.1 ∉ QA.map Prod.snd := by simpa using hnotC
  let mAStar := wordMsgA out.1 (wordAnchor1 H ver k out.2.1)
  by_cases hE1 : mAStar ∉ QA.map fun q => wordMsgA q.1 (wordAnchor1 H ver k q.2)
  · left
    rw [Bool.and_eq_true]
    exact ⟨by simpa [mAStar] using hE1, hvA⟩
  · right
    push Not at hE1
    obtain ⟨q, hqMem, hmsgEq⟩ := List.mem_map.mp hE1
    have hqNe : q.2 ≠ out.2.1 := fun heq => hnotC' (List.mem_map.mpr ⟨q, hqMem, heq⟩)
    have hex : ∃ p ∈ QA,
        ((p.2 != out.2.1) &&
          (wordMsgA p.1 (wordAnchor1 H ver k p.2) == mAStar)) = true :=
      ⟨q, hqMem, by simp [hqNe, hmsgEq, mAStar]⟩
    cases hfind : QA.find? (fun p =>
        (p.2 != out.2.1) &&
          (wordMsgA p.1 (wordAnchor1 H ver k p.2) ==
            wordMsgA out.1 (wordAnchor1 H ver k out.2.1))) with
    | none =>
      obtain ⟨p, hp, hcond⟩ := hex
      exact absurd hcond (List.find?_eq_none.mp hfind p hp)
    | some p =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hpred
      obtain ⟨hpNe, hpMsgEq⟩ := hpred
      have ⟨_, hpH1Eq⟩ := wordMsgA_injective hpMsgEq
      rw [isCollision_eq_true_iff]
      unfold wordTamperExtract
      rw [hfind]
      refine ⟨rfl, rfl, fun heq => hpNe ?_, hpH1Eq⟩
      exact (Prod.mk.inj ((encPair encBits encBits).injective heq)).2

end Papers.arxiv_2608_25144
