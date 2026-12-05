module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Soo Park, Hyunmin Choi, Hyoungshick
   Kim, Mun-Kyu Lee, "HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter
   Optimization for Statistical Computation", arXiv:2606.10477,
   https://arxiv.org/abs/2606.10477, DOI: https://doi.org/10.1145/3748522.3779981. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PPT

/-!
# Semi-Honest Server Security of HE-DAP via Semantic Security (IND-CPA)

This module formalizes the semi-honest security analysis from Section 8
(`sec:security_analysis`, `main.tex:991-999`) of Park, Choi, Kim, and Lee,
*HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter Optimization for
Statistical Computation* (`arXiv:2606.10477`, `main.tex`),
directly on top of `CslibFrontier`'s uniform PPT chosen-plaintext security framework
(`Cslib.Crypto.Encryption.INDCPAOn`) and leveled bootstrappable homomorphic encryption
framework (`Cslib.Crypto.Homomorphic.Leveled.indCPA_scheme`).

## Main definitions

* `Papers.arxiv_2606_10477.HEDAPServerAdversary`: two-stage semi-honest server
  adversary observing the client public key and provisioned HE-DAP parameters in stage 1,
  and the encrypted client input plus full homomorphic execution trace in stage 2.
* `Papers.arxiv_2606_10477.hedapServerGameOn`: chosen-message confidentiality game for
  the two-phase HE-DAP protocol (provisioning on independent dummy data followed by
  homomorphic statistical evaluation on client ciphertexts).
* `Papers.arxiv_2606_10477.HEDAPSemiHonestINDCPAOn`: uniform PPT indistinguishability
  of the semi-honest server's full view across client datasets.
* `Papers.arxiv_2606_10477.toEncryptionAdversary`: tight zero-loss reduction from a
  semi-honest HE-DAP server adversary to a base `Cslib.Crypto.Encryption.AdversaryOf`.

## Main results

* `Papers.arxiv_2606_10477.eval_hedapServerGameOn_eq_baseGameOn`,
  `Papers.arxiv_2606_10477.advantage_hedapServerGameOn_eq`: exact distributional and
  advantage equality between the HE-DAP server-view game and the base IND-CPA game.
* `Papers.arxiv_2606_10477.hedap_semiHonest_indCPAOn`: any IND-CPA-secure encryption
  scheme composed with PPT client-independent HE-DAP provisioning and PPT homomorphic
  server evaluation protects client inputs against every uniform PPT semi-honest server
  (`main.tex:994-999`).
* `Papers.arxiv_2606_10477.hedap_leveledFHE_semiHonest_indCPA`: direct instantiation on
  `Cslib.Crypto.Homomorphic.Leveled.scheme` via `Leveled.indCPA_scheme`.
* `Papers.arxiv_2606_10477.hedap_security_nonvacuous_witness`: concrete non-degenerate
  PPT provisioning and server-evaluation witness inhabiting all theorem hypotheses.
-/

public section

namespace Papers.arxiv_2606_10477

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Two-stage semi-honest server adversary for HE-DAP (`main.tex:994-999`). In stage 1
(`choose`), the server observes the security parameter, the client's public key `pk`, and
the provisioned HE-DAP parameter table `params`, choosing two candidate client inputs
`(m₀, m₁)` and a saved state. In stage 2 (`guess`), it observes its saved state, the
encrypted client input `ct`, and the homomorphic evaluation trace `trace`, outputting a
distinguishing bit. -/
structure HEDAPServerAdversary (Msg : Type) where
  /-- Stage 1: given `(n, pk, params)`, choose challenge pair `(m₀, m₁)` and saved state. -/
  choose : ℕ → List Bool → List Bool → ProbComp ((Msg × Msg) × List Bool)
  /-- Stage 2: given `(n, state, ct, trace)`, guess which challenge input was encrypted. -/
  guess : ℕ → List Bool → List Bool → List Bool → ProbComp Bool

/-- Input encoding `(1^n, pk, params)` for stage 1 of `HEDAPServerAdversary`. -/
abbrev encHEDAPChooseInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

/-- Input encoding `(1^n, state, ct, trace)` for stage 2 of `HEDAPServerAdversary`. -/
abbrev encHEDAPGuessInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Input encoding `(1^n, pk, params, ct)` for the server's homomorphic evaluation algorithm. -/
abbrev encServerEvalInput : ℕ × List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Uniform strict PPT admissibility for a semi-honest HE-DAP server adversary. -/
structure HEDAPServerAdversary.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adversary : HEDAPServerAdversary Msg) : Prop where
  /-- Stage 1 is uniform strict PPT on `(1^n, pk, params)`. -/
  choose : IsPPTOn encHEDAPChooseInput (Encryption.encChoiceOut encMsg)
    (fun p ↦ adversary.choose p.1 p.2.1 p.2.2)
  /-- Stage 2 is uniform strict PPT on `(1^n, state, ct, trace)`. -/
  guess : IsPPTOn encHEDAPGuessInput encBool
    (fun p ↦ adversary.guess p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Two-phase HE-DAP semi-honest confidentiality experiment (`main.tex:994-999`):
1. Client generates `(pk, sk) ← keyGen n`; server independently runs provisioning
   `params ← provision n` on its own dummy keys/data.
2. Adversary picks two admissible client datasets `(m₀, m₁)` and saves a state.
3. Client encrypts `m_bit` under `pk`, and server runs homomorphic evaluation
   `trace ← serverEval n pk params ct` (chebyshev/Newton/statistical operations).
4. Adversary guesses `bit` from `(state, ct, trace)`. -/
def hedapServerGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adversary : HEDAPServerAdversary Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let params ← provision n
  let choice ← adversary.choose n keys.1 params
  if valid n keys.1 (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
    let ciphertext ← encrypt n keys.1
      (if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice)
    let trace ← serverEval n keys.1 params ciphertext
    adversary.guess n (Encryption.ChoiceOut.state choice) ciphertext trace
  else
    return false

/-- Semi-honest IND-CPA confidentiality of HE-DAP under challenge-pair predicate `valid`
(`main.tex:994-999`). -/
def HEDAPSemiHonestINDCPAOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun adversary n ↦ ProbComp.eval
      (hedapServerGameOn valid keyGen encrypt provision serverEval adversary false n))
    (fun adversary n ↦ ProbComp.eval
      (hedapServerGameOn valid keyGen encrypt provision serverEval adversary true n))
    (HEDAPServerAdversary.IsPPT encMsg)

/-- Single-bit semi-honest IND-CPA confidentiality of HE-DAP. -/
abbrev HEDAPSemiHonestINDCPA
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  HEDAPSemiHonestINDCPAOn (fun _ _ _ _ ↦ true) encBool keyGen encrypt provision serverEval

/-- Equal-length bit-word semi-honest IND-CPA confidentiality of HE-DAP. -/
abbrev HEDAPSemiHonestWordINDCPA
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  HEDAPSemiHonestINDCPAOn (fun _ _ m₀ m₁ ↦ m₀.length == m₁.length) encBits
    keyGen encrypt provision serverEval

/-- Tight reduction converting a semi-honest HE-DAP server adversary into a standard
`Cslib.Crypto.Encryption.AdversaryOf Msg` against `(keyGen, encrypt)` by simulating the
independent provisioning phase in `choose` and the homomorphic evaluation trace in `guess`,
passing `(pk, params, state)` through the framed saved state word. -/
def toEncryptionAdversary {Msg : Type}
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adversary : HEDAPServerAdversary Msg) : Encryption.AdversaryOf Msg where
  choose n pk := do
    let params ← provision n
    let choice ← adversary.choose n pk params
    return (choice.1, frame pk ++ (frame params ++ choice.2))
  guess n packedState ciphertext := do
    let pk := unframe packedState
    let rest := dropFrame packedState
    let params := unframe rest
    let state := dropFrame rest
    let trace ← serverEval n pk params ciphertext
    adversary.guess n state ciphertext trace

/-- Exact distributional equivalence between the HE-DAP semi-honest server game and the
base IND-CPA game played by `toEncryptionAdversary` (zero advantage loss). -/
theorem eval_hedapServerGameOn_eq_baseGameOn {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adversary : HEDAPServerAdversary Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
        (hedapServerGameOn valid keyGen encrypt provision serverEval adversary bit n) =
      ProbComp.eval
        (Encryption.gameOn valid keyGen encrypt
          (toEncryptionAdversary provision serverEval adversary) bit n) := by
  simp only [hedapServerGameOn, Encryption.gameOn, toEncryptionAdversary,
    Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.msgs,
    Encryption.ChoiceOut.state, unframe_frame_append, dropFrame_frame_append,
    pmf_norm, apply_ite ProbComp.eval]

/-- Exact equality of distinguishing advantages at every security parameter `n`. -/
theorem advantage_hedapServerGameOn_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (provision : ℕ → ProbComp (List Bool))
    (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool))
    (adversary : HEDAPServerAdversary Msg) (n : ℕ) :
    Encryption.advantage
        (hedapServerGameOn valid keyGen encrypt provision serverEval adversary) n =
      Encryption.advantage
        (Encryption.gameOn valid keyGen encrypt
          (toEncryptionAdversary provision serverEval adversary)) n := by
  simp only [Encryption.advantage, eval_hedapServerGameOn_eq_baseGameOn]

/-- Uniform strict PPT preservation for the HE-DAP reduction adversary. -/
theorem isPPT_toEncryptionAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {provision : ℕ → ProbComp (List Bool)}
    {serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    {adversary : HEDAPServerAdversary Msg}
    (hprov : IsPPTOn encUnary encBits provision)
    (heval : IsPPTOn encServerEvalInput encBits (fun p ↦ serverEval p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hadv : adversary.IsPPT encMsg) :
    (toEncryptionAdversary provision serverEval adversary).IsPPT encMsg := by
  constructor
  · change IsPPTOn (encPair encUnary encBits) (Encryption.encChoiceOut encMsg)
      (fun p ↦ (toEncryptionAdversary provision serverEval adversary).choose p.1 p.2)
    dsimp only [toEncryptionAdversary]
    have hprov1 : IsPPTOn (encPair encUnary encBits) encBits (fun p ↦ provision p.1) :=
      hprov.preprocess (ComputableInPolyTime.fst encUnary encBits)
    apply hprov1.bind_with
    have hchooseArg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool ↦ (p.1.1, p.1.2, p.2))
        (encPair (encPair encUnary encBits) encBits) encHEDAPChooseInput := by
      dsimp only [encHEDAPChooseInput]
      fun_prop
    have hchoose : IsPPTOn (encPair (encPair encUnary encBits) encBits)
        (Encryption.encChoiceOut encMsg)
        (fun p ↦ adversary.choose p.1.1 p.1.2 p.2) :=
      hadv.choose.preprocess hchooseArg
    apply hchoose.bind_with
    let encCtx := encPair (encPair encUnary encBits) encBits
    let encAll := encPair encCtx (Encryption.encChoiceOut encMsg)
    have hpack : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦
          (p.2.1, frame p.1.1.2 ++ (frame p.1.2 ++ p.2.2)))
        encAll (Encryption.encChoiceOut encMsg) := by
      have hmsgs : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦ p.2.1)
          encAll (encPair encMsg encMsg) :=
        (ComputableInPolyTime.snd encCtx (Encryption.encChoiceOut encMsg)).fst'
      have hstate : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦
            frame p.1.1.2 ++ (frame p.1.2 ++ p.2.2))
          encAll encBits := by
        have hpk : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦ p.1.1.2)
            encAll encBits :=
          ((ComputableInPolyTime.fst encCtx (Encryption.encChoiceOut encMsg)).fst').snd'
        have hpar : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦ p.1.2)
            encAll encBits :=
          (ComputableInPolyTime.fst encCtx (Encryption.encChoiceOut encMsg)).snd'
        have hst : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦ p.2.2)
            encAll encBits :=
          (ComputableInPolyTime.snd encCtx (Encryption.encChoiceOut encMsg)).snd'
        have hinner : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦
              (p.1.2, p.2.2)) encAll (encPair encBits encBits) :=
          hpar.prod hst
        have houter : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × List Bool) × ((Msg × Msg) × List Bool) ↦
              (p.1.1.2, (p.1.2, p.2.2))) encAll (encPair encBits (encPair encBits encBits)) :=
          hpk.prod hinner
        exact houter.encoding_comp
      exact hmsgs.prod hstate
    exact hpack.isPPTOn
  · change IsPPTOn Encryption.encGuessInput encBool
      (fun p ↦ (toEncryptionAdversary provision serverEval adversary).guess p.1 p.2.1 p.2.2)
    dsimp only [toEncryptionAdversary]
    have hevalArg : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool ↦
          (p.1, unframe p.2.1, unframe (dropFrame p.2.1), p.2.2))
        Encryption.encGuessInput encServerEvalInput := by
      dsimp only [Encryption.encGuessInput, encServerEvalInput]
      fun_prop
    have hevalStep : IsPPTOn Encryption.encGuessInput encBits
        (fun p ↦ serverEval p.1 (unframe p.2.1) (unframe (dropFrame p.2.1)) p.2.2) :=
      heval.preprocess hevalArg
    apply hevalStep.bind_with
    have hguessArg : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool ↦
          (p.1.1, dropFrame (dropFrame p.1.2.1), p.1.2.2, p.2))
        (encPair Encryption.encGuessInput encBits) encHEDAPGuessInput := by
      dsimp only [Encryption.encGuessInput, encHEDAPGuessInput]
      fun_prop
    exact hadv.guess.preprocess hguessArg

/-- **Section 8 Main Security Theorem (`main.tex:991-999`)**: if the underlying homomorphic
encryption scheme `(keyGen, encrypt)` is IND-CPA secure (`Cslib.Crypto.Encryption.INDCPAOn`),
the server's HE-DAP provisioning routine `provision` is uniform PPT and independent of the
client's keys and plaintext, and the server's encrypted evaluation routine `serverEval` is
uniform PPT, then HE-DAP protects client inputs against every uniform PPT semi-honest server
adversary. -/
theorem hedap_semiHonest_indCPAOn {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {provision : ℕ → ProbComp (List Bool)}
    {serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    (hINDCPA : Encryption.INDCPAOn valid encMsg keyGen encrypt)
    (hprov : IsPPTOn encUnary encBits provision)
    (heval : IsPPTOn encServerEvalInput encBits (fun p ↦ serverEval p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    HEDAPSemiHonestINDCPAOn valid encMsg keyGen encrypt provision serverEval := by
  intro adversary hadv
  have hred := hINDCPA (toEncryptionAdversary provision serverEval adversary)
    (isPPT_toEncryptionAdversary hprov heval hadv)
  simpa only [eval_hedapServerGameOn_eq_baseGameOn] using hred

/-- **Leveled Bootstrappable FHE Corollary (`main.tex:994-999`)**: directly instantiating
`hedap_semiHonest_indCPAOn` on `CslibFrontier`'s depth-budgeted bootstrappable leveled FHE
scheme `Cslib.Crypto.Homomorphic.Leveled.scheme D budget` via `Leveled.indCPA_scheme`. -/
theorem hedap_leveledFHE_semiHonest_indCPA {E : Homomorphic.Scheme}
    {secretWidth ciphertextWidth width budget : ℕ → ℕ}
    (D : Homomorphic.DecryptionCircuits E secretWidth ciphertextWidth)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encPair encUnary (encPair encBits encBool)) encBits
      (fun p ↦ E.encrypt p.1 p.2.1 p.2.2))
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbudget : ComputableInPolyTime budget encUnary encUnary)
    {provision : ℕ → ProbComp (List Bool)}
    {serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    (hprov : IsPPTOn encUnary encBits provision)
    (heval : IsPPTOn encServerEvalInput encBits (fun p ↦ serverEval p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    HEDAPSemiHonestINDCPA (Homomorphic.Leveled.scheme D budget).keyGen
      (Homomorphic.Leveled.scheme D budget).encrypt provision serverEval :=
  hedap_semiHonest_indCPAOn
    (Homomorphic.Leveled.indCPA_scheme hsecure hkeyGen hencrypt hwidth hbudget D)
    hprov heval

/-- Concrete non-degenerate PPT witness inhabiting the provisioning and server-evaluation
hypotheses of `hedap_semiHonest_indCPAOn` and `hedap_leveledFHE_semiHonest_indCPA`
(encoding a nontrivial parameter word and framing the `(params, ciphertext)` evaluation
artifact). -/
theorem hedap_security_nonvacuous_witness :
    ∃ (provision : ℕ → ProbComp (List Bool))
      (serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)),
      (∀ n, ProbComp.eval (provision n) ≠ ProbComp.eval (pure [])) ∧
      IsPPTOn encUnary encBits provision ∧
      IsPPTOn encServerEvalInput encBits (fun p ↦ serverEval p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let provision : ℕ → ProbComp (List Bool) := fun _ ↦ pure [true, false, true]
  let serverEval : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool) :=
    fun _ _ params ct ↦ pure (frame params ++ ct)
  refine ⟨provision, serverEval, ?_, ?_, ?_⟩
  · intro n hEq
    have h1 := congrArg (fun μ ↦ μ [true, false, true]) hEq
    simp [provision] at h1
  · have hconst : ComputableInPolyTime (fun _ : ℕ ↦ ([true, false, true] : List Bool))
        encUnary encBits := by
      fun_prop
    exact hconst.isPPTOn
  · have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool ↦ (p.2.2.1, p.2.2.2))
        encServerEvalInput (encPair encBits encBits) := by
      dsimp only [encServerEvalInput]
      fun_prop
    exact hpair.encoding_comp.isPPTOn

end Papers.arxiv_2606_10477

end
