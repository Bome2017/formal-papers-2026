module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Gandhi, Aakankshya Das, Aswani Kumar
   Cherukuri, "On Implementing Hybrid Post-Quantum End-to-End Encryption", arXiv:2601.14926,
   https://arxiv.org/abs/2601.14926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Vector
public import Papers.arxiv_2601_14926.Confidentiality
public import Papers.arxiv_2601_14926.Correctness
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Forward Secrecy, Post-Compromise Key Rotation, and Static-Key Failure

Formalizes the forward-secrecy and key-rotation claims from Section 1 and Section 4 item iii of
`arXiv:2601.14926`, clarifying the mathematical distinction between ephemeral keypair generation
and static keypair reuse:

1. **Ephemeral-Keypair Forward Secrecy** (`ephemeralForwardSecrecy_advantage_eq`,
   `ephemeralForwardSecrecy_hybridE2EE_le`): when each session generates an independent ephemeral
   KEM keypair `(pk_t, sk_t)` and erases past secret keys, compromising all secret keys from
   session `compromise` onward yields zero additional advantage against any earlier session
   `target < compromise` — the adversary's advantage equals its single-session CPA advantage.
2. **Post-Compromise Security via Key Rotation** (`postCompromise_advantage_eq`,
   `postCompromise_hybridE2EE_le`): after compromising all secret keys up to `compromise`,
   rotating to a fresh independent keypair for session `target > compromise` restores exact
   single-session security (§4 item iii, "messages that are encrypted after the key rotation").
3. **Static-Key Forward-Secrecy Failure** (`staticKey_compromise_advantage_eq_one`,
   `staticKey_hybridE2EE_compromise_advantage_eq_one`): if a long-term keypair `(pk, sk)` is
   reused across sessions (even with fresh encapsulation per session), compromising `sk` later
   lets an adversary decrypt past ciphertexts and distinguish any distinct admissible plaintexts
   with advantage `1`.

## Main results

- `Papers.arxiv_2601_14926.ephemeralForwardSecrecy_advantage_eq`
- `Papers.arxiv_2601_14926.ephemeralForwardSecrecy_hybridE2EE_le`
- `Papers.arxiv_2601_14926.postCompromise_advantage_eq`
- `Papers.arxiv_2601_14926.postCompromise_hybridE2EE_le`
- `Papers.arxiv_2601_14926.staticKey_compromise_advantage_eq_one`
- `Papers.arxiv_2601_14926.staticKey_hybridE2EE_compromise_advantage_eq_one`
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Ephemeral-Keypair Forward Secrecy (§1, §4 item iii) -/

section EphemeralForwardSecrecy

variable {PK SK CT SS K M C σ : Type}

/-- Ephemeral-keypair forward secrecy experiment (§1, §4 item iii): across `T` sessions with
independently generated ephemeral keypairs `(pk_t, sk_t) ← P.keyGen`, the adversary observes all
`T` public keys and compromises every secret key at or after `compromise`, while attempting to
distinguish the plaintext encrypted in an earlier session `target` (`target < compromise`). -/
@[expose]
def ephemeralForwardSecrecyExperiment (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (T : ℕ) (target compromise : Fin T)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // compromise ≤ j} → SK))
      (MessagePair M) C Bool σ) (b : Bool) : Experiment := do
  let keys ← OracleComp.replicateFin T P.keyGen
  let view := (fun t => (keys t).1, fun j : {j : Fin T // compromise ≤ j} => (keys j.1).2)
  lrExperiment (fun v => valid (v.1 target)) (fun v m => P.encrypt (v.1 target) m) A b view

/-- Single-session CPA reduction for the ephemeral-keypair forward-secrecy game: plug the single
challenge public key `pk` into slot `target` and sample all other ephemeral session keypairs
honestly, exposing all public keys and all secret keys from `compromise` onward. -/
@[expose]
def forwardSecrecyToSingle (P : PKE PK SK M C) (T : ℕ) (target compromise : Fin T)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // compromise ≤ j} → SK))
      (MessagePair M) C Bool σ) :
    TwoStage PK (MessagePair M) C Bool σ where
  choose pk := do
    let otherKeys ← OracleComp.replicateFin T P.keyGen
    let pks : Fin T → PK := Function.update (fun t => (otherKeys t).1) target pk
    let leakedSks : {j : Fin T // compromise ≤ j} → SK := fun j => (otherKeys j.1).2
    A.choose (pks, leakedSks)
  guess := A.guess

/-- Whenever `target < compromise`, the ephemeral-keypair forward-secrecy experiment has the exact
same output distribution as the single-session CPA experiment against `forwardSecrecyToSingle`. -/
theorem eval_ephemeralForwardSecrecyExperiment_eq_cpaExperiment (P : PKE PK SK M C)
    (valid : PK → M → M → Bool) (T : ℕ) {target compromise : Fin T} (hlt : target < compromise)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // compromise ≤ j} → SK))
      (MessagePair M) C Bool σ) (b : Bool) :
    ProbComp.eval (ephemeralForwardSecrecyExperiment P valid T target compromise A b) =
      ProbComp.eval (P.cpaExperiment valid (forwardSecrecyToSingle P T target compromise A) b) := by
  have hview : ∀ (otherKeys : Fin T → PK × SK) (targetKey : PK × SK),
      (Function.update (fun t => (otherKeys t).1) target targetKey.1,
        fun j : {j : Fin T // compromise ≤ j} => (otherKeys j.1).2) =
      (fun t => (Function.update otherKeys target targetKey t).1,
        fun j : {j : Fin T // compromise ≤ j} =>
          (Function.update otherKeys target targetKey j.1).2) := by
    intro otherKeys targetKey
    ext t
    · by_cases ht : t = target
      · subst ht; simp
      · simp [ht]
    · have hne : t.1 ≠ target := ne_of_gt (lt_of_lt_of_le hlt t.2)
      simp [hne]
  have hpi := ProbComp.eval_bind_pi_update (fun _ : Fin T => P.keyGen) target
  simp only [ephemeralForwardSecrecyExperiment, PKE.cpaExperiment, forwardSecrecyToSingle,
    OracleComp.replicateFin_eq_pi, eval_lrExperiment, ProbComp.eval_bind, PMF.bind_bind]
  conv_lhs => rw [← hpi, PMF.bind_bind]
  refine congrArg (ProbComp.eval P.keyGen).bind (funext fun targetKey => ?_)
  rw [PMF.bind_map]
  refine congrArg (ProbComp.eval (OracleComp.pi fun _ : Fin T => P.keyGen)).bind
    (funext fun otherKeys => ?_)
  simp only [Function.comp_def, ← hview otherKeys targetKey, Function.update_self]

/-- **Ephemeral-Keypair Forward Secrecy (Exact Reduction)**: leaking all future secret keys from
`compromise` onward gives zero advantage beyond the single-session CPA advantage of
`forwardSecrecyToSingle`. -/
theorem ephemeralForwardSecrecy_advantage_eq (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (T : ℕ) {target compromise : Fin T} (hlt : target < compromise)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // compromise ≤ j} → SK))
      (MessagePair M) C Bool σ) :
    Experiment.advantage (ephemeralForwardSecrecyExperiment P valid T target compromise A false)
        (ephemeralForwardSecrecyExperiment P valid T target compromise A true) =
      Experiment.advantage
        (P.cpaExperiment valid (forwardSecrecyToSingle P T target compromise A) false)
        (P.cpaExperiment valid (forwardSecrecyToSingle P T target compromise A) true) := by
  simp only [Experiment.advantage,
    eval_ephemeralForwardSecrecyExperiment_eq_cpaExperiment P valid T hlt A]

/-- **Hybrid E2EE Ephemeral Forward-Secrecy Bound (§1)**: for `hybridE2EE E kdf D` with ephemeral
per-session keypairs, the forward-secrecy advantage against any past session `target < compromise`
is bounded by twice the KEM advantage plus the one-time symmetric cipher advantage. -/
theorem ephemeralForwardSecrecy_hybridE2EE_le (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (valid : M → M → Bool) (T : ℕ) {target compromise : Fin T}
    (hlt : target < compromise)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // compromise ≤ j} → SK))
      (MessagePair M) (CT × C) Bool σ) :
    let B := forwardSecrecyToSingle (hybridE2EE E kdf D) T target compromise A
    Experiment.advantage
        (ephemeralForwardSecrecyExperiment (hybridE2EE E kdf D) (fun _ => valid)
          T target compromise A false)
        (ephemeralForwardSecrecyExperiment (hybridE2EE E kdf D) (fun _ => valid)
          T target compromise A true) ≤
      2 * Experiment.advantage
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) false)
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) true) +
        Experiment.advantage
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B) false)
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B)
            true) := by
  dsimp only
  rw [ephemeralForwardSecrecy_advantage_eq (hybridE2EE E kdf D) (fun _ => valid) T hlt A]
  exact advantage_hybridE2EE_le_two_mul E kdf sampleSS sampleKey hlaw D valid _

end EphemeralForwardSecrecy

/-! ### Post-Compromise Security via Key Rotation (§4 item iii) -/

section PostCompromiseRotation

variable {PK SK CT SS K M C σ : Type}

/-- Post-compromise security (key rotation) experiment (§4 item iii): across `T` sessions with
independently generated keypairs `(pk_t, sk_t) ← P.keyGen`, the adversary observes all `T` public
keys and compromises every secret key up to and including `compromise`, while attempting to
distinguish a plaintext encrypted in a post-rotation session `target` (`compromise < target`). -/
@[expose]
def postCompromiseExperiment (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (T : ℕ) (target compromise : Fin T)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // j ≤ compromise} → SK))
      (MessagePair M) C Bool σ) (b : Bool) : Experiment := do
  let keys ← OracleComp.replicateFin T P.keyGen
  let view := (fun t => (keys t).1, fun j : {j : Fin T // j ≤ compromise} => (keys j.1).2)
  lrExperiment (fun v => valid (v.1 target)) (fun v m => P.encrypt (v.1 target) m) A b view

/-- Single-session CPA reduction for the post-compromise key-rotation game: plug `pk` into slot
`target` (`compromise < target`) and expose all public keys and secret keys up to `compromise`. -/
@[expose]
def postCompromiseToSingle (P : PKE PK SK M C) (T : ℕ) (target compromise : Fin T)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // j ≤ compromise} → SK))
      (MessagePair M) C Bool σ) :
    TwoStage PK (MessagePair M) C Bool σ where
  choose pk := do
    let otherKeys ← OracleComp.replicateFin T P.keyGen
    let pks : Fin T → PK := Function.update (fun t => (otherKeys t).1) target pk
    let leakedSks : {j : Fin T // j ≤ compromise} → SK := fun j => (otherKeys j.1).2
    A.choose (pks, leakedSks)
  guess := A.guess

/-- Whenever `compromise < target`, the post-compromise key-rotation experiment has the exact same
output distribution as the single-session CPA experiment against `postCompromiseToSingle`. -/
theorem eval_postCompromiseExperiment_eq_cpaExperiment (P : PKE PK SK M C)
    (valid : PK → M → M → Bool) (T : ℕ) {target compromise : Fin T} (hlt : compromise < target)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // j ≤ compromise} → SK))
      (MessagePair M) C Bool σ) (b : Bool) :
    ProbComp.eval (postCompromiseExperiment P valid T target compromise A b) =
      ProbComp.eval (P.cpaExperiment valid (postCompromiseToSingle P T target compromise A) b) := by
  have hview : ∀ (otherKeys : Fin T → PK × SK) (targetKey : PK × SK),
      (Function.update (fun t => (otherKeys t).1) target targetKey.1,
        fun j : {j : Fin T // j ≤ compromise} => (otherKeys j.1).2) =
      (fun t => (Function.update otherKeys target targetKey t).1,
        fun j : {j : Fin T // j ≤ compromise} =>
          (Function.update otherKeys target targetKey j.1).2) := by
    intro otherKeys targetKey
    ext t
    · by_cases ht : t = target
      · subst ht; simp
      · simp [ht]
    · have hne : t.1 ≠ target := ne_of_lt (lt_of_le_of_lt t.2 hlt)
      simp [hne]
  have hpi := ProbComp.eval_bind_pi_update (fun _ : Fin T => P.keyGen) target
  simp only [postCompromiseExperiment, PKE.cpaExperiment, postCompromiseToSingle,
    OracleComp.replicateFin_eq_pi, eval_lrExperiment, ProbComp.eval_bind, PMF.bind_bind]
  conv_lhs => rw [← hpi, PMF.bind_bind]
  refine congrArg (ProbComp.eval P.keyGen).bind (funext fun targetKey => ?_)
  rw [PMF.bind_map]
  refine congrArg (ProbComp.eval (OracleComp.pi fun _ : Fin T => P.keyGen)).bind
    (funext fun otherKeys => ?_)
  simp only [Function.comp_def, ← hview otherKeys targetKey, Function.update_self]

/-- **Post-Compromise Key-Rotation Security (Exact Reduction)**: after compromising all secret
keys at or before `compromise`, rotating to a fresh independent keypair restores exact
single-session security for every subsequent session `target > compromise`. -/
theorem postCompromise_advantage_eq (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (T : ℕ) {target compromise : Fin T} (hlt : compromise < target)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // j ≤ compromise} → SK))
      (MessagePair M) C Bool σ) :
    Experiment.advantage (postCompromiseExperiment P valid T target compromise A false)
        (postCompromiseExperiment P valid T target compromise A true) =
      Experiment.advantage
        (P.cpaExperiment valid (postCompromiseToSingle P T target compromise A) false)
        (P.cpaExperiment valid (postCompromiseToSingle P T target compromise A) true) := by
  simp only [Experiment.advantage,
    eval_postCompromiseExperiment_eq_cpaExperiment P valid T hlt A]

/-- **Hybrid E2EE Post-Compromise Security Bound (§4 item iii)**: rotating to a fresh KEM keypair
after compromise bounds the adversary's advantage on post-rotation sessions by `2 * Adv_KEM +
Adv_DEM`. -/
theorem postCompromise_hybridE2EE_le (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (valid : M → M → Bool) (T : ℕ) {target compromise : Fin T}
    (hlt : compromise < target)
    (A : TwoStage ((Fin T → PK) × ({j : Fin T // j ≤ compromise} → SK))
      (MessagePair M) (CT × C) Bool σ) :
    let B := postCompromiseToSingle (hybridE2EE E kdf D) T target compromise A
    Experiment.advantage
        (postCompromiseExperiment (hybridE2EE E kdf D) (fun _ => valid)
          T target compromise A false)
        (postCompromiseExperiment (hybridE2EE E kdf D) (fun _ => valid)
          T target compromise A true) ≤
      2 * Experiment.advantage
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) false)
          (E.cpaExperiment sampleSS
            (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) true) +
        Experiment.advantage
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B) false)
          (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B)
            true) := by
  dsimp only
  rw [postCompromise_advantage_eq (hybridE2EE E kdf D) (fun _ => valid) T hlt A]
  exact advantage_hybridE2EE_le_two_mul E kdf sampleSS sampleKey hlaw D valid _

end PostCompromiseRotation

/-! ### Static-Keypair Compromise Failure (Necessity of Ephemeral Key Generation) -/

section StaticKeyFailure

variable {PK SK CT SS K M C σ : Type}

/-- Static-keypair compromise experiment: a single long-term keypair `(pk, sk) ← P.keyGen` is
reused across sessions; the adversary chooses challenge messages `(m₀, m₁)` given `pk`, receives an
ephemeral encryption `ct` of `m_b`, and subsequently compromises `sk` in its guess stage. -/
@[expose]
def staticKeyCompromiseExperiment (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (A : TwoStage PK (MessagePair M) (C × SK) Bool σ) (b : Bool) : Experiment := do
  let keys ← P.keyGen
  let (pair, state) ← A.choose keys.1
  if valid keys.1 pair.msg₀ pair.msg₁ then
    let ct ← P.encrypt keys.1 (pair.select b)
    A.guess state (ct, keys.2)
  else
    pure false

/-- Explicit adversary against a static-keypair deployment: chooses distinct messages `(m₀, m₁)`
and, once the static secret key `sk` is compromised, decrypts the recorded ciphertext `ct` and
checks whether it equals `some m₁`. -/
@[expose]
def staticKeyDecryptAdversary [DecidableEq M] (P : PKE PK SK M C) (m₀ m₁ : M) :
    TwoStage PK (MessagePair M) (C × SK) Bool Unit where
  choose _ := pure (⟨m₀, m₁⟩, ())
  guess _ cs := pure (decide (P.decrypt cs.2 cs.1 = some m₁))

/-- **Static-Key Forward-Secrecy Failure**: for *every* correct PKE scheme `P` and any two
distinct admissible messages `m₀ ≠ m₁`, reusing a static keypair `(pk, sk)` allows a
post-compromise adversary to recover the past plaintext with distinguishing advantage `1`. -/
theorem staticKey_compromise_advantage_eq_one [DecidableEq M] (P : PKE PK SK M C)
    (valid : PK → M → M → Bool) (hP : P.Correct) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (hvalid : ∀ keys ∈ (ProbComp.eval P.keyGen).support, valid keys.1 m₀ m₁ = true) :
    Experiment.advantage
        (staticKeyCompromiseExperiment P valid (staticKeyDecryptAdversary P m₀ m₁) false)
        (staticKeyCompromiseExperiment P valid (staticKeyDecryptAdversary P m₀ m₁) true) = 1 := by
  have heval (b : Bool) :
      ProbComp.eval
        (staticKeyCompromiseExperiment P valid (staticKeyDecryptAdversary P m₀ m₁) b) =
        PMF.pure b := by
    simp only [staticKeyCompromiseExperiment, staticKeyDecryptAdversary, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval P.keyGen) (PMF.pure b)]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    simp only [hvalid keys hkeys, ↓reduceIte, ProbComp.eval_bind]
    rw [← PMF.bind_const (ProbComp.eval (P.encrypt keys.1 (MessagePair.select ⟨m₀, m₁⟩ b)))
      (PMF.pure b)]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    simp only [ProbComp.eval_pure, hP keys hkeys _ ct hct, Option.some.injEq]
    cases b
    · simp [hne]
    · simp
  simp only [Experiment.advantage, heval, Game.advantage_pure_false_left, Game.succProbability]
  simp

/-- **Hybrid E2EE Static-Key Failure Corollary**: even with fresh per-session KEM encapsulation,
reusing a static KEM keypair `(pk, sk)` fails forward secrecy (`advantage = 1` upon compromise
of `sk`), proving why ephemeral KEM keypair generation and past-key erasure are necessary. -/
theorem staticKey_hybridE2EE_compromise_advantage_eq_one [DecidableEq M]
    (E : KEM PK SK CT SS) (kdf : SS → K) (D : Cipher K M C) (valid : PK → M → M → Bool)
    (hE : E.Correct) (hD : D.Correct) {m₀ m₁ : M} (hne : m₀ ≠ m₁)
    (hvalid : ∀ keys ∈ (ProbComp.eval E.keyGen).support, valid keys.1 m₀ m₁ = true) :
    Experiment.advantage
        (staticKeyCompromiseExperiment (hybridE2EE E kdf D) valid
          (staticKeyDecryptAdversary (hybridE2EE E kdf D) m₀ m₁) false)
        (staticKeyCompromiseExperiment (hybridE2EE E kdf D) valid
          (staticKeyDecryptAdversary (hybridE2EE E kdf D) m₀ m₁) true) = 1 :=
  staticKey_compromise_advantage_eq_one (hybridE2EE E kdf D) valid (hybridE2EE_correct kdf hE hD)
    hne hvalid

end StaticKeyFailure

end Papers.arxiv_2601_14926
