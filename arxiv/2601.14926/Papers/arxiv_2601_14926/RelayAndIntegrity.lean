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

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Interleaved
public import CslibFrontier.Languages.Probabilistic.Vector
public import Papers.arxiv_2601_14926.Confidentiality
public import Papers.arxiv_2601_14926.Correctness
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Zero-Trust Relay Server Confidentiality, Integrity, and Authentication Boundary

Formalizes the zero-trust relay server guarantees and threat-model boundaries from Sections 1, 3.1,
and 5 of `arXiv:2601.14926`:

1. **Passive Multi-Session Zero-Trust Relay Blindness** (`advantage_relayMultiSession_le`,
   `advantage_relayMultiSession_hybridE2EE_le`): an honest-but-curious relay server forwarding `q`
   hybrid ciphertexts under `pk` has distinguishing advantage at most the sum of `q` single-session
   advantages (hence bounded by `q` KEM+DEM reductions).
2. **Active Compromised Relay Server Security** (`zeroTrustRelay_multiCCA2_of_kem_ae`,
   `zeroTrustRelay_interleavedCCA2_of_kem_ae`): even an active compromised relay server with
   multi-challenge and interleaved adaptive decryption oracle access has negligible distinguishing
   advantage under our IND-CCA2 KEM + KDF + Authenticated Encryption theorem.
3. **Session-Bound Hybrid Ciphertext Integrity** (`sessionIntegrity_succProbability_le`): an active
   relay server observing `(pk, ct_kem, ct_dem)` cannot tamper with the DEM payload `ct_dem' ≠
   ct_dem` under the encapsulated session key except with probability at most
   `Adv_KEM + Adv_DEM_1CI`.
4. **Sender-Authentication Boundary without Digital Signatures**
   (`activeRelay_keySubstitution_forgery`, `activeRelay_word_keySubstitution_forgery`): because
   `pk` is public and the protocol omits digital signatures (as explicitly noted in §1), an active
   relay can generate a fresh valid ciphertext `(ct_kem', ct_dem')` for any chosen message `m'`
   that decrypts to `some m'` with probability `1` — rigorously confirming why §1 defers sender
   verification to digital signatures and clarifying §5's informal remark "confirms the sender".

## Main results

- `Papers.arxiv_2601_14926.advantage_relayMultiSession_le`
- `Papers.arxiv_2601_14926.advantage_relayMultiSession_hybridE2EE_le`
- `Papers.arxiv_2601_14926.zeroTrustRelay_multiCCA2_of_kem_ae`
- `Papers.arxiv_2601_14926.zeroTrustRelay_interleavedCCA2_of_kem_ae`
- `Papers.arxiv_2601_14926.sessionIntegrity_succProbability_le`
- `Papers.arxiv_2601_14926.activeRelay_keySubstitution_forgery`
- `Papers.arxiv_2601_14926.activeRelay_word_keySubstitution_forgery`
-/

public section

namespace Papers.arxiv_2601_14926

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Passive Multi-Session Zero-Trust Relay Blindness (§1, §3.1 item v, Fig. 3) -/

section ZeroTrustRelayMultiSession

variable {PK SK CT SS K M C σ : Type}

/-- Multi-session zero-trust relay server experiment (§1, §3.1 item v, Fig. 3): an honest-but-
curious relay server observes the recipient's public key `pk` (never `sk`), selects `q` challenge
message pairs, and receives the transcript of `q` independently encrypted ciphertexts forwarded
through the relay under challenge bit `b`. -/
@[expose]
def relayMultiSessionExperiment (P : PKE PK SK M C) (valid : PK → M → M → Bool) (q : ℕ)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) (b : Bool) : Experiment := do
  let keys ← P.keyGen
  let (pairs, state) ← A.choose keys.1
  if (List.finRange q).all (fun i => valid keys.1 (pairs i).msg₀ (pairs i).msg₁) then
    let cts ← OracleComp.pi fun i => P.encrypt keys.1 ((pairs i).select b)
    A.guess state cts
  else
    pure false

/-- The `k`-th hybrid experiment for `relayMultiSessionExperiment`: sessions `i < k` encrypt
`msg₁`, while sessions `i ≥ k` encrypt `msg₀`. -/
private def relayHybridExperiment (P : PKE PK SK M C) (valid : PK → M → M → Bool) (q k : ℕ)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) : Experiment := do
  let keys ← P.keyGen
  let (pairs, state) ← A.choose keys.1
  if (List.finRange q).all (fun i => valid keys.1 (pairs i).msg₀ (pairs i).msg₁) then
    let cts ← OracleComp.pi fun i => P.encrypt keys.1 ((pairs i).select (decide (i.val < k)))
    A.guess state cts
  else
    pure false

/-- Single-session reduction adversary at hybrid index `j : Fin q` for the `q`-session zero-trust
relay server experiment. -/
@[expose]
def relayToSingle (P : PKE PK SK M C) (valid : PK → M → M → Bool) (q : ℕ) (j : Fin q)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) :
    TwoStage PK (MessagePair M) C Bool (PK × (Fin q → MessagePair M) × σ × Bool) where
  choose pk := do
    let (pairs, state) ← A.choose pk
    let ok := (List.finRange q).all (fun i => valid pk (pairs i).msg₀ (pairs i).msg₁)
    return (pairs j, (pk, pairs, state, ok))
  guess st ct :=
    let (pk, pairs, state, ok) := st
    if ok then do
      let otherCts ← OracleComp.pi fun i : Fin q =>
        P.encrypt pk ((pairs i).select (decide (i.val < j.val)))
      A.guess state (Function.update otherCts j ct)
    else
      pure false

/-- Replacing coordinate `j` of `OracleComp.pi` with a fixed value `x` depends only on the
programs at coordinates `i ≠ j`. -/
private theorem eval_pi_map_update_congr {m : ℕ} {α : Fin m → Type}
    (p₁ p₂ : (i : Fin m) → ProbComp (α i)) (j : Fin m) (x : α j)
    (h : ∀ i, i ≠ j → p₁ i = p₂ i) :
    (ProbComp.eval (OracleComp.pi p₁)).map (fun r => Function.update r j x) =
      (ProbComp.eval (OracleComp.pi p₂)).map (fun r => Function.update r j x) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def, Fin.update_cons_zero, PMF.bind_const]
      have htail : (fun i : Fin m => p₁ i.succ) = (fun i : Fin m => p₂ i.succ) :=
        funext fun i => h i.succ (Fin.succ_ne_zero i)
      rw [htail]
    | succ k =>
      simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
        PMF.map_comp, Function.comp_def, ← Fin.cons_update]
      rw [h 0 (Fin.succ_ne_zero k).symm]
      refine congrArg (ProbComp.eval (p₂ 0)).bind (funext fun first => ?_)
      have hsub := ih (fun i => p₁ i.succ) (fun i => p₂ i.succ) k x
        (fun i hi => h i.succ fun hEq => hi (Fin.succ_inj.mp hEq))
      have hlift := congrArg (PMF.map (Fin.cons first)) hsub
      simpa only [PMF.map_comp, Function.comp_def] using hlift

private theorem eval_cpaExperiment_relayToSingle_false (P : PKE PK SK M C)
    (valid : PK → M → M → Bool) (q : ℕ) (j : Fin q)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) :
    ProbComp.eval (P.cpaExperiment valid (relayToSingle P valid q j A) false) =
      ProbComp.eval (relayHybridExperiment P valid q j.val A) := by
  simp only [PKE.cpaExperiment, relayToSingle, relayHybridExperiment, eval_lrExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  refine congrArg (ProbComp.eval P.keyGen).bind (funext fun keys => ?_)
  refine congrArg (ProbComp.eval (A.choose keys.1)).bind (funext fun ps => ?_)
  by_cases hok : (List.finRange q).all (fun i => valid keys.1 (ps.1 i).msg₀ (ps.1 i).msg₁) = true
  · have hvj : valid keys.1 (ps.1 j).msg₀ (ps.1 j).msg₁ = true :=
      (List.all_eq_true.mp hok) j (List.mem_finRange j)
    simp only [hok, hvj, ↓reduceIte, MessagePair.select_false, ProbComp.eval_bind]
    have hpi := ProbComp.eval_bind_pi_update
      (fun i : Fin q => P.encrypt keys.1 ((ps.1 i).select (decide (i.val < j.val)))) j
    simp only [lt_irrefl, decide_false, MessagePair.select_false] at hpi
    conv_rhs => rw [← hpi, PMF.bind_bind]
    refine congrArg (ProbComp.eval (P.encrypt keys.1 (ps.1 j).msg₀)).bind (funext fun ct => ?_)
    rw [PMF.bind_map]
    rfl
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [ProbComp.eval_pure, PMF.bind_const]

private theorem eval_cpaExperiment_relayToSingle_true (P : PKE PK SK M C)
    (valid : PK → M → M → Bool) (q : ℕ) (j : Fin q)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) :
    ProbComp.eval (P.cpaExperiment valid (relayToSingle P valid q j A) true) =
      ProbComp.eval (relayHybridExperiment P valid q (j.val + 1) A) := by
  simp only [PKE.cpaExperiment, relayToSingle, relayHybridExperiment, eval_lrExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  refine congrArg (ProbComp.eval P.keyGen).bind (funext fun keys => ?_)
  refine congrArg (ProbComp.eval (A.choose keys.1)).bind (funext fun ps => ?_)
  by_cases hok : (List.finRange q).all (fun i => valid keys.1 (ps.1 i).msg₀ (ps.1 i).msg₁) = true
  · have hvj : valid keys.1 (ps.1 j).msg₀ (ps.1 j).msg₁ = true :=
      (List.all_eq_true.mp hok) j (List.mem_finRange j)
    simp only [hok, hvj, ↓reduceIte, MessagePair.select_true, ProbComp.eval_bind]
    have hpi := ProbComp.eval_bind_pi_update
      (fun i : Fin q => P.encrypt keys.1 ((ps.1 i).select (decide (i.val < j.val + 1)))) j
    simp only [Nat.lt_succ_self, decide_true, MessagePair.select_true] at hpi
    conv_rhs => rw [← hpi, PMF.bind_bind]
    refine congrArg (ProbComp.eval (P.encrypt keys.1 (ps.1 j).msg₁)).bind (funext fun ct => ?_)
    rw [PMF.bind_map]
    have hcongr := eval_pi_map_update_congr
      (fun i : Fin q => P.encrypt keys.1 ((ps.1 i).select (decide (i.val < j.val))))
      (fun i : Fin q => P.encrypt keys.1 ((ps.1 i).select (decide (i.val < j.val + 1))))
      j ct fun i hi => by
        have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
        have hiff : i.val < j.val ↔ i.val < j.val + 1 := by omega
        simp only [decide_eq_decide.mpr hiff]
    have hbind := congrArg (fun law => law.bind (fun r => ProbComp.eval (A.guess ps.2 r))) hcongr
    simpa only [PMF.bind_map, Function.comp_def] using hbind
  · simp only [hok, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [ProbComp.eval_pure, PMF.bind_const]

private theorem advantage_relayHybrid_le_sum (P : PKE PK SK M C) (valid : PK → M → M → Bool)
    (q : ℕ) (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) :
    ∀ k, k ≤ q →
      Experiment.advantage (relayHybridExperiment P valid q 0 A)
          (relayHybridExperiment P valid q k A) ≤
        ∑ j : Fin q, if j.val < k then
          Experiment.advantage
            (P.cpaExperiment valid (relayToSingle P valid q j A) false)
            (P.cpaExperiment valid (relayToSingle P valid q j A) true)
        else 0
  | 0, _ => by
    simp [Experiment.advantage]
  | k + 1, hk => by
    have hk' : k ≤ q := Nat.le_of_succ_le hk
    have ih := advantage_relayHybrid_le_sum P valid q A k hk'
    let jk : Fin q := ⟨k, hk⟩
    have hstep :
        Experiment.advantage (relayHybridExperiment P valid q k A)
            (relayHybridExperiment P valid q (k + 1) A) =
          Experiment.advantage
            (P.cpaExperiment valid (relayToSingle P valid q jk A) false)
            (P.cpaExperiment valid (relayToSingle P valid q jk A) true) := by
      simp only [Experiment.advantage, eval_cpaExperiment_relayToSingle_false,
        eval_cpaExperiment_relayToSingle_true, jk]
    have htri :
        Experiment.advantage (relayHybridExperiment P valid q 0 A)
            (relayHybridExperiment P valid q (k + 1) A) ≤
          Experiment.advantage (relayHybridExperiment P valid q 0 A)
              (relayHybridExperiment P valid q k A) +
            Experiment.advantage (relayHybridExperiment P valid q k A)
              (relayHybridExperiment P valid q (k + 1) A) :=
      Game.advantage_triangle _ _ _
    have hsum :
        (∑ j : Fin q, if j.val < k then
            Experiment.advantage
              (P.cpaExperiment valid (relayToSingle P valid q j A) false)
              (P.cpaExperiment valid (relayToSingle P valid q j A) true)
          else 0) +
          Experiment.advantage
            (P.cpaExperiment valid (relayToSingle P valid q jk A) false)
            (P.cpaExperiment valid (relayToSingle P valid q jk A) true) =
        ∑ j : Fin q, if j.val < k + 1 then
          Experiment.advantage
            (P.cpaExperiment valid (relayToSingle P valid q j A) false)
            (P.cpaExperiment valid (relayToSingle P valid q j A) true)
        else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jk),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ jk)]
      simp only [jk, lt_irrefl, ↓reduceIte, zero_add, Nat.lt_succ_self]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : j.val < k ↔ j.val < k + 1 := by omega
      simp only [hiff]
    calc
      Experiment.advantage (relayHybridExperiment P valid q 0 A)
          (relayHybridExperiment P valid q (k + 1) A)
        ≤ Experiment.advantage (relayHybridExperiment P valid q 0 A)
              (relayHybridExperiment P valid q k A) +
            Experiment.advantage (relayHybridExperiment P valid q k A)
              (relayHybridExperiment P valid q (k + 1) A) := htri
      _ ≤ (∑ j : Fin q, if j.val < k then
              Experiment.advantage
                (P.cpaExperiment valid (relayToSingle P valid q j A) false)
                (P.cpaExperiment valid (relayToSingle P valid q j A) true)
            else 0) +
            Experiment.advantage
              (P.cpaExperiment valid (relayToSingle P valid q jk A) false)
              (P.cpaExperiment valid (relayToSingle P valid q jk A) true) := by
          rw [hstep]; exact add_le_add ih le_rfl
      _ = ∑ j : Fin q, if j.val < k + 1 then
            Experiment.advantage
              (P.cpaExperiment valid (relayToSingle P valid q j A) false)
              (P.cpaExperiment valid (relayToSingle P valid q j A) true)
          else 0 := hsum

/-- **Zero-Trust Relay Server Multi-Session Blindness (§1, §3.1 item v, Fig. 3)**: the
distinguishing advantage of an honest-but-curious relay server observing `q` relayed ciphertexts
is at most the sum over `j : Fin q` of the single-session CPA advantages of `relayToSingle`. -/
theorem advantage_relayMultiSession_le (P : PKE PK SK M C) (valid : PK → M → M → Bool) (q : ℕ)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → C) Bool σ) :
    Experiment.advantage (relayMultiSessionExperiment P valid q A false)
        (relayMultiSessionExperiment P valid q A true) ≤
      ∑ j : Fin q,
        Experiment.advantage
          (P.cpaExperiment valid (relayToSingle P valid q j A) false)
          (P.cpaExperiment valid (relayToSingle P valid q j A) true) := by
  have h0 :
      relayHybridExperiment P valid q 0 A = relayMultiSessionExperiment P valid q A false := by
    simp [relayHybridExperiment, relayMultiSessionExperiment]
  have hq :
      relayHybridExperiment P valid q q A = relayMultiSessionExperiment P valid q A true := by
    simp only [relayHybridExperiment, relayMultiSessionExperiment]
    congr 1; funext keys; congr 1; funext ps; split_ifs
    · congr 1; congr 1; funext i; simp [i.isLt]
    · rfl
  have h := advantage_relayHybrid_le_sum P valid q A q le_rfl
  rw [h0, hq] at h
  simpa only [Fin.is_lt, ↓reduceIte] using h

/-- **Hybrid E2EE Multi-Session Zero-Trust Relay Bound**: specializing
`advantage_relayMultiSession_le` to `hybridE2EE E kdf D` bounds the relay server's `q`-session
advantage by the sum of `q` KEM+DEM single-session bounds. -/
theorem advantage_relayMultiSession_hybridE2EE_le (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (valid : M → M → Bool) (q : ℕ)
    (A : TwoStage PK (Fin q → MessagePair M) (Fin q → CT × C) Bool σ) :
    Experiment.advantage
        (relayMultiSessionExperiment (hybridE2EE E kdf D) (fun _ => valid) q A false)
        (relayMultiSessionExperiment (hybridE2EE E kdf D) (fun _ => valid) q A true) ≤
      ∑ j : Fin q,
        let B := relayToSingle (hybridE2EE E kdf D) (fun _ => valid) q j A
        (2 * Experiment.advantage
            (E.cpaExperiment sampleSS
              (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) false)
            (E.cpaExperiment sampleSS
              (kdfKEMDistinguisher kdf (KEM.hybridHiddenBitDistinguisher D valid B)) true) +
          Experiment.advantage
            (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B)
              false)
            (D.oneTimeExperiment sampleKey valid (KEM.hybridCipherAdversary (kdfKEM E kdf) B)
              true)) := by
  refine (advantage_relayMultiSession_le (hybridE2EE E kdf D) (fun _ => valid) q A).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  exact advantage_hybridE2EE_le_two_mul E kdf sampleSS sampleKey hlaw D valid _

end ZeroTrustRelayMultiSession

/-! ### Active Compromised Relay Server Security (Multi-Challenge & Interleaved CCA2) -/

section ActiveRelayCCA2

/-- **Active Zero-Trust Relay Multi-Challenge CCA2 Security (§1)**: even an active compromised
relay server choosing a batch of challenge message pairs and querying a decryption oracle on
arbitrary non-challenge ciphertexts has negligible distinguishing advantage. -/
theorem zeroTrustRelay_multiCCA2_of_kem_ae (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkem : KEMINDCCA keyLen keyGen encaps decaps)
    (hAE : E.AuthenticatedEncryption)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    Encryption.INDCCA2MultiOn secParamLenValid encBits encBits keyGen
      (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) := by
  have hsingle := hybridE2EE_indcca2_of_kem_ae E hkem hAE hkeyGen hencaps hdecaps hF hlaw hcorrect
  have henc := Encryption.isPPTOn_hybridEncrypt (isPPTOn_kdfEncaps hF hencaps) E.encrypt_ppt
  have hdec := Encryption.computableInPolyTime_hybridDecrypt
    (computableInPolyTime_kdfDecaps hF hdecaps) E.decrypt_polyTime
  exact hsingle.indcca2MultiOn computableInPolyTime_secParamLenValid hkeyGen henc hdec

/-- **Active Zero-Trust Relay Interleaved CCA2 Security (§1)**: even an active compromised relay
server adaptively interleaving challenge encryption queries and decryption queries across an
ongoing messaging session has negligible distinguishing advantage. -/
theorem zeroTrustRelay_interleavedCCA2_of_kem_ae (E : SymmetricCipher)
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkem : KEMINDCCA keyLen keyGen encaps decaps)
    (hAE : E.AuthenticatedEncryption)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    Encryption.INDCCA2InterleavedOn secParamLenValid encBits encBits keyGen
      (e2eeEncrypt F encaps E) (e2eeDecrypt F decaps E) := by
  have hsingle := hybridE2EE_indcca2_of_kem_ae E hkem hAE hkeyGen hencaps hdecaps hF hlaw hcorrect
  have henc := Encryption.isPPTOn_hybridEncrypt (isPPTOn_kdfEncaps hF hencaps) E.encrypt_ppt
  have hdec := Encryption.computableInPolyTime_hybridDecrypt
    (computableInPolyTime_kdfDecaps hF hdecaps) E.decrypt_polyTime
  exact hsingle.indcca2InterleavedOn computableInPolyTime_secParamLenValid hkeyGen henc hdec

end ActiveRelayCCA2

/-! ### Session-Bound Hybrid Ciphertext Integrity (§1, §3.1 items iv–vi) -/

section SessionIntegrity

variable {PK SK CT SS K M C σ : Type}

/-- One-time ciphertext integrity experiment for a typed symmetric cipher `D` with key distribution
`sampleKey`: the adversary chooses a plaintext `m`, sees a single encryption `ctD` under a fresh key
`k ← sampleKey`, and wins if it outputs a distinct ciphertext `ctD' ≠ ctD` that decrypts without
rejection. -/
@[expose]
def cipherOneTimeIntegrityExperiment [DecidableEq C] (D : Cipher K M C) (sampleKey : ProbComp K)
    (A : TwoStage Unit M C C σ) : Experiment := do
  let k ← sampleKey
  let (m, state) ← A.choose ()
  let ctD ← D.encrypt k m
  let ctD' ← A.guess state ctD
  return decide (ctD' ≠ ctD) && (D.decrypt k ctD').isSome

/-- Session-bound hybrid ciphertext integrity experiment (§1, §3.1 items iv–vi): an active relay
server observes `pk` and a single honest hybrid ciphertext `(ctK, ctD)` for its chosen message `m`,
and wins if it outputs a tampered DEM component `ctD' ≠ ctD` such that `(ctK, ctD')` decrypts
without rejection under the recipient's secret key `sk`. -/
@[expose]
def sessionIntegrityExperiment [DecidableEq C] (E : KEM PK SK CT SS) (kdf : SS → K)
    (D : Cipher K M C) (A : TwoStage PK M (CT × C) C σ) : Experiment := do
  let keys ← E.keyGen
  let (m, state) ← A.choose keys.1
  let encapsulated ← E.encaps keys.1
  let ctD ← D.encrypt (kdf encapsulated.2) m
  let ctD' ← A.guess state (encapsulated.1, ctD)
  return decide (ctD' ≠ ctD) && ((hybridE2EE E kdf D).decrypt keys.2 (encapsulated.1, ctD')).isSome

/-- KEM distinguisher built from a session-bound hybrid ciphertext-integrity adversary `A`. -/
@[expose]
def integrityToKEMDistinguisher [DecidableEq C] (kdf : SS → K) (D : Cipher K M C)
    (A : TwoStage PK M (CT × C) C σ) (ch : KEM.Challenge PK CT SS) : ProbComp Bool := do
  let (m, state) ← A.choose ch.pk
  let ctD ← D.encrypt (kdf ch.key) m
  let ctD' ← A.guess state (ch.ct, ctD)
  return decide (ctD' ≠ ctD) && (D.decrypt (kdf ch.key) ctD').isSome

/-- One-time symmetric ciphertext-integrity adversary built from a session-bound hybrid
integrity adversary `A`. -/
@[expose]
def integrityToCipherAdversary (E : KEM PK SK CT SS) (A : TwoStage PK M (CT × C) C σ) :
    TwoStage Unit M C C (CT × σ) where
  choose _ := do
    let keys ← E.keyGen
    let (m, state) ← A.choose keys.1
    let encapsulated ← E.encaps keys.1
    return (m, (encapsulated.1, state))
  guess st ctD := A.guess st.2 (st.1, ctD)

private theorem eval_sessionIntegrity_eq_kem_false [DecidableEq C] (E : KEM PK SK CT SS)
    (kdf : SS → K) (sampleSS : ProbComp SS) (D : Cipher K M C) (hE : E.Correct)
    (A : TwoStage PK M (CT × C) C σ) :
    ProbComp.eval (sessionIntegrityExperiment E kdf D A) =
      ProbComp.eval (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) false) := by
  simp only [sessionIntegrityExperiment, KEM.cpaExperiment, integrityToKEMDistinguisher,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun encapsulated henc => ?_
  refine congrArg (ProbComp.eval (A.choose keys.1)).bind (funext fun ms => ?_)
  refine congrArg (ProbComp.eval (D.encrypt (kdf encapsulated.2) ms.1)).bind (funext fun ctD => ?_)
  refine congrArg (ProbComp.eval (A.guess ms.2 (encapsulated.1, ctD))).bind (funext fun ctD' => ?_)
  simp only [hybridE2EE_decrypt, hE keys hkeys encapsulated henc, Option.map_some, Option.bind_some]

private theorem eval_kem_true_eq_cipherOneTimeIntegrity [DecidableEq C] (E : KEM PK SK CT SS)
    (kdf : SS → K) (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (A : TwoStage PK M (CT × C) C σ) :
    ProbComp.eval (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) true) =
      ProbComp.eval (cipherOneTimeIntegrityExperiment D sampleKey
        (integrityToCipherAdversary E A)) := by
  simp only [KEM.cpaExperiment, integrityToKEMDistinguisher, cipherOneTimeIntegrityExperiment,
    integrityToCipherAdversary, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    PMF.bind_bind]
  rw [← hlaw]
  simp only [PMF.bind_map, Function.comp_def]
  pmf_swap

/-- **Session-Bound Hybrid Ciphertext Integrity (§1, §3.1 items iv–vi)**: for any correct KEM `E`,
key-distribution-preserving KDF `kdf`, and symmetric cipher `D`, an active relay server cannot
tamper with the DEM ciphertext component `ctD' ≠ ctD` of an honest hybrid ciphertext `(ctK, ctD)`
except with probability at most the KEM distinguishing advantage plus the DEM's one-time
ciphertext-integrity forging probability. -/
theorem sessionIntegrity_succProbability_le [DecidableEq C] (E : KEM PK SK CT SS) (kdf : SS → K)
    (sampleSS : ProbComp SS) (sampleKey : ProbComp K)
    (hlaw : (ProbComp.eval sampleSS).map kdf = ProbComp.eval sampleKey)
    (D : Cipher K M C) (hE : E.Correct) (A : TwoStage PK M (CT × C) C σ) :
    Experiment.succProbability (sessionIntegrityExperiment E kdf D A) ≤
      Experiment.advantage
          (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) false)
          (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) true) +
        Experiment.succProbability
          (cipherOneTimeIntegrityExperiment D sampleKey (integrityToCipherAdversary E A)) := by
  rw [Experiment.succProbability, Experiment.succProbability, Experiment.advantage,
    eval_sessionIntegrity_eq_kem_false E kdf sampleSS D hE A,
    ← eval_kem_true_eq_cipherOneTimeIntegrity E kdf sampleSS sampleKey hlaw D A,
    ← Game.advantage_pure_false
      (ProbComp.eval (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) false)),
    ← Game.advantage_pure_false
      (ProbComp.eval (E.cpaExperiment sampleSS (integrityToKEMDistinguisher kdf D A) true))]
  exact Game.advantage_triangle _ _ _

end SessionIntegrity

/-! ### Sender-Authentication Boundary Without Digital Signatures (§1 vs. §5) -/

section SenderAuthenticationBoundary

variable {PK SK CT SS K M C : Type}

/-- **Key-Substitution Forgery Without Digital Signatures (§1 caveat, clarifying §5)**: because
the recipient's public key `pk` is known to the relay server and the hybrid E2EE protocol omits
digital signatures (§1, "sender verification requires digital signatures, which we defer to future
work"), an active relay server can encapsulate a fresh shared secret under `pk` and encrypt any
chosen message `forgedMsg`, producing a ciphertext that the recipient decrypts to `some forgedMsg`
with probability `1`. -/
theorem activeRelay_keySubstitution_forgery [DecidableEq M] (E : KEM PK SK CT SS) (kdf : SS → K)
    (D : Cipher K M C) (hE : E.Correct) (hD : D.Correct) (forgedMsg : M) :
    ProbComp.eval (do
      let keys ← E.keyGen
      let forgedCt ← (hybridE2EE E kdf D).encrypt keys.1 forgedMsg
      return decide ((hybridE2EE E kdf D).decrypt keys.2 forgedCt = some forgedMsg)) =
      PMF.pure true := by
  have hcorr := hybridE2EE_correct kdf hE hD
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [← PMF.bind_const (ProbComp.eval E.keyGen) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [← PMF.bind_const (ProbComp.eval ((hybridE2EE E kdf D).encrypt keys.1 forgedMsg))
    (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  simp only [hcorr keys hkeys forgedMsg ct hct, decide_true]

/-- **Word-Level Key-Substitution Forgery Without Digital Signatures**: an active relay knowing
only `pk` can produce a valid ciphertext for any `n`-bit `forgedMsg` that decrypts to
`some forgedMsg` with probability `1`. -/
theorem activeRelay_word_keySubstitution_forgery (E : SymmetricCipher)
    {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {n : ℕ} {forgedMsg : List Bool} (hmsg : forgedMsg.length = n)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hsupport : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support,
        F n kc.1 ∈ (ProbComp.eval (E.keyGen n)).support) :
    ProbComp.eval (do
      let keys ← keyGen n
      let forgedCt ← e2eeEncrypt F encaps E n keys.1 forgedMsg
      return decide (e2eeDecrypt F decaps E n keys.2 forgedCt = some forgedMsg)) =
      PMF.pure true := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [← PMF.bind_const (ProbComp.eval (e2eeEncrypt F encaps E n keys.1 forgedMsg))
    (PMF.pure true)]
  refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  simp only [e2eeDecrypt_e2eeEncrypt E (hcorrect keys hkeys) (hsupport keys hkeys) hmsg hct,
    decide_true]

end SenderAuthenticationBoundary

end Papers.arxiv_2601_14926
