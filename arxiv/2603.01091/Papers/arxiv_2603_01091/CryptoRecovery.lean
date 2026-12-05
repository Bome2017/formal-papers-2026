module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, Carlos García Rubio, Celeste Campo, Daniel Díaz Sánchez, "On the Practical
   Feasibility of Harvest-Now, Decrypt-Later Attacks", arXiv:2603.01091,
   https://arxiv.org/abs/2603.01091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_01091.Defs

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Probability.Entropy.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptographic Recovery Scope, Key Schedules, and Ciphertext Incompressibility

This module formalizes the threat-model and protocol-analysis claims of
Blanco-Romero, Almenares Mendoza, García Rubio, Campo, and Díaz Sánchez,
*On the Practical Feasibility of Harvest-Now, Decrypt-Later Attacks* (`arXiv:2603.01091`):

- Mosca's migration-urgency inequality (`eq:mosca`, `main.tex:111-115, 352-353`),
- Shannon-entropy lower bounds on lossless compression of near-uniform ciphertexts
  (`sec:per-session-storage`, `main.tex:223`), built on `Cslib.Probability.PMF.entropy`,
- Deterministic and probabilistic recovery of Diffie–Hellman session keys from a
  discrete-logarithm solver (`sec:protocol-analysis`, `main.tex:124, 139, 149, 163, 170`),
  built on `Cslib.Crypto.PrimeOrderGroupFamily.dhKeyExchange` and `Cslib.Crypto.dlToCDH`,
- Structural contrast in recovery scope across static RSA key transport (`sec:tls12-hndl`,
  `main.tex:139, 383`), TLS 1.3 deterministic `KeyUpdate` chains (`sec:tls13-hndl`,
  `main.tex:151, 431`), TLS 1.3 pure-PSK / 0-RTT resumption cascades (`appendix:tls13-resumption`,
  `appendix:tls13-0rtt`, `main.tex:506-520`), and SSH / PSK-DHE independent fresh-DH rekeying
  (`sec:ssh-hndl`, `sec:mit-rekey`, `main.tex:172, 431`).
-/

public section

namespace Papers.arxiv_2603_01091

open Cslib Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ## Section 3: Mosca's Inequality (`eq:mosca`) -/

/-- Mosca's urgency inequality is monotone in shelf-life `x` and migration time `y`, and antitone
in time-to-quantum `z` (`eq:mosca`, `main.tex:111-115`). -/
theorem moscaUrgent_mono {x₁ x₂ y₁ y₂ z₁ z₂ : ℝ} (h : moscaUrgent x₁ y₁ z₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₂ ≤ z₁) :
    moscaUrgent x₂ y₂ z₂ := by
  rw [moscaUrgent_iff] at h ⊢
  linarith

/-- Whenever remaining migration gap `z - y` is at most 15 years, data requiring more than
15 years of confidentiality (such as healthcare `25`–`50` years or classified `> 25` years)
strictly satisfies Mosca's inequality (`main.tex:352-353`). -/
theorem moscaUrgent_of_longLived_data {x y z : ℝ} (hx : 25 ≤ x) (hgap : z - y ≤ 15) :
    moscaUrgent x y z := by
  rw [moscaUrgent_iff_gt_sub]
  linarith

/-! ## Section 5.1: Ciphertext Incompressibility via Shannon Entropy (`main.tex:223`) -/

/-- **Shannon entropy incompressibility bound (`main.tex:223`).**
If an `n`-bit ciphertext distribution `p` lies within statistical distance `ε` of the uniform
distribution on `BitString n`, then every lossless compressor `compress : BitString n → BitString m`
that is injective on `p.support` must emit at least `(n - 1)(1 - 2ε)` bits. -/
theorem ciphertext_lossless_compression_lower_bound {n m : ℕ} (hn : 1 ≤ n)
    (p : PMF (BitString n)) {ε : ℝ}
    (hdist : dist p (PMF.uniformOfFintype (BitString n)) ≤ ε)
    (compress : BitString n → BitString m) (hinj : Set.InjOn compress p.support) :
    ((n : ℝ) - 1) * (1 - 2 * ε) ≤ (m : ℝ) := by
  have h1 : ((n : ℝ) - 1) * (1 - 2 * ε) ≤
      ((n : ℝ) - 1) * (1 - 2 * dist p (PMF.uniformOfFintype (BitString n))) := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) hn1
  have h2 : ((n : ℝ) - 1) * (1 - 2 * dist p (PMF.uniformOfFintype (BitString n))) ≤
      PMF.entropy p :=
    PMF.entropy_ge_of_dist_uniform hn p
  have h3 : PMF.entropy p = PMF.entropy (p.map compress) :=
    (PMF.entropy_map_of_injOn p hinj).symm
  have h4 : PMF.entropy (p.map compress) ≤ Real.logb 2 (Fintype.card (BitString m)) :=
    PMF.entropy_le_log_card (p.map compress)
  have hcard : Real.logb 2 (Fintype.card (BitString m)) = (m : ℝ) := by
    have hcard_eq : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by
      rw [BitString.card]
      norm_cast
    rw [hcard_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  linarith

/-- **Near-uniform ciphertext incompressibility (`main.tex:223`).**
If `p : PMF (BitString n)` satisfies `SD(p, U_n) ≤ 1 / n²`, every lossless compressor on
`p.support` requires at least `n - 2` output bits. -/
theorem ciphertext_lossless_compression_ge_sub_two {n m : ℕ}
    (p : PMF (BitString n))
    (hdist : dist p (PMF.uniformOfFintype (BitString n)) ≤ 1 / (n : ℝ) ^ 2)
    (compress : BitString n → BitString m) (hinj : Set.InjOn compress p.support) :
    (n : ℝ) - 2 ≤ (m : ℝ) := by
  have h1 : (n : ℝ) - 2 ≤ PMF.entropy p := PMF.entropy_ge_of_dist_uniform_le p hdist
  have h2 : PMF.entropy p = PMF.entropy (p.map compress) :=
    (PMF.entropy_map_of_injOn p hinj).symm
  have h3 : PMF.entropy (p.map compress) ≤ Real.logb 2 (Fintype.card (BitString m)) :=
    PMF.entropy_le_log_card (p.map compress)
  have hcard : Real.logb 2 (Fintype.card (BitString m)) = (m : ℝ) := by
    have hcard_eq : (Fintype.card (BitString m) : ℝ) = (2 : ℝ) ^ m := by
      rw [BitString.card]
      norm_cast
    rw [hcard_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  linarith

/-- **Exact uniform ciphertext incompressibility (`main.tex:223`).**
No injective compressor can compress a uniformly random `n`-bit ciphertext below `n` bits. -/
theorem uniform_ciphertext_incompressible {n m : ℕ}
    (compress : BitString n → BitString m) (hinj : Function.Injective compress) :
    n ≤ m := by
  have hcard := Fintype.card_le_of_injective compress hinj
  rw [BitString.card, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-- Byte-level corollary of uniform ciphertext incompressibility: compressing `B` uniform
ciphertext bytes losslessly requires at least `B` output bytes (`main.tex:223`). -/
theorem uniform_ciphertext_bytes_incompressible {B B' : ℕ}
    (compress : BitString (8 * B) → BitString (8 * B'))
    (hinj : Function.Injective compress) :
    B ≤ B' := by
  have h := uniform_ciphertext_incompressible compress hinj
  omega

/-! ## Section 4: Quantum DL Recovery Against Ephemeral Diffie–Hellman -/

/-- **Deterministic DH key recovery from a discrete-logarithm oracle (`main.tex:124, 149, 163,
170`).** For every honest Diffie–Hellman execution in a `PrimeOrderGroupFamily` `F`, a discrete-log
solver `solveDL` (modelling Shor's algorithm on a CRQC) reconstructs both parties' shared key from
the recorded public transcript `(aliceShare, bobShare)` alone. -/
theorem dh_sharedSecret_recovered_by_dlOracle (F : PrimeOrderGroupFamily) (d : F.Desc)
    (solveDL : F.Carrier d → ZMod (F.order d))
    (hDL : ∀ a : ZMod (F.order d), solveDL (a • F.generator d) = a)
    {outcome : KeyExchange.Outcome F.DHTranscript F.DHKey}
    (hmem : outcome ∈ (F.dhExecution d).support) :
    ∃ hEq : outcome.transcript.groupParameters = d,
      solveDL (hEq ▸ outcome.transcript.aliceShare) • (hEq ▸ outcome.transcript.bobShare) =
        (hEq ▸ outcome.aliceKey) ∧ outcome.aliceKey = outcome.bobKey := by
  rcases F.mem_support_dhExecution hmem with ⟨x, y, rfl⟩
  refine ⟨rfl, ?_, rfl⟩
  simp only [hDL, smul_smul]

/-- **Protocol-level DH HN-DL recovery (`main.tex:139, 149, 163, 170`).**
Applied to `F.dhKeyExchange setup` at security parameter `n`: if a CRQC provides a discrete-log
oracle for every group description `d`, every transcript in the support of `dhKeyExchange` yields
its exact shared key deterministically. -/
theorem dhKeyExchange_recovered_by_dlOracle (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (solveDL : ∀ d : F.Desc, F.Carrier d → ZMod (F.order d))
    (hDL : ∀ d (a : ZMod (F.order d)), solveDL d (a • F.generator d) = a)
    {n : ℕ} {outcome : KeyExchange.Outcome F.DHTranscript F.DHKey}
    (hmem : outcome ∈ ((F.dhKeyExchange setup).execute n).support) :
    solveDL outcome.transcript.groupParameters outcome.transcript.aliceShare •
        outcome.transcript.bobShare = outcome.aliceKey ∧
      outcome.aliceKey = outcome.bobKey := by
  have hcorr : outcome.aliceKey = outcome.bobKey := F.dhKeyExchange_correct setup n outcome hmem
  rcases (PMF.mem_support_bind_iff _ _ _).mp hmem with ⟨d, _, hd⟩
  rcases F.mem_support_dhExecution hd with ⟨x, y, rfl⟩
  refine ⟨?_, rfl⟩
  simp only [hDL, smul_smul]

/-- **Probabilistic DL-to-CDH recovery reduction (`main.tex:124, 139`).**
Direct wrapper around `Cslib.Crypto.dlAdvantage_le_cdhAdvantage_dlToCDH`: any probabilistic
discrete-logarithm solver `A` breaks computational Diffie–Hellman via `Cslib.Crypto.dlToCDH A` with
at least the same success probability. -/
theorem dl_to_cdh_advantage_bound {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (A : G → ProbComp (ZMod q)) :
    dlAdvantage q g A ≤ cdhAdvantage q g (dlToCDH A) :=
  dlAdvantage_le_cdhAdvantage_dlToCDH q g A

/-! ## Section 4.2 & 6.2: Static Key Transport vs. Forward Secrecy -/

/-- **Single-key collapse of static key transport (`sec:tls12-hndl`, `main.tex:139, 286, 383`).**
Compromising the single long-term private key `sk` deterministically recovers the session keys of
all `k` recorded sessions simultaneously, regardless of `k`. -/
theorem staticKeyTransport_single_key_breaks_all_sessions
    {PK SK PMS Cipher Transcript SessionKey : Type*}
    (S : StaticKeyTransport PK SK PMS Cipher Transcript SessionKey) {k : ℕ}
    (pms : Fin k → PMS) (tr : Fin k → Transcript) :
    ∀ j : Fin k,
      S.deriveKey (S.decap S.sk (S.encap S.pk (pms j))) (tr j) =
        S.deriveKey (pms j) (tr j) := by
  intro j
  rw [S.decap_encap]

/-! ## Section 4.3, 6.3 & Appendix A: KeyUpdate, PSK Cascade, and Fresh-DH Isolation -/

/-- **TLS 1.3 `KeyUpdate` deterministic compromise (`main.tex:151, 431`).**
Once a single discrete-logarithm recovery obtains the initial ephemeral shared secret `Z` from the
handshake transcript, every subsequent `KeyUpdate` epoch `m : ℕ` is deterministically compromised
with `E = 1` key recovery. -/
theorem keyUpdate_chain_determined_by_initial_dl
    {Transcript Secret : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (solveDL : F.Carrier d → ZMod (F.order d))
    (hDL : ∀ a : ZMod (F.order d), solveDL (a • F.generator d) = a)
    (initSecret : F.Carrier d → Transcript → Secret)
    (step : Secret → Secret) (tr : Transcript)
    {outcome : KeyExchange.Outcome F.DHTranscript F.DHKey}
    (hmem : outcome ∈ (F.dhExecution d).support) (m : ℕ) :
    ∃ hEq : outcome.transcript.groupParameters = d,
      keyUpdateEpoch step
          (initSecret
            (solveDL (hEq ▸ outcome.transcript.aliceShare) •
              (hEq ▸ outcome.transcript.bobShare)) tr) m =
        keyUpdateEpoch step (initSecret (hEq ▸ outcome.aliceKey) tr) m := by
  rcases dh_sharedSecret_recovered_by_dlOracle F d solveDL hDL hmem with ⟨hEq, hkey, _⟩
  exact ⟨hEq, by rw [hkey]⟩

/-- **Entropy ceiling of deterministic `KeyUpdate` chains (`main.tex:151, 431`).**
No matter how many `KeyUpdate` epochs `m` occur, the joint Shannon entropy of the `m`-epoch secret
tuple never exceeds the entropy of the single initial secret distribution `μ`. -/
theorem keyUpdate_chain_entropy_le_single_epoch {Secret : Type*} [Finite Secret]
    (μ : PMF Secret) (step : Secret → Secret) (m : ℕ) :
    PMF.entropy (μ.map fun s₀ (j : Fin m) ↦ keyUpdateEpoch step s₀ j.1) ≤
      PMF.entropy μ :=
  PMF.entropy_map_le μ (fun s₀ (j : Fin m) ↦ keyUpdateEpoch step s₀ j.1)

/-- **Zero residual uncertainty after breaking epoch 0 of a `KeyUpdate` chain (`main.tex:151,
431`).** Conditioned on the initial secret `s₀`, the conditional Shannon entropy of the entire
`m`-epoch `KeyUpdate` chain is identically `0`. -/
theorem keyUpdate_chain_conditionalEntropy_eq_zero {Secret : Type*} [Finite Secret]
    (μ : PMF Secret) (step : Secret → Secret) (m : ℕ) :
    PMF.conditionalEntropy
        (μ.map fun s₀ ↦ (s₀, fun j : Fin m ↦ keyUpdateEpoch step s₀ j.1)) = 0 := by
  let _ := Fintype.ofFinite Secret
  let f : Secret → Fin m → Secret := fun s₀ j ↦ keyUpdateEpoch step s₀ j.1
  have hbind :
      (μ.map fun s₀ ↦ (s₀, f s₀)) =
        μ.bind (fun s₀ ↦ (PMF.pure (f s₀)).map (s₀, ·)) := by
    simp only [PMF.pure_map]
    rfl
  change PMF.conditionalEntropy (μ.map fun s₀ ↦ (s₀, f s₀)) = 0
  rw [hbind, PMF.conditionalEntropy_bind_pair]
  simp only [PMF.entropy_pure, mul_zero, Finset.sum_const_zero]

/-- **TLS 1.3 pure-PSK and 0-RTT cascade compromise (`main.tex:151, 386, 513, 518`).**
Recovering the single originating DH shared secret `Z₀` via a discrete-logarithm oracle
deterministically reconstructs every Resumption Master Secret and every 0-RTT early traffic secret
at arbitrary cascade depth `d : ℕ`. -/
theorem pskCascade_determined_by_originating_dl
    {Transcript Nonce Secret : Type*} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (solveDL : F.Carrier d → ZMod (F.order d))
    (hDL : ∀ a : ZMod (F.order d), solveDL (a • F.generator d) = a)
    (initRMS : F.Carrier d → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (deriveEarly : Secret → Transcript → Secret)
    (tr : ℕ → Transcript) (nonce : ℕ → Nonce)
    {outcome : KeyExchange.Outcome F.DHTranscript F.DHKey}
    (hmem : outcome ∈ (F.dhExecution d).support) :
    ∃ hEq : outcome.transcript.groupParameters = d,
      let Zrec :=
        solveDL (hEq ▸ outcome.transcript.aliceShare) • (hEq ▸ outcome.transcript.bobShare)
      (∀ j, pskCascadeRMS initRMS derivePsk nextRMS Zrec tr nonce j =
        pskCascadeRMS initRMS derivePsk nextRMS (hEq ▸ outcome.aliceKey) tr nonce j) ∧
      (∀ j, pskCascadeEarlySecret initRMS derivePsk nextRMS deriveEarly Zrec tr nonce j =
        pskCascadeEarlySecret initRMS derivePsk nextRMS deriveEarly
          (hEq ▸ outcome.aliceKey) tr nonce j) := by
  rcases dh_sharedSecret_recovered_by_dlOracle F d solveDL hDL hmem with ⟨hEq, hkey, _⟩
  refine ⟨hEq, ?_, ?_⟩
  · intro j
    rw [hkey]
  · intro j
    rw [hkey]

/-- **Entropy ceiling of a pure-PSK cascade (`main.tex:151, 513`).**
The joint Shannon entropy of the first `depth` Resumption Master Secrets in a pure-PSK cascade
is bounded above by the entropy of the single originating shared-secret distribution `μ₀`. -/
theorem pskCascade_entropy_le_single_origin
    {SharedSecret Transcript Nonce Secret : Type*} [Finite SharedSecret] [Finite Secret]
    (μ₀ : PMF SharedSecret)
    (initRMS : SharedSecret → Transcript → Secret)
    (derivePsk : Secret → Nonce → Secret)
    (nextRMS : Secret → Transcript → Secret)
    (tr : ℕ → Transcript) (nonce : ℕ → Nonce) (depth : ℕ) :
    PMF.entropy
        (μ₀.map fun Z₀ (j : Fin depth) ↦
          pskCascadeRMS initRMS derivePsk nextRMS Z₀ tr nonce j.1) ≤
      PMF.entropy μ₀ :=
  PMF.entropy_map_le μ₀ _

/-- **Transcript-hash boundary sensitivity (`appendix:tls13-resumption`, `appendix:tls13-0rtt`,
`main.tex:511, 520`).** Under a collision-free (injective) transcript hash `H`, extending a
transcript prefix by any nonempty message suffix (such as appending `ClientFinished` after
`ServerFinished` for `res master`, or appending the PSK binders list to a truncated `ClientHello`
for the early traffic secret) produces a strictly distinct transcript hash. -/
theorem transcriptHash_boundary_distinct {Msg Digest : Type*}
    (H : List Msg → Digest) (hInj : Function.Injective H)
    (prefixMsgs suffixMsgs : List Msg) (hsuff : suffixMsgs ≠ []) :
    H (prefixMsgs ++ suffixMsgs) ≠ H prefixMsgs := by
  intro heq
  have hlist := hInj heq
  have hlen := congrArg List.length hlist
  simp only [List.length_append] at hlen
  have hpos : 0 < suffixMsgs.length := List.length_pos_of_ne_nil hsuff
  omega

/-- **SSH and TLS 1.3 PSK-DHE independent fresh-DH rekeying entropy scaling (`sec:ssh-hndl`,
`sec:mit-rekey`, `main.tex:172, 431, 513`).** When a session performs `m` independent ephemeral
key exchanges drawn i.i.d. from `μ`, the joint Shannon entropy scales linearly as `m · H(μ)`. -/
theorem freshDh_epochs_joint_entropy {Key : Type*} [Finite Key] (μ : PMF Key) (m : ℕ) :
    PMF.entropy (PMF.iid μ m) = (m : ℝ) * PMF.entropy μ := by
  rw [PMF.iid_eq_pi, PMF.entropy_pi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Forward-secrecy epoch isolation under independent fresh-DH rekeying (`sec:ssh-hndl`,
`sec:mit-rekey`, `main.tex:172, 431`).** Compromising `k` independent ephemeral epochs leaks zero
Shannon entropy about the remaining `r` uncompromised epochs: their conditional entropy remains
`r · H(μ)`. -/
theorem freshDh_uncompromised_conditional_entropy {Key : Type*} [Finite Key]
    (μ : PMF Key) (k r : ℕ) :
    PMF.conditionalEntropy
        ((PMF.iid μ k).bind fun comp ↦ (PMF.iid μ r).map (comp, ·)) =
      (r : ℝ) * PMF.entropy μ := by
  let _ := Fintype.ofFinite Key
  rw [PMF.conditionalEntropy_bind_pair]
  simp only [freshDh_epochs_joint_entropy, ← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- **Strict entropy separation between fresh-DH rekeying and deterministic `KeyUpdate`
(`main.tex:151, 172, 431`).** Over any finite cyclic group of order `q ≥ 2` with uniform ephemeral
keys, `m ≥ 2` independent fresh-DH epochs have strictly greater joint Shannon entropy than an
`m`-epoch deterministic `KeyUpdate` chain from a single initial key. -/
theorem freshDh_entropy_gt_keyUpdate_of_two_le {q m : ℕ} [NeZero q] (hq : 2 ≤ q) (hm : 2 ≤ m)
    (step : ZMod q → ZMod q) :
    PMF.entropy
        ((PMF.uniformOfFintype (ZMod q)).map fun s₀ (j : Fin m) ↦
          keyUpdateEpoch step s₀ j.1) <
      PMF.entropy (PMF.iid (PMF.uniformOfFintype (ZMod q)) m) := by
  have hle := keyUpdate_chain_entropy_le_single_epoch (PMF.uniformOfFintype (ZMod q)) step m
  rw [freshDh_epochs_joint_entropy]
  have hlog_pos : 0 < PMF.entropy (PMF.uniformOfFintype (ZMod q)) := by
    rw [PMF.entropy_uniform, ZMod.card]
    have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    exact Real.logb_pos (by norm_num) hq_real
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  nlinarith

/-- Non-degenerate intended-domain witness instantiating `StaticKeyTransport` (invertible
modular multiplication on `ZMod 7`), Mosca's inequality, deterministic `KeyUpdate`, and
fresh-DH rekeying entropy separation on `ZMod 7`. -/
theorem cryptoRecovery_nonvacuity_witness :
    ∃ S : StaticKeyTransport (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7),
      moscaUrgent 25 10 20 ∧
      PMF.entropy (PMF.iid (PMF.uniformOfFintype (ZMod 7)) 3) =
        3 * Real.logb 2 7 ∧
      (∀ (pms tr : Fin 4 → ZMod 7) (j : Fin 4),
        S.deriveKey (S.decap S.sk (S.encap S.pk (pms j))) (tr j) =
          S.deriveKey (pms j) (tr j)) := by
  let S : StaticKeyTransport (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) :=
    { pk := 3
      sk := 5
      encap := fun k m ↦ k * m
      decap := fun k c ↦ k * c
      decap_encap := fun m ↦ by
        have h15 : (5 : ZMod 7) * 3 = 1 := by decide
        rw [← mul_assoc, h15, one_mul]
      deriveKey := fun m t ↦ m + t }
  refine ⟨S, moscaUrgent_of_longLived_data (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [freshDh_epochs_joint_entropy, PMF.entropy_uniform, ZMod.card]
    norm_num
  · intro pms tr j
    exact staticKeyTransport_single_key_breaks_all_sessions S pms tr j

end Papers.arxiv_2603_01091

end
