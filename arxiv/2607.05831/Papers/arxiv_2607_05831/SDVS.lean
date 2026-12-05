module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05831.DilithiumInstantiation

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong Designated-Verifier Withdrawable Signatures (Section 3.3, Proposition 1)

This module formalizes Section 3.3 of *Withdrawability in Fiat–Shamir with aborts constructions*
(`arXiv:2607.05831`), upgrading the publicly-verifiable withdrawable core of Sections 3.1–3.2 to
a strong designated-verifier withdrawable signature (SDVS) scheme (Algorithms 19–22) via
dual-recipient PKE encryption and a PRG one-time pad, built on `Cslib.Crypto.PKE` and
`Cslib.Crypto.PRG.Generator`.

## Main definitions

* `Papers.arxiv_2607_05831.SDVSSig`, `Papers.arxiv_2607_05831.SDVSConfirmToken`:
  strong designated-verifier signature `σ = (ct_s, ct_v, C)` and confirmation token
  `σ̃ = (σ̄, ρ, K)` (Algorithms 19 and 21).
* `Papers.arxiv_2607_05831.sdvsEncryptCore`, `Papers.arxiv_2607_05831.sdvsWSVerify`,
  `Papers.arxiv_2607_05831.sdvsConfirm`, `Papers.arxiv_2607_05831.sdvsCVerify`:
  Algorithms 19–22 (`alg:sdvs-wsign`, `alg:sdvs-wsverify`, `alg:sdvs-confirm`, `alg:sdvs-cverify`).
* `Papers.arxiv_2607_05831.PkeDecErrorBounded`, `Papers.arxiv_2607_05831.PkePrAdversary`,
  `Papers.arxiv_2607_05831.pkePrAdv`: PKE decryption-failure bound `δ_PKE` and
  ciphertext-pseudorandomness advantage `Adv^{pr}_PKE`.
* `Papers.arxiv_2607_05831.sdvsThirdPartyWithdrawGame`,
  `Papers.arxiv_2607_05831.sdvsCoreWithdrawGame`,
  `Papers.arxiv_2607_05831.sdvsEufCmaIcGame`: SDVS withdrawability and insider-corruption
  unforgeability experiments.

## Main results

* `Papers.arxiv_2607_05831.sdvs_wsVerify_correct`,
  `Papers.arxiv_2607_05831.sdvs_confirm_cVerify_correct`: Proposition 1 (`prop:sdvs`),
  correctness (`≤ 2 δ_PKE + δ_core + δ_Sign`) and Remark `rem:cverify-scope`.
* `Papers.arxiv_2607_05831.sdvs_single_sig_pseudorandom`: Proposition 1, designated
  verification / ciphertext pseudorandomness (`≤ 2 Adv^{pr}_PKE + Adv^{prg}_G`).
* `Papers.arxiv_2607_05831.runWith_memoize_discard_right`: exact lazy-RO invariance when an
  honest random-oracle computation's return value is discarded.
* `Papers.arxiv_2607_05831.sdvs_withdraw_third_party`: Proposition 1, third-party
  withdrawability (`≤ 1/2 + (qW + 1) * (2 ε_pr + ε_prg)` with zero `2^(-α)` term).
* `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_repaired`,
  `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_fresh`: Proposition 1,
  designated-verifier withdrawability holding `sk_v` (repaired lazy-ROM bound with `2^(-α)` term,
  and exact `1/2 + (qW + 1) ε_zk` bound in the fresh-challenge model; see `Counterexample.lean`
  for the concrete `61/120 > 1/2` counterexample when `2^(-α)` is omitted in the honest ROM).
* `Papers.arxiv_2607_05831.sdvs_eufCmaIc_le`: Proposition 1, insider-corruption unforgeability
  (`≤ Adv^{EUF-CMA}_{DS}(B) + qW ε_zk + qW (qHM + qW) / 2^α`).
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Bitwise XOR one-time pad helpers -/

/-- Bitwise XOR on fixed-length bitstrings `Fin L → Bool`. -/
def xorBits {L : ℕ} (x y : Fin L → Bool) : Fin L → Bool :=
  fun i => xor (x i) (y i)

/-- Bitwise XOR is involutive in its second argument: `(x ⊕ y) ⊕ y = x`. -/
@[simp] theorem xorBits_involutive {L : ℕ} (x y : Fin L → Bool) :
    xorBits (xorBits x y) y = x := by
  funext i
  simp only [xorBits]
  cases x i <;> cases y i <;> rfl

/-- Bitwise XOR is commutative. -/
theorem xorBits_comm {L : ℕ} (x y : Fin L → Bool) : xorBits x y = xorBits y x := by
  funext i
  simp only [xorBits]
  cases x i <;> cases y i <;> rfl

/-- Bitwise XOR is involutive in its first argument: `x ⊕ (x ⊕ y) = y`. -/
@[simp] theorem xorBits_left_involutive {L : ℕ} (x y : Fin L → Bool) :
    xorBits x (xorBits x y) = y := by
  rw [xorBits_comm x (xorBits x y), xorBits_comm x y, xorBits_involutive]

/-- Bitwise XOR with a fixed mask is a bijection on `Fin L → Bool`. -/
def xorBitsEquiv {L : ℕ} (x : Fin L → Bool) : (Fin L → Bool) ≃ (Fin L → Bool) where
  toFun y := xorBits x y
  invFun y := xorBits x y
  left_inv y := xorBits_left_involutive x y
  right_inv y := xorBits_left_involutive x y

/-- One-time-pad uniformity: XORing any fixed bitstring `x` with a uniform pad `R` yields the
uniform distribution on `Fin L → Bool`. -/
theorem xorBits_uniform {L : ℕ} (x : Fin L → Bool) :
    (PMF.uniformOfFintype (Fin L → Bool)).map (xorBits x) =
      PMF.uniformOfFintype (Fin L → Bool) := by
  ext y
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_eq_single (xorBits x y)]
  · simp [xorBits_left_involutive, PMF.uniformOfFintype_apply]
  · intro r hr
    have hne : y ≠ xorBits x r := fun h => by
      apply hr
      rw [h, xorBits_left_involutive]
    simp [hne]

/-! ### Bit-string serialization and SDVS types (`alg:sdvs-wsign` .. `alg:sdvs-cverify`) -/

/-- Fixed-length `L`-bit serialization `encode : α → (Fin L → Bool)` with partial decoder
`decode : (Fin L → Bool) → Option α` satisfying round-trip correctness
`decode (encode x) = some x`. Unlike a bijection `α ≃ (Fin L → Bool)`, this faithfully models
byte/bit serialization of lattice signatures (e.g., ML-DSA over prime modulus `q`) whose domain
cardinality need not be a power of `2`. -/
@[ext] structure BitEncoding (α : Type) (L : ℕ) : Type where
  /-- Serialize a value as an `L`-bit vector. -/
  encode : α → (Fin L → Bool)
  /-- Deserialize an `L`-bit vector (`none` on malformed bitstrings). -/
  decode : (Fin L → Bool) → Option α
  /-- Round-trip decoding recovers every encoded value. -/
  decode_encode : ∀ x, decode (encode x) = some x

/-- Any equivalence `α ≃ (Fin L → Bool)` induces a `BitEncoding α L`. -/
def BitEncoding.ofEquiv {α : Type} {L : ℕ} (e : α ≃ (Fin L → Bool)) : BitEncoding α L where
  encode := e
  decode b := some (e.symm b)
  decode_encode x := by simp

/-- Any finite type `α` with `Fintype.card α ≤ 2 ^ L` admits a `BitEncoding α L`. -/
noncomputable def BitEncoding.ofCardLe {α : Type} [Fintype α] {L : ℕ}
    (h : Fintype.card α ≤ 2 ^ L) : BitEncoding α L :=
  let e₁ : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let e₂ : Fin (2 ^ L) ≃ (Fin L → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin L → Bool) = 2 ^ L)).symm
  { encode := fun a => e₂ ⟨(e₁ a).val, Nat.lt_of_lt_of_le (e₁ a).isLt h⟩
    decode := fun bits =>
      let i := e₂.symm bits
      if hi : i.val < Fintype.card α then some (e₁.symm ⟨i.val, hi⟩) else none
    decode_encode := fun a => by
      simp only [Equiv.symm_apply_apply]
      have hi : (e₁ a).val < Fintype.card α := (e₁ a).isLt
      simp [hi] }

/-- Strong designated-verifier withdrawable signature `σ = (ct_s, ct_v, C)`
(Algorithm 19, `alg:sdvs-wsign`). -/
@[ext] structure SDVSSig (CT : Type) (L : ℕ) : Type where
  /-- Encryption of the ephemeral pad key `K` under the signer's key `ek_s`. -/
  ct_s : CT
  /-- Encryption of the ephemeral pad key `K` under the verifier's key `ek_v`. -/
  ct_v : CT
  /-- PRG-masked public core signature `C = enc(ρ) ⊕ G(K)`. -/
  pad : Fin L → Bool

/-- Decidable equality on `SDVSSig CT L`. -/
instance instDecidableEqSDVSSig {CT : Type} {L : ℕ} [DecidableEq CT] :
    DecidableEq (SDVSSig CT L) :=
  fun a b =>
    decidable_of_iff (a.ct_s = b.ct_s ∧ a.ct_v = b.ct_v ∧ a.pad = b.pad) (SDVSSig.ext_iff.symm)

/-- SDVS confirmation token `σ̃ = (σ̄, ρ, K)` (Algorithm 21, `alg:sdvs-confirm`). -/
@[ext] structure SDVSConfirmToken (BaseSig CoreSig : Type) (κ : ℕ) : Type where
  /-- Outer ordinary signature `σ̄ = Sign_{sk_s}(μ ‖ π ‖ σ)`. -/
  baseSig : BaseSig
  /-- Revealed public core signature `ρ`. -/
  coreSig : CoreSig
  /-- Revealed ephemeral pad key `K ∈ {0, 1}^κ`. -/
  key : Fin κ → Bool

/-- Hybrid encryption wrapper of Algorithm 19 lines 695–698: draws `K ← {0, 1}^κ`, encrypts `K`
under both `ek_s` and `ek_v`, and outputs `(ct_s, ct_v, encCore ρ ⊕ G(K))`. -/
noncomputable def sdvsEncryptCore {EK DK CT CoreSig : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK) (ρ : CoreSig) : ProbComp (SDVSSig CT L) := do
  let K ← ProbComp.uniform (Fin κ → Bool)
  let ct_s ← E.encrypt ek_s K
  let ct_v ← E.encrypt ek_v K
  return ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩

/-- Evaluation law of `sdvsEncryptCore`. -/
theorem eval_sdvsEncryptCore {EK DK CT CoreSig : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK) (ρ : CoreSig) :
    ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ) =
      (PMF.uniformOfFintype (Fin κ → Bool)).bind fun K =>
      (ProbComp.eval (E.encrypt ek_s K)).bind fun ct_s =>
      (ProbComp.eval (E.encrypt ek_v K)).map fun ct_v =>
        ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩ := by
  simp [sdvsEncryptCore, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map]

/-- Uniform SDVS ciphertext-and-pad distribution `U_{CT} × U_{CT} × U_{{0,1}^L}` (Hybrid `H₃`). -/
noncomputable def sdvsUniformSig (CT : Type) [Fintype CT] [Nonempty CT] (L : ℕ) :
    PMF (SDVSSig CT L) :=
  (PMF.uniformOfFintype CT).bind fun ct_s =>
  (PMF.uniformOfFintype CT).bind fun ct_v =>
  (PMF.uniformOfFintype (Fin L → Bool)).map fun pad => ⟨ct_s, ct_v, pad⟩

/-- Expansion lemma for `sdvsUniformSig`. -/
theorem sdvsUniformSig_eq (CT : Type) [Fintype CT] [Nonempty CT] (L : ℕ) :
    sdvsUniformSig CT L =
      (PMF.uniformOfFintype CT).bind fun ct_s =>
      (PMF.uniformOfFintype CT).bind fun ct_v =>
      (PMF.uniformOfFintype (Fin L → Bool)).map fun pad => ⟨ct_s, ct_v, pad⟩ := by rfl

/-- Wrapping a core signing transition `coreStep` with Algorithm 19's hybrid encryption layer. -/
noncomputable def sdvsWSignStep {EK DK CT Msg Comm PK CoreSig Digest : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK)
    (coreStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest)))
    (μ : Msg) (cache : List (CoreHashQuery Msg Comm PK × Digest)) :
    PMF (SDVSSig CT L × List (CoreHashQuery Msg Comm PK × Digest)) :=
  (coreStep μ cache).bind fun (ρ, cache') =>
    (ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ)).map fun σ => (σ, cache')

/-- Expansion lemma for `sdvsWSignStep`. -/
theorem sdvsWSignStep_eq {EK DK CT Msg Comm PK CoreSig Digest : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ek_s ek_v : EK)
    (coreStep : Msg → List (CoreHashQuery Msg Comm PK × Digest) →
      PMF (CoreSig × List (CoreHashQuery Msg Comm PK × Digest)))
    (μ : Msg) (cache : List (CoreHashQuery Msg Comm PK × Digest)) :
    sdvsWSignStep E G encCore ek_s ek_v coreStep μ cache =
      (coreStep μ cache).bind fun (ρ, cache') =>
        (ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ)).map fun σ => (σ, cache') := by
  rfl

/-- Algorithm 21 (`alg:sdvs-wsverify`): designated verification `WSVerify(μ, sk_v, pk_s, σ)`.
Decrypts `ct_v` using `dk_v`, unmasks `ρ = C ⊕ G(K)`, and invokes `WSVerify^{pub}`. -/
def sdvsWSVerify
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (μ : Msg) (sk_v : FullSK SigPK SigSK EK DK) (pk_s : FullPK SigPK EK)
    (σ : SDVSSig CT L) :
    OracleComp (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) Bool :=
  match E.decrypt sk_v.dk σ.ct_v with
  | none => pure false
  | some K =>
    match encCore.decode (xorBits σ.pad (G K)) with
    | none => pure false
    | some ρ => S.wsVerifyPub μ (pk_s, sk_v.pk) ρ

/-- When decryption of `σ.ct_v` fails, `sdvsWSVerify` returns `pure false`. -/
theorem sdvsWSVerify_of_none
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (μ : Msg) (sk_v : FullSK SigPK SigSK EK DK) (pk_s : FullPK SigPK EK)
    (σ : SDVSSig CT L) (hdec : E.decrypt sk_v.dk σ.ct_v = none) :
    sdvsWSVerify S E G encCore μ sk_v pk_s σ = pure false := by
  simp [sdvsWSVerify, hdec]

/-- When decryption recovers `K` and decoding recovers `ρ`, `sdvsWSVerify` delegates to
`S.wsVerifyPub μ (pk_s, sk_v.pk) ρ`. -/
theorem sdvsWSVerify_of_some
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (μ : Msg) (sk_v : FullSK SigPK SigSK EK DK) (pk_s : FullPK SigPK EK)
    (σ : SDVSSig CT L) {K : Fin κ → Bool} {ρ : CoreSig}
    (hdec : E.decrypt sk_v.dk σ.ct_v = some K)
    (hcode : encCore.decode (xorBits σ.pad (G K)) = some ρ) :
    sdvsWSVerify S E G encCore μ sk_v pk_s σ = S.wsVerifyPub μ (pk_s, sk_v.pk) ρ := by
  simp [sdvsWSVerify, hdec, hcode]

/-- Algorithm 21 (`alg:sdvs-confirm`): stateless confirmation `Confirm(μ, sk_s, π, σ)`.
Recovers `(ρ, K)` via `dk_s` and emits `(Sign_{sk_s}(μ ‖ π ‖ σ), ρ, K)`. -/
noncomputable def sdvsConfirm
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (sk_s : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (σ : SDVSSig CT L) :
    ProbOracleComp (fun _ : QDS => RDS) (Option (SDVSConfirmToken BaseSig CoreSig κ)) :=
  match E.decrypt sk_s.dk σ.ct_s with
  | none => pure none
  | some K =>
    match encCore.decode (xorBits σ.pad (G K)) with
    | none => pure none
    | some ρ => do
        let σbar ← S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ π σ)
        return some ⟨σbar, ρ, K⟩

/-- When `E.decrypt sk_s.dk σ.ct_s = some K` and `encCore.decode (xorBits σ.pad (G K)) = some ρ`,
`sdvsConfirm` signs `encodeOuterConfirm μ π σ` and pairs the signature with `(ρ, K)`. -/
theorem sdvsConfirm_of_some
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (sk_s : FullSK SigPK SigSK EK DK)
    (π : FullPK SigPK EK × FullPK SigPK EK) (σ : SDVSSig CT L) {K : Fin κ → Bool} {ρ : CoreSig}
    (hdec : E.decrypt sk_s.dk σ.ct_s = some K)
    (hcore : encCore.decode (xorBits σ.pad (G K)) = some ρ) :
    sdvsConfirm S E G encCore encodeOuterConfirm μ sk_s π σ = do
      let σbar ← S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ π σ)
      return some ⟨σbar, ρ, K⟩ := by
  simp [sdvsConfirm, hdec, hcore]

/-- Algorithm 22 (`alg:sdvs-cverify`): public confirmation verification
`CVerify(μ, π, σ, σ̃)`: checks `C = encCore(ρ) ⊕ G(K)`, `WSVerify^{pub}(μ, π, ρ) = 1`, and
`Verify_{pk_s}(μ ‖ π ‖ σ, σ̄) = 1`. -/
noncomputable def sdvsCVerify
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (π : FullPK SigPK EK × FullPK SigPK EK)
    (σ : SDVSSig CT L) (σtilde : Option (SDVSConfirmToken BaseSig CoreSig κ)) :
    OracleComp
      ((fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) ⊕ₒ (fun _ : QDS => RDS))
      Bool :=
  match σtilde with
  | none => pure false
  | some tok => do
      let bPad : Bool := decide (σ.pad = xorBits (encCore.encode tok.coreSig) (G tok.key))
      let bW ← OracleComp.interpret (fun q => OracleComp.query (Sum.inl q))
        (S.wsVerifyPub μ π tok.coreSig)
      let bD ← OracleComp.interpret (fun q => OracleComp.query (Sum.inr q))
        (S.baseSig.verify π.1.sigPK (encodeOuterConfirm μ π σ) tok.baseSig)
      return bPad && bW && bD

/-- `sdvsCVerify` rejects `none`. -/
@[simp] theorem sdvsCVerify_none
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (π : FullPK SigPK EK × FullPK SigPK EK) (σ : SDVSSig CT L) :
    sdvsCVerify S G encCore encodeOuterConfirm μ π σ none = pure false := by rfl

/-- Evaluation of `sdvsCVerify` on `some tok`. -/
theorem sdvsCVerify_some
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (π : FullPK SigPK EK × FullPK SigPK EK) (σ : SDVSSig CT L)
    (tok : SDVSConfirmToken BaseSig CoreSig κ) :
    sdvsCVerify S G encCore encodeOuterConfirm μ π σ (some tok) = do
      let bPad : Bool := decide (σ.pad = xorBits (encCore.encode tok.coreSig) (G tok.key))
      let bW ← OracleComp.interpret (fun q => OracleComp.query (Sum.inl q))
        (S.wsVerifyPub μ π tok.coreSig)
      let bD ← OracleComp.interpret (fun q => OracleComp.query (Sum.inr q))
        (S.baseSig.verify π.1.sigPK (encodeOuterConfirm μ π σ) tok.baseSig)
      return bPad && bW && bD := by rfl

/-! ### PKE decryption error and ciphertext pseudorandomness (`Adv^{pr}_PKE`) -/

/-- Decryption-failure probability bound `δ_PKE` for a public-key encryption scheme `E`
(Proposition 1 proof, L749 & L755). -/
def PkeDecErrorBounded {EK DK M CT : Type} (E : PKE EK DK M CT) (δ : ℝ≥0) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m : M,
    (ProbComp.eval (E.encrypt keys.1 m)).toOuterMeasure { ct | E.decrypt keys.2 ct ≠ some m } ≤ δ

/-- A perfectly correct `PKE` (`PKE.Correct E`) has decryption-failure bound `0`. -/
theorem pke_correct_decError_zero {EK DK M CT : Type} {E : PKE EK DK M CT} (h : E.Correct) :
    PkeDecErrorBounded E 0 := by
  intro keys hkeys m
  rw [PMF.toOuterMeasure_apply]
  have hzero : (∑' ct, Set.indicator { ct | E.decrypt keys.2 ct ≠ some m }
      (ProbComp.eval (E.encrypt keys.1 m)) ct) = 0 := by
    refine tsum_eq_zero_iff.mpr fun ct => ?_
    by_cases hmem : ct ∈ (ProbComp.eval (E.encrypt keys.1 m)).support
    · have hdec := h keys hkeys m ct hmem
      simp [Set.indicator, hdec]
    · have hp0 : ProbComp.eval (E.encrypt keys.1 m) ct = 0 := by
        simpa [PMF.mem_support_iff] using hmem
      simp [Set.indicator, hp0]
  rw [hzero]
  simp

/-- Two-stage distinguisher for PKE ciphertext pseudorandomness (`Adv^{pr}_PKE`, L749 & L757):
given `ek` (without `dk`), selects a message `m` and state `st`, then distinguishes `Enc(ek, m)`
from a uniform ciphertext `U_{CT}`. -/
structure PkePrAdversary (EK M CT St : Type) : Type where
  /-- Stage 1: given public key `ek`, output challenge message `m` and state `st`. -/
  choose : EK → PMF (M × St)
  /-- Stage 2: given `(st, ct)`, output distinguishing bit. -/
  guess : St → CT → PMF Bool

/-- Real ciphertext-pseudorandomness experiment (`ct ← Enc(ek, m)`). -/
noncomputable def pkePrReal {EK DK M CT St : Type}
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) : PMF Bool :=
  (ProbComp.eval E.keyGen).bind fun (ek, _dk) =>
    (D.choose ek).bind fun (m, st) =>
      (ProbComp.eval (E.encrypt ek m)).bind fun ct =>
        D.guess st ct

/-- Expansion lemma for `pkePrReal`. -/
theorem pkePrReal_eq {EK DK M CT St : Type}
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) :
    pkePrReal E D =
      (ProbComp.eval E.keyGen).bind fun (ek, _dk) =>
        (D.choose ek).bind fun (m, st) =>
          (ProbComp.eval (E.encrypt ek m)).bind fun ct =>
            D.guess st ct := by rfl

/-- Ideal ciphertext-pseudorandomness experiment (`ct ← U_{CT}`). -/
noncomputable def pkePrIdeal {EK DK M CT St : Type} [Fintype CT] [Nonempty CT]
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) : PMF Bool :=
  (ProbComp.eval E.keyGen).bind fun (ek, _dk) =>
    (D.choose ek).bind fun (_m, st) =>
      (PMF.uniformOfFintype CT).bind fun ct =>
        D.guess st ct

/-- Expansion lemma for `pkePrIdeal`. -/
theorem pkePrIdeal_eq {EK DK M CT St : Type} [Fintype CT] [Nonempty CT]
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) :
    pkePrIdeal E D =
      (ProbComp.eval E.keyGen).bind fun (ek, _dk) =>
        (D.choose ek).bind fun (_m, st) =>
          (PMF.uniformOfFintype CT).bind fun ct =>
            D.guess st ct := by rfl

/-- Concrete PKE ciphertext-pseudorandomness advantage `Adv^{pr}_PKE(D)` (L749). -/
noncomputable def pkePrAdv {EK DK M CT St : Type} [Fintype CT] [Nonempty CT]
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) : ℝ :=
  |(pkePrReal E D true).toReal - (pkePrIdeal E D true).toReal|

/-- Expansion lemma for `pkePrAdv`. -/
theorem pkePrAdv_eq {EK DK M CT St : Type} [Fintype CT] [Nonempty CT]
    (E : PKE EK DK M CT) (D : PkePrAdversary EK M CT St) :
    pkePrAdv E D = |(pkePrReal E D true).toReal - (pkePrIdeal E D true).toReal| := by rfl

/-! ### Proposition 1, Part 1: Correctness (`≤ 2 δ_PKE + δ_core + δ_Sign`, L751–755) -/

/-- Combined lazy random-oracle handler for `(H_M, H_DS)` used by `sdvsCVerify`. -/
noncomputable def sdvsDualROHandler
    {Q₁ R₁ Q₂ R₂ : Type} [BEq Q₁] [BEq Q₂]
    (dist₁ : PMF R₁) (dist₂ : PMF R₂) :
    (q : Q₁ ⊕ Q₂) →
    StateT (List (Q₁ × R₁) × List (Q₂ × R₂)) PMF (((fun _ : Q₁ => R₁) ⊕ₒ (fun _ : Q₂ => R₂)) q)
  | .inl q => fun (c1, c2) => (memoize (fun _ => dist₁) q c1).map fun (d, c1') => (d, (c1', c2))
  | .inr q => fun (c1, c2) => (memoize (fun _ => dist₂) q c2).map fun (r, c2') => (r, (c1, c2'))

/-- Equation lemma for `sdvsDualROHandler` on left queries. -/
@[simp] theorem sdvsDualROHandler_inl {Q₁ R₁ Q₂ R₂ : Type} [BEq Q₁] [BEq Q₂]
    (dist₁ : PMF R₁) (dist₂ : PMF R₂) (q : Q₁) (c1 : List (Q₁ × R₁)) (c2 : List (Q₂ × R₂)) :
    sdvsDualROHandler dist₁ dist₂ (.inl q) (c1, c2) =
      (memoize (fun _ => dist₁) q c1).map fun (d, c1') => (d, (c1', c2)) := by rfl

/-- Equation lemma for `sdvsDualROHandler` on right queries. -/
@[simp] theorem sdvsDualROHandler_inr {Q₁ R₁ Q₂ R₂ : Type} [BEq Q₁] [BEq Q₂]
    (dist₁ : PMF R₁) (dist₂ : PMF R₂) (q : Q₂) (c1 : List (Q₁ × R₁)) (c2 : List (Q₂ × R₂)) :
    sdvsDualROHandler dist₁ dist₂ (.inr q) (c1, c2) =
      (memoize (fun _ => dist₂) q c2).map fun (r, c2') => (r, (c1, c2')) := by rfl

/-- Helper: pointwise bound on a `PMF.bind` evaluation. -/
private theorem pmf_bind_apply_le_const {α β : Type} (p : PMF α) (f : α → PMF β)
    (b : β) (c : ℝ≥0∞) (h : ∀ a ∈ p.support, f a b ≤ c) : (p.bind f) b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a b
      ≤ ∑' a, p a * c := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ p.support
        · have h1 := h a ha; gcongr
        · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [hp0]
    _ = (∑' a, p a) * c := ENNReal.tsum_mul_right
    _ = c := by rw [PMF.tsum_coe, one_mul]

/-- Helper: congruence in the continuation of `PMF.bind`. -/
private theorem pmf_bind_congr_right {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a, f a = g a) : p.bind f = p.bind g :=
  congrArg (PMF.bind p) (funext h)

/-- Helper: failure probability of an `Option`/Boolean bind under a PMF event bound. -/
private theorem pmf_bind_apply_false_le_add {α : Type} (p : PMF α) (f : α → PMF Bool)
    (good : α → Prop) (δ₁ δ₂ : ℝ≥0∞)
    (hbad : p.toOuterMeasure { a | ¬good a } ≤ δ₁)
    (hgood : ∀ a ∈ p.support, good a → f a false ≤ δ₂) :
    (p.bind f) false ≤ δ₁ + δ₂ := by
  classical
  rw [PMF.bind_apply]
  have hle : ∑' a, p a * f a false ≤
      ∑' a, (Set.indicator { x | ¬good x } p a + p a * δ₂) := by
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ p.support
    · by_cases hg : good a
      · have h1 : p a * f a false ≤ p a * δ₂ := by have := hgood a ha hg; gcongr
        exact h1.trans le_add_self
      · have h1 : f a false ≤ 1 := PMF.coe_le_one (f a) false
        have h2 : p a * f a false ≤ p a := by simpa using mul_le_mul_right h1 (p a)
        rw [Set.indicator_of_mem hg]
        exact h2.trans le_self_add
    · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hp0]
  calc (∑' a, p a * f a false)
      ≤ ∑' a, (Set.indicator { x | ¬good x } p a + p a * δ₂) := hle
    _ = (∑' a, Set.indicator { x | ¬good x } p a) + ∑' a, p a * δ₂ := tsum_add
    _ = p.toOuterMeasure { x | ¬good x } + (∑' a, p a) * δ₂ := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
    _ = p.toOuterMeasure { x | ¬good x } + δ₂ := by rw [PMF.tsum_coe, one_mul]
    _ ≤ δ₁ + δ₂ := by gcongr

/-- **Proposition 1 (`prop:sdvs`), Correctness of `WSVerify` (L751–755)**:
for honest key pairs `(sk_s, sk_v)` and any core signature `ρ` whose public verification fails
with probability at most `δ_core` under `cacheHM`, encrypting `ρ` via Algorithm 19 and running
Algorithm 20 (`sdvsWSVerify`) fails with probability at most `δ_PKE + δ_core`. -/
theorem sdvs_wsVerify_correct
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    {δ_PKE δ_core : ℝ≥0}
    (hDec : PkeDecErrorBounded E δ_PKE)
    {sk_s sk_v : FullSK SigPK SigSK EK DK}
    (hkv : (sk_v.pk.ek, sk_v.dk) ∈ (ProbComp.eval E.keyGen).support)
    (μ : Msg) (ρ : CoreSig)
    (cacheHM : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))
    (hCore : (((OracleComp.interpret (memoize fun _ => S.distHMLaw)
      (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM).map Prod.fst) false ≤ δ_core) :
    ((ProbComp.eval (sdvsEncryptCore E G encCore sk_s.pk.ek sk_v.pk.ek ρ)).bind fun σ =>
      ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
        (sdvsWSVerify S E G encCore μ sk_v sk_s.pk σ)).run cacheHM).map Prod.fst) false ≤
      (δ_PKE : ℝ≥0∞) + δ_core := by
  unfold sdvsEncryptCore
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.pure_bind]
  refine pmf_bind_apply_le_const (PMF.uniformOfFintype (Fin κ → Bool)) _ _ _ fun K _ => ?_
  refine pmf_bind_apply_le_const (ProbComp.eval (E.encrypt sk_s.pk.ek K)) _ _ _ fun ct_s _ => ?_
  refine pmf_bind_apply_false_le_add (ProbComp.eval (E.encrypt sk_v.pk.ek K)) _
    (fun ct_v => E.decrypt sk_v.dk ct_v = some K) δ_PKE δ_core (hDec _ hkv K) ?_
  intro ct_v _ hdec
  unfold sdvsWSVerify
  simp only [hdec, xorBits_involutive, encCore.decode_encode]
  exact hCore

/-- Helper: combined honest execution of `WSVerify` followed by `Confirm` and `CVerify` for a
given SDVS signature `σ` (used in Proposition 1 correctness, L751–755). -/
noncomputable def sdvsCheckBoth
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    (μ : Msg) (sk_s sk_v : FullSK SigPK SigSK EK DK) (σ : SDVSSig CT L)
    (cacheHM : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))
    (cacheDS : List (QDS × RDS)) : PMF Bool :=
  (((OracleComp.interpret (memoize fun _ => S.distHMLaw)
    (sdvsWSVerify S E G encCore μ sk_v sk_s.pk σ)).run cacheHM).map Prod.fst).bind fun bV =>
  (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
    (sdvsConfirm S E G encCore encodeOuterConfirm μ sk_s (sk_s.pk, sk_v.pk) σ) cacheDS).bind
    fun (σtilde, cacheDS') =>
  ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
    (sdvsCVerify S G encCore encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ σtilde)).run
      (cacheHM, cacheDS')).map fun (bC, _) => bV && bC

/-- **Proposition 1 (`prop:sdvs`), Full Correctness (`WSVerify` and `CVerify`, L751–755 &
Remark `rem:cverify-scope`)**:
for honest key pairs `(sk_s, sk_v)` with PKE decryption failure `≤ δ_PKE`, core verification error
`≤ δ_core`, and base signature `Sign`/`Verify` error `≤ δ_Sign`, an honestly generated SDVS
signature passes both `WSVerify` and `Confirm`/`CVerify` except with probability at most
`2 * δ_PKE + 2 * δ_core + δ_Sign` (reducing to `2 * δ_PKE + δ_Sign` when `δ_core = 0`, as in
no-hint Dilithium). -/
theorem sdvs_confirm_cVerify_correct
    {PP SigPK SigSK EK DK CT Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type} {κ L : ℕ}
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (encodeOuterConfirm : Msg → FullPK SigPK EK × FullPK SigPK EK → SDVSSig CT L → BaseMsg)
    {δ_PKE δ_core δ_Sign : ℝ≥0}
    (hDec : PkeDecErrorBounded E δ_PKE)
    {sk_s sk_v : FullSK SigPK SigSK EK DK}
    (hks : (sk_s.pk.ek, sk_s.dk) ∈ (ProbComp.eval E.keyGen).support)
    (hkv : (sk_v.pk.ek, sk_v.dk) ∈ (ProbComp.eval E.keyGen).support)
    (μ : Msg) (ρ : CoreSig)
    (cacheHM : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest))
    (cacheDS : List (QDS × RDS))
    (hCore : (((OracleComp.interpret (memoize fun _ => S.distHMLaw)
      (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM).map Prod.fst) false ≤ δ_core)
    (hBase : ∀ σ : SDVSSig CT L,
      ((ProbOracleComp.runWith (memoize fun _ => S.distHDS)
        (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS).bind
        fun (σbar, cacheDS') =>
        ((OracleComp.interpret (memoize fun _ => S.distHDS)
          (S.baseSig.verify sk_s.pk.sigPK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar)).run
            cacheDS').map Prod.fst) false ≤ δ_Sign) :
    ((ProbComp.eval (sdvsEncryptCore E G encCore sk_s.pk.ek sk_v.pk.ek ρ)).bind fun σ =>
      sdvsCheckBoth S E G encCore encodeOuterConfirm μ sk_s sk_v σ cacheHM cacheDS) false ≤
      2 * (δ_PKE : ℝ≥0∞) + 2 * (δ_core : ℝ≥0∞) + δ_Sign := by
  unfold sdvsEncryptCore
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.pure_bind]
  refine pmf_bind_apply_le_const (PMF.uniformOfFintype (Fin κ → Bool)) _ _ _ fun K _ => ?_
  have h1 : (2 * (δ_PKE : ℝ≥0∞) + 2 * (δ_core : ℝ≥0∞) + δ_Sign) =
      (δ_PKE : ℝ≥0∞) + ((δ_PKE : ℝ≥0∞) + ((δ_core : ℝ≥0∞) + ((δ_core : ℝ≥0∞) + δ_Sign))) := by
    ring
  rw [h1]
  refine pmf_bind_apply_false_le_add (ProbComp.eval (E.encrypt sk_s.pk.ek K)) _
    (fun ct_s => E.decrypt sk_s.dk ct_s = some K) δ_PKE _ (hDec _ hks K) ?_
  intro ct_s _ hdecS
  refine pmf_bind_apply_false_le_add (ProbComp.eval (E.encrypt sk_v.pk.ek K)) _
    (fun ct_v => E.decrypt sk_v.dk ct_v = some K) δ_PKE _ (hDec _ hkv K) ?_
  intro ct_v _ hdecV
  let σ : SDVSSig CT L := ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩
  unfold sdvsCheckBoth sdvsWSVerify sdvsConfirm
  simp only [hdecV, hdecS, xorBits_involutive, encCore.decode_encode]
  refine pmf_bind_apply_false_le_add
    (((OracleComp.interpret (memoize fun _ => S.distHMLaw)
      (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM).map Prod.fst) _
    (fun bV => bV = true) δ_core _ ?_ ?_
  · rw [PMF.toOuterMeasure_apply, tsum_eq_single false]
    · simpa [Set.indicator] using hCore
    · intro b hb; cases b <;> simp_all [Set.indicator]
  · intro bV _ hbV
    subst hbV
    simp only [Bool.true_and, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind]
    have hsplit : ∀ (σbar : BaseSig) (cacheDS' : List (QDS × RDS)),
        (((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
          (sdvsCVerify S G encCore encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ
            (some ⟨σbar, ρ, K⟩))).run (cacheHM, cacheDS')).map Prod.fst) false ≤
          (δ_core : ℝ≥0∞) +
            (((OracleComp.interpret (memoize fun _ => S.distHDS)
              (S.baseSig.verify sk_s.pk.sigPK
                (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar)).run cacheDS').map Prod.fst)
              false := by
      intro σbar cacheDS'
      unfold sdvsCVerify
      simp only [σ, decide_true, Bool.true_and, OracleComp.interpret_bind, StateT.run_bind,
        OracleComp.interpret_pure, StateT.run_pure, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
      have hstep1 :
          (OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
            (OracleComp.interpret (fun q => OracleComp.query (Sum.inl q))
              (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ))).run (cacheHM, cacheDS') =
          ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
            (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM).map
              fun (bW, cH') => (bW, (cH', cacheDS')) := by
        have hlift : ∀ (prog : OracleComp
            (fun _ : CoreHashQuery Msg Comm (FullPK SigPK EK) => Digest) Bool)
            (cH : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)),
            (OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
              (OracleComp.interpret (fun q => OracleComp.query (Sum.inl q)) prog)).run
                (cH, cacheDS') =
            ((OracleComp.interpret (memoize fun _ => S.distHMLaw) prog).run cH).map
              fun (r, cH') => (r, (cH', cacheDS')) := by
          intro prog
          induction prog using OracleComp.induction with
          | pure a => intro cH; simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
          | query_bind q cont ih =>
            intro cH
            simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, StateT.run_bind]
            dsimp only [StateT.run, sdvsDualROHandler]
            simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
            exact pmf_bind_congr_right _ fun x => ih x.1 x.2
        exact hlift _ cacheHM
      have hstep2 : ∀ (cH' : List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest)),
          ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
            (OracleComp.interpret (fun q => OracleComp.query (Sum.inr q))
              (S.baseSig.verify sk_s.pk.sigPK
                (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar))).run (cH', cacheDS')).map
            Prod.fst =
          ((OracleComp.interpret (memoize fun _ => S.distHDS)
            (S.baseSig.verify sk_s.pk.sigPK
              (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar)).run cacheDS').map Prod.fst := by
        intro cH'
        have hlift : ∀ (prog : OracleComp (fun _ : QDS => RDS) Bool) (cD : List (QDS × RDS)),
            (OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
              (OracleComp.interpret (fun q => OracleComp.query (Sum.inr q)) prog)).run
                (cH', cD) =
            ((OracleComp.interpret (memoize fun _ => S.distHDS) prog).run cD).map
              fun (r, cD') => (r, (cH', cD')) := by
          intro prog
          induction prog using OracleComp.induction with
          | pure a => intro cD; simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure]
          | query_bind q cont ih =>
            intro cD
            simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind,
              OracleComp.interpret_query, StateT.run_bind]
            dsimp only [StateT.run, sdvsDualROHandler]
            simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
            exact pmf_bind_congr_right _ fun x => ih x.1 x.2
        rw [hlift _ cacheDS', PMF.map_comp]
        rfl
      rw [hstep1, PMF.bind_map]
      refine pmf_bind_apply_false_le_add
        ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
          (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM) _
        (fun x => x.1 = true) δ_core _ ?_ ?_
      · rw [PMF.toOuterMeasure_apply]
        have hEq : (∑' x, Set.indicator { y : Bool × _ | ¬y.1 = true }
            ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
              (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM) x) =
          (((OracleComp.interpret (memoize fun _ => S.distHMLaw)
            (S.wsVerifyPub μ (sk_s.pk, sk_v.pk) ρ)).run cacheHM).map Prod.fst) false := by
          rw [PMF.map_apply]
          congr 1 with ⟨b, c⟩
          cases b <;> simp [Set.indicator]
        rw [hEq]
        exact hCore
      · intro x _ hx
        simp only [Function.comp_def, hx, Bool.true_and]
        have hm := hstep2 x.2
        change (((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
            (OracleComp.interpret (fun q => OracleComp.query (Sum.inr q))
              (S.baseSig.verify sk_s.pk.sigPK
                (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar))).run (x.2, cacheDS')).map
            Prod.fst) false ≤ _
        rw [hm]
    calc ((ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS).bind
            fun x => ((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
              (sdvsCVerify S G encCore encodeOuterConfirm μ
              (sk_s.pk, sk_v.pk) σ (some ⟨x.1, ρ, K⟩))).run (cacheHM, x.2)).map Prod.fst) false
        = ∑' x, (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS) x *
            (((OracleComp.interpret (sdvsDualROHandler S.distHMLaw S.distHDS)
              (sdvsCVerify S G encCore encodeOuterConfirm μ
              (sk_s.pk, sk_v.pk) σ (some ⟨x.1, ρ, K⟩))).run (cacheHM, x.2)).map Prod.fst) false :=
          PMF.bind_apply _ _ _
      _ ≤ ∑' x, (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS) x *
            ((δ_core : ℝ≥0∞) +
              (((OracleComp.interpret (memoize fun _ => S.distHDS)
                (S.baseSig.verify sk_s.pk.sigPK
                  (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) x.1)).run x.2).map Prod.fst)
                false) := by
          refine tsum_le_tsum fun x => ?_
          have := hsplit x.1 x.2
          gcongr
      _ = (∑' x, (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS) x *
            (δ_core : ℝ≥0∞)) +
          (∑' x, (ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS) x *
            (((OracleComp.interpret (memoize fun _ => S.distHDS)
              (S.baseSig.verify sk_s.pk.sigPK
                (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) x.1)).run x.2).map Prod.fst)
              false) := by
          simp_rw [mul_add]
          exact tsum_add
      _ = (δ_core : ℝ≥0∞) + ((ProbOracleComp.runWith (memoize fun _ => S.distHDS)
            (S.baseSig.sign sk_s.sigSK (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ)) cacheDS).bind
            fun (σbar, cacheDS') =>
            ((OracleComp.interpret (memoize fun _ => S.distHDS)
              (S.baseSig.verify sk_s.pk.sigPK
                (encodeOuterConfirm μ (sk_s.pk, sk_v.pk) σ) σbar)).run cacheDS').map Prod.fst)
            false := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.bind_apply]
      _ ≤ (δ_core : ℝ≥0∞) + δ_Sign := by have := hBase σ; gcongr

/-! ### Proposition 1, Part 2: Single-signature pseudorandomness (`H₀ → H₁ → H₂ → H₃`, L757) -/

/-- Explicit PKE-PR reduction for Hybrid `H₀ → H₁` (replacing `ct_s` by uniform, L757). -/
noncomputable def sdvsSinglePkeLeftRed {EK DK CT CoreSig : Type} {κ L : ℕ}
    (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ρ : CoreSig) (D : EK → EK → SDVSSig CT L → PMF Bool) :
    PkePrAdversary EK (Fin κ → Bool) CT (EK × EK × (Fin κ → Bool)) where
  choose ek_s :=
    (ProbComp.eval E.keyGen).bind fun (ek_v, _dk_v) =>
      (PMF.uniformOfFintype (Fin κ → Bool)).map fun K => (K, (ek_s, ek_v, K))
  guess st ct_s :=
    (ProbComp.eval (E.encrypt st.2.1 st.2.2)).bind fun ct_v =>
      D st.1 st.2.1 ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G st.2.2)⟩

/-- Explicit PKE-PR reduction for Hybrid `H₁ → H₂` (replacing `ct_v` by uniform, L757). -/
noncomputable def sdvsSinglePkeRightRed {EK DK CT CoreSig : Type} [Fintype CT] [Nonempty CT]
    {κ L : ℕ} (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ρ : CoreSig) (D : EK → EK → SDVSSig CT L → PMF Bool) :
    PkePrAdversary EK (Fin κ → Bool) CT (EK × EK × CT × (Fin κ → Bool)) where
  choose ek_v :=
    (ProbComp.eval E.keyGen).bind fun (ek_s, _dk_s) =>
      (PMF.uniformOfFintype CT).bind fun ct_s =>
        (PMF.uniformOfFintype (Fin κ → Bool)).map fun K => (K, (ek_s, ek_v, ct_s, K))
  guess st ct_v :=
    D st.1 st.2.1 ⟨st.2.2.1, ct_v, xorBits (encCore.encode ρ) (G st.2.2.2)⟩

/-- Explicit PRG distinguisher for Hybrid `H₂ → H₃` (replacing `G(K)` by uniform `R`, L757). -/
noncomputable def sdvsSinglePrgRed {EK DK CT CoreSig : Type} [Fintype CT] [Nonempty CT]
    {κ L : ℕ} (E : PKE EK DK (Fin κ → Bool) CT)
    (encCore : BitEncoding CoreSig L)
    (ρ : CoreSig) (D : EK → EK → SDVSSig CT L → PMF Bool) :
    PRG.Adversary (Fin L → Bool) := fun R =>
  (ProbComp.eval E.keyGen).bind fun (ek_s, _dk_s) =>
  (ProbComp.eval E.keyGen).bind fun (ek_v, _dk_v) =>
  (PMF.uniformOfFintype CT).bind fun ct_s =>
  (PMF.uniformOfFintype CT).bind fun ct_v =>
    D ek_s ek_v ⟨ct_s, ct_v, xorBits (encCore.encode ρ) R⟩

/-- Expansion of `PRG.Generator.realExperiment` as a uniform seed bind. -/
theorem prg_realExperiment_eq {Seed Out : Type} [Fintype Seed] [Nonempty Seed]
    (G : PRG.Generator Seed Out) (D : PRG.Adversary Out) :
    G.realExperiment D = (PMF.uniformOfFintype Seed).bind fun s => D (G s) :=
  PMF.bind_map _ _ _

/-- Expansion of `PRG.Generator.idealExperiment` as a uniform output bind. -/
theorem prg_idealExperiment_eq {Out : Type} [Fintype Out] [Nonempty Out]
    (D : PRG.Adversary Out) :
    PRG.Generator.idealExperiment D = (PMF.uniformOfFintype Out).bind D :=
  rfl

/-- Characterization of `PRG.Generator.advantage`. -/
theorem prg_advantage_eq {Seed Out : Type} [Fintype Seed] [Nonempty Seed]
    [Fintype Out] [Nonempty Out] (G : PRG.Generator Seed Out) (D : PRG.Adversary Out) :
    G.advantage D =
      |(G.realExperiment D true).toReal - (PRG.Generator.idealExperiment D true).toReal| :=
  rfl

/-- **Proposition 1 (`prop:sdvs`), Designated Verification / Pseudorandomness (L737 & L757)**:
to any distinguisher `D` receiving `(ek_s, ek_v, σ)` (without `dk_s` or `dk_v`), an SDVS
signature `σ` encrypting any core signature `ρ` is indistinguishable from a uniform tuple
`sdvsUniformSig CT L` (independent of `ρ`) with distinguishing advantage at most
`Adv^{pr}_PKE(D_s) + Adv^{pr}_PKE(D_v) + Adv^{prg}_G(D_prg)`. -/
theorem sdvs_single_sig_pseudorandom {EK DK CT CoreSig : Type} [Fintype CT] [Nonempty CT]
    {κ L : ℕ} (E : PKE EK DK (Fin κ → Bool) CT)
    (G : PRG.Generator (Fin κ → Bool) (Fin L → Bool))
    (encCore : BitEncoding CoreSig L)
    (ρ : CoreSig) (D : EK → EK → SDVSSig CT L → PMF Bool) :
    let realDist : PMF Bool :=
      (ProbComp.eval E.keyGen).bind fun (ek_s, _) =>
      (ProbComp.eval E.keyGen).bind fun (ek_v, _) =>
      (ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ)).bind fun σ =>
        D ek_s ek_v σ
    let unifDist : PMF Bool :=
      (ProbComp.eval E.keyGen).bind fun (ek_s, _) =>
      (ProbComp.eval E.keyGen).bind fun (ek_v, _) =>
      (sdvsUniformSig CT L).bind fun σ =>
        D ek_s ek_v σ
    |(realDist true).toReal - (unifDist true).toReal| ≤
      pkePrAdv E (sdvsSinglePkeLeftRed E G encCore ρ D) +
      pkePrAdv E (sdvsSinglePkeRightRed E G encCore ρ D) +
      G.advantage (sdvsSinglePrgRed E encCore ρ D) := by
  dsimp only
  have hH0 :
      ((ProbComp.eval E.keyGen).bind fun (ek_s, _) =>
        (ProbComp.eval E.keyGen).bind fun (ek_v, _) =>
        (ProbComp.eval (sdvsEncryptCore E G encCore ek_s ek_v ρ)).bind fun σ =>
          D ek_s ek_v σ) =
      pkePrReal E (sdvsSinglePkeLeftRed E G encCore ρ D) := by
    unfold pkePrReal sdvsSinglePkeLeftRed sdvsEncryptCore
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
      PMF.bind_map, PMF.pure_bind, Function.comp_def]
  have hH1 :
      pkePrIdeal E (sdvsSinglePkeLeftRed E G encCore ρ D) =
      pkePrReal E (sdvsSinglePkeRightRed E G encCore ρ D) := by
    unfold pkePrIdeal pkePrReal sdvsSinglePkeLeftRed sdvsSinglePkeRightRed
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval E.keyGen)]
    refine pmf_bind_congr_right _ fun k_v => pmf_bind_congr_right _ fun k_s => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (PMF.uniformOfFintype CT)]
  have hH2 :
      pkePrIdeal E (sdvsSinglePkeRightRed E G encCore ρ D) =
      G.realExperiment (sdvsSinglePrgRed E encCore ρ D) := by
    rw [prg_realExperiment_eq]
    unfold pkePrIdeal sdvsSinglePkeRightRed sdvsSinglePrgRed
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval E.keyGen)]
    trans ((ProbComp.eval E.keyGen).bind fun k_s =>
      (ProbComp.eval E.keyGen).bind fun k_v =>
      (PMF.uniformOfFintype CT).bind fun ct_s =>
      (PMF.uniformOfFintype CT).bind fun ct_v =>
      (PMF.uniformOfFintype (Fin κ → Bool)).bind fun K =>
        D k_s.1 k_v.1 ⟨ct_s, ct_v, xorBits (encCore.encode ρ) (G K)⟩)
    · refine pmf_bind_congr_right _ fun k_s => pmf_bind_congr_right _ fun k_v =>
        pmf_bind_congr_right _ fun ct_s => ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool)) (PMF.uniformOfFintype CT)]
    · rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
      refine pmf_bind_congr_right _ fun k_s => ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
      refine pmf_bind_congr_right _ fun k_v => ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
      refine pmf_bind_congr_right _ fun ct_s => ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin κ → Bool))]
  have hH3 :
      PRG.Generator.idealExperiment (sdvsSinglePrgRed E encCore ρ D) =
      ((ProbComp.eval E.keyGen).bind fun (ek_s, _) =>
        (ProbComp.eval E.keyGen).bind fun (ek_v, _) =>
        (sdvsUniformSig CT L).bind fun σ => D ek_s ek_v σ) := by
    rw [prg_idealExperiment_eq]
    unfold sdvsSinglePrgRed sdvsUniformSig
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
    refine pmf_bind_congr_right _ fun k_s => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
    refine pmf_bind_congr_right _ fun k_v => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
    refine pmf_bind_congr_right _ fun ct_s => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))]
    refine pmf_bind_congr_right _ fun ct_v => ?_
    have hxor := xorBits_uniform (encCore.encode ρ)
    calc (PMF.uniformOfFintype (Fin L → Bool)).bind (fun R =>
            D k_s.1 k_v.1 ⟨ct_s, ct_v, xorBits (encCore.encode ρ) R⟩)
        = ((PMF.uniformOfFintype (Fin L → Bool)).map (xorBits (encCore.encode ρ))).bind (fun pad =>
            D k_s.1 k_v.1 ⟨ct_s, ct_v, pad⟩) := by
          rw [PMF.bind_map]; rfl
      _ = (PMF.uniformOfFintype (Fin L → Bool)).bind (fun pad =>
            D k_s.1 k_v.1 ⟨ct_s, ct_v, pad⟩) := by rw [hxor]
  rw [hH0, ← hH3, pkePrAdv_eq, pkePrAdv_eq, prg_advantage_eq]
  set p0 := (pkePrReal E (sdvsSinglePkeLeftRed E G encCore ρ D) true).toReal
  set p1 := (pkePrIdeal E (sdvsSinglePkeLeftRed E G encCore ρ D) true).toReal
  set p2 := (pkePrIdeal E (sdvsSinglePkeRightRed E G encCore ρ D) true).toReal
  set p3 := (PRG.Generator.idealExperiment (sdvsSinglePrgRed E encCore ρ D) true).toReal
  have h1' : (pkePrReal E (sdvsSinglePkeRightRed E G encCore ρ D) true).toReal = p1 := by
    rw [← hH1]
  have h2' : (G.realExperiment (sdvsSinglePrgRed E encCore ρ D) true).toReal = p2 := by
    rw [← hH2]
  rw [h1', h2']
  calc |p0 - p3| = |(p0 - p1) + (p1 - p2) + (p2 - p3)| := by ring_nf
    _ ≤ |(p0 - p1) + (p1 - p2)| + |p2 - p3| := abs_add_le _ _
    _ ≤ |p0 - p1| + |p1 - p2| + |p2 - p3| := by linarith [abs_add_le (p0 - p1) (p1 - p2)]

/-! ### Lazy-RO discard invariance (for honest-RO third-party withdrawability) -/

/-- If two lazy-RO caches agree on `List.lookup` everywhere, running any `ProbOracleComp`
against `memoize dist` produces the same return-value marginal. -/
theorem runWith_memoize_lookup_congr {Q R α : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α) :
    ∀ {c₁ c₂ : List (Q × R)}, (∀ q, c₁.lookup q = c₂.lookup q) →
      (ProbOracleComp.runWith (memoize dist) prog c₁).map Prod.fst =
        (ProbOracleComp.runWith (memoize dist) prog c₂).map Prod.fst := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro c₁ c₂ _
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    intro c₁ c₂ hEq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample]
    simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
    exact pmf_bind_congr_right _ fun i => ih i hEq
  | query_bind q cont ih =>
    intro c₁ c₂ hEq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
    simp only [PMF.map_bind]
    cases h1 : c₁.lookup q with
    | some r =>
      have h2 : c₂.lookup q = some r := by rw [← hEq q, h1]
      rw [memoize_of_some _ _ _ _ h1, memoize_of_some _ _ _ _ h2]
      simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]
      exact ih r hEq
    | none =>
      have h2 : c₂.lookup q = none := by rw [← hEq q, h1]
      rw [memoize_of_none _ _ _ h1, memoize_of_none _ _ _ h2]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_congr_right _ fun r => ih r fun q' => ?_
      by_cases hqq' : q' = q
      · subst hqq'; simp [List.lookup]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqq', hEq q']

/-- Pre-sampling an unqueried point `q` into a lazy-RO cache `c` does not change the return-value
marginal of any subsequent `ProbOracleComp` run against `memoize dist`. -/
theorem runWith_memoize_cons_bind {Q R α : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF R) (prog : ProbOracleComp (fun _ : Q => R) α) :
    ∀ (c : List (Q × R)) (q : Q), c.lookup q = none →
      (dist q).bind (fun r =>
        (ProbOracleComp.runWith (memoize dist) prog ((q, r) :: c)).map Prod.fst) =
      (ProbOracleComp.runWith (memoize dist) prog c).map Prod.fst := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    intro c q _
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    intro c q hnone
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm (dist q)]
    exact pmf_bind_congr_right _ fun i => ih i c q hnone
  | query_bind q' cont ih =>
    intro c q hnone
    by_cases hqq' : q' = q
    · subst hqq'
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        PMF.map_bind]
      rw [memoize_of_none _ _ _ hnone]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_congr_right _ fun r => ?_
      have hlook : ((q', r) :: c).lookup q' = some r := by simp [List.lookup]
      rw [memoize_of_some _ _ _ _ hlook, PMF.monad_pure_eq_pure, PMF.pure_bind]
    · have hlook_cons : ∀ r, ((q, r) :: c).lookup q' = c.lookup q' := fun r => by
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqq']
      cases hq' : c.lookup q' with
      | some r' =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        rw [memoize_of_some _ _ _ _ hq', PMF.monad_pure_eq_pure, PMF.pure_bind]
        have hstep : ∀ r, memoize dist q' ((q, r) :: c) = PMF.pure (r', (q, r) :: c) := fun r => by
          rw [memoize_of_some _ _ _ _ (by rw [hlook_cons r, hq']), PMF.monad_pure_eq_pure]
        simp only [hstep, PMF.pure_bind]
        exact ih r' c q hnone
      | none =>
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        rw [memoize_of_none _ _ _ hq']
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
        have hstep : ∀ r, memoize dist q' ((q, r) :: c) =
            (dist q').bind fun r' => PMF.pure (r', (q', r') :: (q, r) :: c) := fun r => by
          rw [memoize_of_none _ _ _ (by rw [hlook_cons r, hq'])]
          simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        simp only [hstep, PMF.bind_bind, PMF.pure_bind]
        rw [PMF.bind_comm (dist q) (dist q')]
        refine pmf_bind_congr_right _ fun r' => ?_
        have hnone' : ((q', r') :: c).lookup q = none := by
          simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqq'), hnone]
        rw [← ih r' ((q', r') :: c) q hnone']
        refine pmf_bind_congr_right _ fun r => ?_
        refine runWith_memoize_lookup_congr dist (cont r') fun x => ?_
        by_cases hx1 : x = q'
        · subst hx1
          simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqq']
        · by_cases hx2 : x = q
          · subst hx2
            simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hqq')]
          · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hx1, beq_eq_false_iff_ne.mpr hx2]

/-- **Lazy-RO discard invariance**: running any terminating honest-RO program `m` and discarding
its result leaves the return-value marginal of any subsequent program `k` identically unchanged. -/
theorem runWith_memoize_discard_right {Q R α β : Type} [BEq Q] [LawfulBEq Q]
    (dist : Q → PMF R) (m : ProbOracleComp (fun _ : Q => R) α)
    (k : ProbOracleComp (fun _ : Q => R) β) :
    ∀ c : List (Q × R),
      ((ProbOracleComp.runWith (memoize dist) m c).bind fun (_, c') =>
        (ProbOracleComp.runWith (memoize dist) k c').map Prod.fst) =
      (ProbOracleComp.runWith (memoize dist) k c).map Prod.fst := by
  induction m using ProbOracleComp.induction with
  | pure a =>
    intro c
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    intro c
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, ih]
    exact PMF.bind_const _ _
  | query_bind q cont ih =>
    intro c
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    have hstep : ∀ x : R × List (Q × R),
        ((ProbOracleComp.runWith (memoize dist) (cont x.1) x.2).bind fun (_, c') =>
          (ProbOracleComp.runWith (memoize dist) k c').map Prod.fst) =
        (ProbOracleComp.runWith (memoize dist) k x.2).map Prod.fst := fun x => ih x.1 x.2
    simp only [hstep]
    cases hq : c.lookup q with
    | some r =>
      rw [memoize_of_some _ _ _ _ hq, PMF.monad_pure_eq_pure, PMF.pure_bind]
    | none =>
      rw [memoize_of_none _ _ _ hq]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      exact runWith_memoize_cons_bind dist k c q hq


end Papers.arxiv_2607_05831
