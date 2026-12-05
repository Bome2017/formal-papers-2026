module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Magarshak, "Safecloud: A
   Distributed, Encrypted Storage Cloud for Streaming", arXiv:2606.09870,
   https://arxiv.org/abs/2606.09870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import Papers.arxiv_2606_09870.KeyHierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Safecloud Convergent Content Addressing, Blind Verifiability, and Position Binding

This module formalizes Section 3.3 (Theorem 4) and the Position-Binding
Remark (`main.tex:359-401`) of Gregory Magarshak, *Safecloud: A Distributed, Encrypted Storage
Cloud for Streaming* (`arXiv:2606.09870`):

- **Content identifier (`CIDv1`, `main.tex:365-368`)**: `chunkCIDBytes` (concrete SHA-256 multihash
  with CIDv1 raw header `0x01 0x55 0x12 0x20`) and `chunkCID` (keyed bit-level CIDv1 for
  `Cslib.Crypto.HashFamily`), together with injectivity (`chunkCID_eq_iff`) and a deterministic
  polynomial-time certificate (`computableInPolyTime_chunkCID`).
- **Keyless Drop verification (`thm:blind`, Part 1, `main.tex:370-381`)**: `dropVerifyCID` and
  `dropVerifyCIDBytes` verify authenticated ciphertext `(c_i, t_i)` against `CID_i` without taking
  any key, IV, or plaintext; `dropVerifyCID_complete` proves completeness and
  `dropVerifyCID_sound_of_hashFamily` proves computational soundness against chunk substitution
  under `Cslib.Crypto.HashFamily`.
- **Plaintext confidentiality of Drop and CID-observer views (`thm:blind`, Part 2,
  `main.tex:373-385`)**:
  - `blind_verifiability_drop_symmetricINDCPAOn` and `blind_verifiability_cid_symmetricINDCPAOn`:
    IND-CPA confidentiality on equal-length plaintexts (`Cslib.Crypto.SymmetricINDCPAOn`) for both
    the Drop holding `(ct, cid)` and any observer holding only `cid`.
  - `blind_verifiability_drop_symmetricCipher` and `blind_verifiability_cid_symmetricCipher`:
    direct specializations for `Cslib.Crypto.SymmetricCipher.INDCPA` requiring no extra ciphertext
    bound hypothesis.
  - `blind_verifiability_drop_nonceCipher` and `blind_verifiability_cid_nonceCipher`: IND-CPA
    confidentiality for deterministic nonce-based ciphers (`Cslib.Crypto.NonceCipher.INDCPA`,
    modeling AES-256-GCM with unique per-chunk nonces) for both the Drop view `(ct, cid)` and
    CID-only observer view `cid`.
- **Position binding via AAD (`main.tex:397-401`)**: `position_binding_swap_rejected` and a
  concrete executable HMAC-SHA256 authenticated cipher witness (`concreteEtMCipher`) proving that
  decryption correctness and AAD position-binding are jointly inhabited on non-degenerate byte
  strings.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### CIDv1 Over Authenticated Ciphertext (`main.tex:365-368`) -/

/-- Canonical CIDv1 raw-codec SHA2-256 multihash header (`0x01`, `0x55`, `0x12`, `0x20`). -/
def cidv1PrefixBytes : List Byte :=
  [⟨0x01, by decide⟩, ⟨0x55, by decide⟩, ⟨0x12, by decide⟩, ⟨0x20, by decide⟩]

/-- Bit-level CIDv1 raw-codec SHA2-256 header (`32` bits). -/
def cidv1PrefixBits : List Bool :=
  bytesToBitsBE cidv1PrefixBytes

/-- Concrete byte-level content identifier (`main.tex:366`):
`CID_i = CIDv1(SHA256(c_i || t_i))`. -/
def chunkCIDBytes (ciphertext tag : List Byte) : List Byte :=
  cidv1PrefixBytes ++ SHA2.sha256Bytes (ciphertext ++ tag)

/-- Keyless byte-level Drop verification (`main.tex:379-381`): recompute `CIDv1(SHA256(c_i || t_i))`
from the stored authenticated ciphertext alone (with no key) and compare to `expectedCID`. -/
def dropVerifyCIDBytes (ciphertext tag expectedCID : List Byte) : Bool :=
  chunkCIDBytes ciphertext tag == expectedCID

/-- Keyed bit-level content identifier over authenticated ciphertext `ctTag` (`main.tex:366`):
`CID_i = CIDv1(H(k, ctTag))`. -/
def chunkCID (H : List Bool → List Bool → List Bool) (hk ctTag : List Bool) : List Bool :=
  cidv1PrefixBits ++ H hk ctTag

/-- Keyless bit-level Drop verification (`main.tex:379-381`): recompute `cidFn ctTag` from the
stored authenticated ciphertext bytes without any decryption key and compare to `expectedCID`. -/
def dropVerifyCID (cidFn : List Bool → List Bool) (ctTag expectedCID : List Bool) : Bool :=
  cidFn ctTag == expectedCID

/-- `chunkCID` is injective in the underlying hash digest: CIDv1 prefixes do not mask hash
inequalities. -/
theorem chunkCID_eq_iff (H : List Bool → List Bool → List Bool) (hk ct₁ ct₂ : List Bool) :
    chunkCID H hk ct₁ = chunkCID H hk ct₂ ↔ H hk ct₁ = H hk ct₂ := by
  unfold chunkCID
  exact ⟨List.append_cancel_left, congrArg (cidv1PrefixBits ++ ·)⟩

/-- Keyless Drop verification accepts iff the recomputed CID equals the expected CID. -/
theorem dropVerifyCID_eq_true_iff (cidFn : List Bool → List Bool) (ctTag expectedCID : List Bool) :
    dropVerifyCID cidFn ctTag expectedCID = true ↔ cidFn ctTag = expectedCID := by
  unfold dropVerifyCID
  exact beq_iff_eq

/-- **Theorem 4, Part 1 (Keyless Drop verification completeness, `main.tex:370-381`)**:
a Drop holding `(c_i, t_i)` verifies its chunk against `CID_i` using no key. -/
theorem dropVerifyCID_complete (cidFn : List Bool → List Bool) (ctTag : List Bool) :
    dropVerifyCID cidFn ctTag (cidFn ctTag) = true := by
  rw [dropVerifyCID_eq_true_iff]

/-- Concrete SHA-256 byte-level completeness of keyless Drop verification. -/
theorem dropVerifyCIDBytes_complete (ciphertext tag : List Byte) :
    dropVerifyCIDBytes ciphertext tag (chunkCIDBytes ciphertext tag) = true := by
  unfold dropVerifyCIDBytes
  exact beq_self_eq_true _

/-- Any false acceptance of distinct authenticated ciphertexts `ctTag' ≠ ctTag` under `chunkCID`
exhibits an explicit collision in the underlying hash function `H hk`. -/
theorem hash_collision_of_dropVerifyCID {H : List Bool → List Bool → List Bool}
    {hk ctTag ctTag' : List Bool}
    (hacc : dropVerifyCID (chunkCID H hk) ctTag' (chunkCID H hk ctTag) = true) :
    H hk ctTag' = H hk ctTag :=
  (chunkCID_eq_iff H hk ctTag' ctTag).mp ((dropVerifyCID_eq_true_iff _ _ _).mp hacc)

/-- Computing `chunkCID H hk ctTag` is computable in plain polynomial time whenever `H` is. -/
theorem computableInPolyTime_chunkCID {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => chunkCID H p.1 p.2)
      (encPair encBits encBits) encBits := by
  unfold chunkCID
  have hconst : ComputableInPolyTime (fun _ : List Bool × List Bool => cidv1PrefixBits)
      (encPair encBits encBits) encBits := ComputableInPolyTime.const cidv1PrefixBits
  exact ComputableInPolyTime.bitsAppend hconst hH

/-- Substitution-detection game for keyless Drop CID verification: sample a hash key `hk`, run the
adversary to produce `(ct₁, ct₂)`, and win if `ct₁ ≠ ct₂` yet `ct₁` verifies against `CID(ct₂)`. -/
noncomputable def cidSubstitutionGame (H : List Bool → List Bool → List Bool)
    (adversary : CollisionFinder) (n : ℕ) : ProbComp Bool := do
  let hk ← BitString.sampleList n
  let pair ← adversary n hk
  return (pair.1 != pair.2) && dropVerifyCID (chunkCID H hk) pair.1 (chunkCID H hk pair.2)

/-- Under `Cslib.Crypto.HashFamily H`, no uniform strict PPT adversary can find distinct
authenticated ciphertexts that pass keyless Drop verification for the same CID except with
negligible probability. -/
theorem dropVerifyCID_sound_of_hashFamily {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (adversary : CollisionFinder)
    (hadversary : IsPPT (encPair encBits encBits) adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (cidSubstitutionGame H adversary n)) := by
  refine negligible_of_le (hH.collisionResistant.negligible adversary hadversary) fun n => ?_
  apply Game.succProbability_mono
  simp only [cidSubstitutionGame, collisionGame, pmf_norm, BitString.eval_sampleList]
  refine PMF.bind_apply_mono_on_support _ _ fun hk _ =>
    PMF.bind_apply_mono_on_support _ _ fun pair _ => ?_
  by_cases hwin :
      ((pair.1 != pair.2) && dropVerifyCID (chunkCID H hk) pair.1 (chunkCID H hk pair.2)) = true
  · obtain ⟨hne, hacc⟩ := Bool.and_eq_true _ _ |>.mp hwin
    have hcol : isCollision H (fun _ _ => true) n hk pair.1 pair.2 = true := by
      rw [isCollision_eq_true_iff]
      exact ⟨rfl, rfl, bne_iff_ne.mp hne, hash_collision_of_dropVerifyCID hacc⟩
    simp [hwin, hcol]
  · simp [Bool.eq_false_iff.mpr hwin]

/-! ### Theorem 4, Part 2: IND-CPA Confidentiality of Drop and CID Views (`thm:blind`) -/

/-- Equal-length plaintext validity predicate (`main.tex:374-375`: *"learns nothing of the
plaintext beyond what the ciphertext length reveals"*). -/
def equalLengthValid (_ : ℕ) (m₀ m₁ : List Bool) : Bool :=
  m₀.length == m₁.length

/-- Testing `equalLengthValid` is computable in plain polynomial time. -/
theorem computableInPolyTime_equalLengthValid :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => equalLengthValid p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  unfold equalLengthValid
  polytime

/-- Stateless handler forwarding valid symmetric-CPA encryption queries to the underlying cipher
oracle and applying a deterministic post-processing function `post n` (e.g., `ct ↦ (ct, cid(ct))`
for the Drop view, or `ct ↦ cid(ct)` for the CID-only observer view). -/
private def postProcessSymHandler (valid : ℕ → List Bool → List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ) (post : ℕ → List Bool → List Bool)
    (n : ℕ) (req : Unit × List Bool) : WordOracleComp Unit (List Bool) :=
  let m₀ := unframe req.2
  let m₁ := dropFrame req.2
  if valid n m₀ m₁ then
    (fun ct => post n ct) <$>
      (List.take (ctBound n (max m₀.length m₁.length)) <$> ProbOracleComp.query req)
  else
    pure []

/-- Reduction turning a distinguisher against the post-processed encryption oracle into a
distinguisher against the base encryption oracle. -/
private def postProcessSymDistinguisher (valid : ℕ → List Bool → List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ) (post : ℕ → List Bool → List Bool)
    (W : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => ProbOracleComp.simulate (postProcessSymHandler valid ctBound post n) (W n [])

private theorem isOraclePPT_postProcessSymDistinguisher
    {valid : ℕ → List Bool → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    {post : ℕ → List Bool → List Bool}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encPair encUnary encBits) encBits)
    {W : OracleDistinguisher} (hW : IsOraclePPT encBool W) :
    IsOraclePPT encBool (postProcessSymDistinguisher valid ctBound post W) := by
  obtain ⟨cp, dp, hpostLen⟩ := hpost.polyBounded_length.exists_le
  have hmax : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have heq : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      funext ⟨a, b⟩
      by_cases hab : a ≤ b
      · simp [hab]
      · simp [hab, Nat.le_of_not_le]
    rw [heq]
    polytime
  have hhandler : IsOraclePPTOn
      (encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)) encBits
      (fun pair : (ℕ × List Bool) × (Unit × List Bool) =>
        postProcessSymHandler valid ctBound post pair.1.1 pair.2) := by
    unfold postProcessSymHandler
    ppt
  let res : (ℕ × List Bool) → List Bool → ℕ := fun caller word =>
    cp * (2 * caller.1 + ctBound caller.1 (max (unframe word).length (dropFrame word).length) + 4) ^
      dp
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => res p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encUnary := by
    dsimp only [res]
    polytime
  change IsOraclePPTOn (encPair encUnary encBits) encBool
    (fun caller : ℕ × List Bool =>
      ProbOracleComp.simulate (postProcessSymHandler valid ctBound post caller.1) (W caller.1 []))
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine IsOraclePPTOn.interpret_preprocess_open'
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller : ℕ × List Bool => postProcessSymHandler valid ctBound post caller.1)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (resources := res)
    hW (by polytime) hhandler hres ?_
  intro caller req reply hreply
  unfold postProcessSymHandler at hreply
  dsimp only at hreply
  split at hreply
  · obtain ⟨ct, hct, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
    obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hct
    have hplen := hpostLen (caller.1, raw.take (ctBound caller.1
      (max (unframe req.2).length (dropFrame req.2).length)))
    have htake : (raw.take (ctBound caller.1
        (max (unframe req.2).length (dropFrame req.2).length))).length ≤
        ctBound caller.1 (max (unframe req.2).length (dropFrame req.2).length) :=
      List.length_take_le _ _
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hplen
    dsimp only [res]
    exact hplen.trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp))
  · have hnil := OracleComp.eq_of_mem_supportWith_pure hreply
    subst hnil
    exact Nat.zero_le _

private theorem eval_symmetricCPAGameOn_postProcess
    {valid : ℕ → List Bool → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {post : ℕ → List Bool → List Bool}
    (hlen : ∀ n k, k ∈ (ProbComp.eval (keyGen n)).support →
      ∀ m₀ m₁, valid n m₀ m₁ = true →
      ∀ msg, (msg = m₀ ∨ msg = m₁) →
      ∀ ct ∈ (ProbComp.eval (encrypt n k msg)).support,
        ct.length ≤ ctBound n (max m₀.length m₁.length))
    (W : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (symmetricCPAGameOn valid keyGen encrypt
        (postProcessSymDistinguisher valid ctBound post W) bit n) =
      ProbComp.eval (symmetricCPAGameOn valid keyGen
        (fun m k msg => post m <$> encrypt m k msg) W bit n) := by
  simp only [symmetricCPAGameOn, postProcessSymDistinguisher, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  congr 2
  funext ⟨⟨⟩, word⟩
  simp only [postProcessSymHandler, symmetricCPAReplyOn]
  by_cases hv : valid n (unframe word) (dropFrame word) = true
  · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm]
    have hsel : (if bit then dropFrame word else unframe word) = unframe word ∨
        (if bit then dropFrame word else unframe word) = dropFrame word := by
      cases bit <;> simp
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    have hctlen := hlen n k hk (unframe word) (dropFrame word) hv _ hsel ct hct
    simp only [Function.comp_def, List.take_of_length_le hctlen]
  · simp only [Bool.eq_false_iff.mpr hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- **General post-processing preservation for `SymmetricINDCPAOn`**: if `encrypt` is IND-CPA secure
on `valid` (with polynomial-time ciphertext length bound `ctBound`), then publishing any
polynomial-time keyless function `post n ct` of each ciphertext preserves `SymmetricINDCPAOn`. -/
theorem symmetricINDCPAOn_postProcess
    {valid : ℕ → List Bool → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {post : ℕ → List Bool → List Bool}
    (hCPA : SymmetricINDCPAOn valid keyGen encrypt)
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hlen : ∀ n k, k ∈ (ProbComp.eval (keyGen n)).support →
      ∀ m₀ m₁, valid n m₀ m₁ = true →
      ∀ msg, (msg = m₀ ∨ msg = m₁) →
      ∀ ct ∈ (ProbComp.eval (encrypt n k msg)).support,
        ct.length ≤ ctBound n (max m₀.length m₁.length))
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encPair encUnary encBits) encBits) :
    SymmetricINDCPAOn valid keyGen (fun n k msg => post n <$> encrypt n k msg) := by
  intro W hW
  have hsec := hCPA (postProcessSymDistinguisher valid ctBound post W)
    (isOraclePPT_postProcessSymDistinguisher hvalid hctBound hpost hW)
  simpa only [eval_symmetricCPAGameOn_postProcess hlen] using hsec

/-- **Theorem 4, Part 2a (Drop view confidentiality on equal-length plaintexts, `thm:blind`,
`main.tex:370-385`)**: a Drop holding both the authenticated ciphertext `ct` and its content
identifier `cidFn n ct` learns nothing about the plaintext beyond its length (`equalLengthValid`),
whenever the underlying chunk encryption is IND-CPA secure on equal-length plaintexts and `cidFn`
is polynomial-time computable without keys. -/
theorem blind_verifiability_drop_symmetricINDCPAOn
    {ctBound : ℕ → ℕ → ℕ} {keyGen : ℕ → ProbComp (List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {cidFn : ℕ → List Bool → List Bool}
    (hCPA : SymmetricINDCPAOn equalLengthValid keyGen encrypt)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hlen : ∀ n k, k ∈ (ProbComp.eval (keyGen n)).support →
      ∀ m₀ m₁, equalLengthValid n m₀ m₁ = true →
      ∀ msg, (msg = m₀ ∨ msg = m₁) →
      ∀ ct ∈ (ProbComp.eval (encrypt n k msg)).support,
        ct.length ≤ ctBound n (max m₀.length m₁.length))
    (hcid : ComputableInPolyTime (fun p : ℕ × List Bool => cidFn p.1 p.2)
      (encPair encUnary encBits) encBits) :
    SymmetricINDCPAOn equalLengthValid keyGen
      (fun n k msg => (fun ct => encPair encBits encBits (ct, cidFn n ct)) <$> encrypt n k msg) :=
  symmetricINDCPAOn_postProcess hCPA computableInPolyTime_equalLengthValid hctBound hlen
    (ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.snd encUnary encBits).prod hcid) fun _ => rfl)

/-- **Theorem 4, Part 2b (CID-only observer confidentiality on equal-length plaintexts, `thm:blind`,
`main.tex:373-385`)**: any party observing only `cidFn n ct` learns nothing about the plaintext
beyond its length (`equalLengthValid`). -/
theorem blind_verifiability_cid_symmetricINDCPAOn
    {ctBound : ℕ → ℕ → ℕ} {keyGen : ℕ → ProbComp (List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {cidFn : ℕ → List Bool → List Bool}
    (hCPA : SymmetricINDCPAOn equalLengthValid keyGen encrypt)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hlen : ∀ n k, k ∈ (ProbComp.eval (keyGen n)).support →
      ∀ m₀ m₁, equalLengthValid n m₀ m₁ = true →
      ∀ msg, (msg = m₀ ∨ msg = m₁) →
      ∀ ct ∈ (ProbComp.eval (encrypt n k msg)).support,
        ct.length ≤ ctBound n (max m₀.length m₁.length))
    (hcid : ComputableInPolyTime (fun p : ℕ × List Bool => cidFn p.1 p.2)
      (encPair encUnary encBits) encBits) :
    SymmetricINDCPAOn equalLengthValid keyGen (fun n k msg => cidFn n <$> encrypt n k msg) :=
  symmetricINDCPAOn_postProcess hCPA computableInPolyTime_equalLengthValid hctBound hlen hcid

/-- **Theorem 4 specialized to `Cslib.Crypto.SymmetricCipher.INDCPA`**: with zero extra ciphertext
bound hypothesis (using `SymmetricCipher.exists_ciphertext_length_bound_of_length_eq`), both the
Drop view `(ct, cidFn n ct)` and the CID-only view `cidFn n ct` preserve IND-CPA security. -/
theorem blind_verifiability_symmetricCipher {E : SymmetricCipher}
    (hCPA : E.INDCPA) {cidFn : ℕ → List Bool → List Bool}
    (hcid : ComputableInPolyTime (fun p : ℕ × List Bool => cidFn p.1 p.2)
      (encPair encUnary encBits) encBits) :
    SymmetricINDCPAOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n)) E.keyGen
      (fun n k msg => (fun ct => encPair encBits encBits (ct, cidFn n ct)) <$> E.encrypt n k msg) ∧
    SymmetricINDCPAOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n)) E.keyGen
      (fun n k msg => cidFn n <$> E.encrypt n k msg) := by
  obtain ⟨ctBound, hctBound, hlen⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.2.1.length == p.1) && (p.2.2.length == p.1))
      (encPair encUnary (encPair encBits encBits)) encBool := by
    polytime
  have hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1)
      (encPair encUnary encUnary) encUnary :=
    hctBound.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hlen' : ∀ n k, k ∈ (ProbComp.eval (E.keyGen n)).support →
      ∀ m₀ m₁, ((m₀.length == n) && (m₁.length == n)) = true →
      ∀ msg, (msg = m₀ ∨ msg = m₁) →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support,
        ct.length ≤ ctBound n := by
    intro n k hk m₀ m₁ hv msg hmsg ct hct
    obtain ⟨hm₀, hm₁⟩ := Bool.and_eq_true _ _ |>.mp hv
    have hmsglen : msg.length = n := by
      rcases hmsg with rfl | rfl
      · exact beq_iff_eq.mp hm₀
      · exact beq_iff_eq.mp hm₁
    exact hlen n k hk msg hmsglen ct hct
  refine ⟨symmetricINDCPAOn_postProcess (ctBound := fun n _ => ctBound n) hCPA hvalid hboundPoly
      hlen' (ComputableInPolyTime.of_enc_eq
        ((ComputableInPolyTime.snd encUnary encBits).prod hcid) fun _ => rfl),
    symmetricINDCPAOn_postProcess (ctBound := fun n _ => ctBound n) hCPA hvalid hboundPoly
      hlen' hcid⟩

/-! ### Nonce-Based Cipher (`NonceCipher.INDCPA`) Blind Verifiability -/

/-- Transform a `NonceCipher` by deterministically post-processing its ciphertext output (e.g., to
expose `(ct, cid(ct))` or `cid(ct)` alone in the CPA experiment). -/
def mapNonceCipherOutput {K M D C C' N : Type} (E : NonceCipher K M D C N) (f : C → C') :
    NonceCipher K M D C' N where
  encrypt k m d nonce := f (E.encrypt k m d nonce)
  decrypt _ _ _ _ := none

/-- Stateless handler forwarding `NonceCipher.unitCPACodec` queries and applying `post n` to every
`some ct` reply (`true :: ct ↦ true :: post n ct`), leaving `none` (`[]`) unchanged. -/
private def postProcessNonceHandler (ctBound : ℕ → ℕ → ℕ)
    (post : ℕ → List Bool → List Bool) (n : ℕ) (req : Unit × List Bool) :
    WordOracleComp Unit (List Bool) :=
  (fun rep => match rep with
    | true :: ct => true :: post n ct
    | _ => []) <$> (List.take (ctBound n req.2.length + 1) <$> ProbOracleComp.query req)

private def postProcessNonceDistinguisher (ctBound : ℕ → ℕ → ℕ)
    (post : ℕ → List Bool → List Bool) (W : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => ProbOracleComp.simulate (postProcessNonceHandler ctBound post n) (W n [])

private theorem isOraclePPT_postProcessNonceDistinguisher {ctBound : ℕ → ℕ → ℕ}
    {post : ℕ → List Bool → List Bool}
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encPair encUnary encBits) encBits)
    {W : OracleDistinguisher} (hW : IsOraclePPT encBool W) :
    IsOraclePPT encBool (postProcessNonceDistinguisher ctBound post W) := by
  obtain ⟨cp, dp, hpostLen⟩ := hpost.polyBounded_length.exists_le
  have hmap : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool =>
        match p.2 with
        | true :: ct => true :: post p.1.1.1 ct
        | _ => [])
      (encPair (encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)) encBits)
      encBits := by
    have heq :
        (fun p : ((ℕ × List Bool) × (Unit × List Bool)) × List Bool =>
          match p.2 with
          | true :: ct => true :: post p.1.1.1 ct
          | _ => []) =
        fun p => if p.2.headD false && !(p.2 == []) then true :: post p.1.1.1 p.2.tail else [] := by
      funext ⟨_, rep⟩
      cases rep with
      | nil => rfl
      | cons b ct => cases b <;> rfl
    rw [heq]
    polytime
  have hhandler : IsOraclePPTOn
      (encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)) encBits
      (fun pair : (ℕ × List Bool) × (Unit × List Bool) =>
        postProcessNonceHandler ctBound post pair.1.1 pair.2) := by
    unfold postProcessNonceHandler
    have hq : IsOraclePPTOn
        (encPair (encPair encUnary encBits) (encPair (encFinEnum Unit) encBits)) encBits
        (fun pair : (ℕ × List Bool) × (Unit × List Bool) =>
          List.take (ctBound pair.1.1 pair.2.2.length + 1) <$> ProbOracleComp.query pair.2) := by
      ppt
    exact hq.map_with hmap
  let res : (ℕ × List Bool) → List Bool → ℕ := fun caller word =>
    cp * (2 * caller.1 + ctBound caller.1 word.length + 4) ^ dp + 1
  have hres : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => res p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encUnary := by
    dsimp only [res]
    polytime
  change IsOraclePPTOn (encPair encUnary encBits) encBool
    (fun caller : ℕ × List Bool =>
      ProbOracleComp.simulate (postProcessNonceHandler ctBound post caller.1) (W caller.1 []))
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine IsOraclePPTOn.interpret_preprocess_open'
    (operationEncoding := encFinEnum Unit)
    (handler := fun caller : ℕ × List Bool => postProcessNonceHandler ctBound post caller.1)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (resources := res)
    hW (by polytime) hhandler hres ?_
  intro caller req reply hreply
  unfold postProcessNonceHandler at hreply
  obtain ⟨rep, hrep, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrep
  have htake : (raw.take (ctBound caller.1 req.2.length + 1)).length ≤
      ctBound caller.1 req.2.length + 1 := List.length_take_le _ _
  cases h : raw.take (ctBound caller.1 req.2.length + 1) with
  | nil => exact Nat.zero_le _
  | cons b ct =>
    cases b with
    | false => exact Nat.zero_le _
    | true =>
      rw [h] at htake
      simp only [List.length_cons] at htake ⊢
      have hplen := hpostLen (caller.1, ct)
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at hplen
      dsimp only [res]
      have hct : ct.length ≤ ctBound caller.1 req.2.length := by omega
      have hle : cp * (2 * caller.1 + 1 + ct.length + 1) ^ dp ≤
          cp * (2 * caller.1 + ctBound caller.1 req.2.length + 4) ^ dp :=
        Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
      exact Nat.add_le_add_right (hplen.trans hle) 1

private theorem eval_nonceCipher_cpaExperiment_postProcess
    {E : ℕ → NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ} {post : ℕ → List Bool → List Bool}
    (hlen : ∀ n k, k ∈ (ProbComp.eval (sampleKey n)).support →
      ∀ m₀ m₁ nonce, valid n m₀ m₁ = true → validNonce n nonce = true →
      ∀ b : Bool,
        ((E n).encrypt k ((MessagePair.mk m₀ m₁).select b) () nonce).length ≤
          ctBound n (frame m₀ ++ frame m₁ ++ nonce).length)
    (W : OracleDistinguisher) (b : Bool) (n : ℕ) :
    ProbComp.eval ((E n).cpaExperiment (sampleKey n) (valid n) (validNonce n)
        (NonceCipher.unitCPACodec.adapt (postProcessNonceDistinguisher ctBound post W n [])) b) =
      ProbComp.eval ((mapNonceCipherOutput (E n) (post n)).cpaExperiment (sampleKey n)
        (valid n) (validNonce n) (NonceCipher.unitCPACodec.adapt (W n [])) b) := by
  simp only [NonceCipher.eval_cpaExperiment, postProcessNonceDistinguisher]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  congr 1
  rw [OracleCodec.runWith_adapt, OracleCodec.runWith_adapt, ProbOracleComp.runWith_simulate_eta]
  congr 1
  funext ⟨⟨⟩, word⟩ state
  simp only [postProcessNonceHandler, runWith_norm, pmf_norm, OracleCodec.wordOracle]
  cases hdec : NonceCipher.unitCPACodec.decodeQuery ((), word) with
  | none =>
    change PMF.map _ (PMF.pure ([], state)) = PMF.pure ([], state)
    simp only [PMF.pure_map, Prod.map_apply, id_eq, List.take_nil]
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ⟨⟩, nonce⟩
    rcases state with ⟨ok, seen⟩
    have hword : frame m₀ ++ frame m₁ ++ nonce = word := by
      have h := (NonceCipher.unitCPACodec.decodeQuery_eq_some_iff ((), word)
        (⟨m₀, m₁⟩, (), nonce)).mp hdec
      exact congrArg Prod.snd h
    simp only [NonceCipher.cpaOracle, mapNonceCipherOutput, NonceCipher.unitCPACodec]
    dsimp only [Functor.map, StateT.map]
    split_ifs with hcond
    · obtain ⟨⟨⟨-, hv⟩, hvn⟩, -⟩ := by
        simpa only [Bool.and_eq_true] using hcond
      have hctlen : ((E n).encrypt k ((MessagePair.mk m₀ m₁).select b) () nonce).length ≤
          ctBound n word.length := by
        rw [← hword]
        exact hlen n k hk m₀ m₁ nonce hv hvn b
      simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq, encOption, encBits_apply,
        Function.Embedding.coeFn_mk, Option.elim_some, List.take_succ_cons,
        List.take_of_length_le hctlen]
    · simp only [ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq, encOption,
        Function.Embedding.coeFn_mk, Option.elim_none, List.take_nil]

/-- **Theorem 4 for deterministic nonce-based ciphers (`Cslib.Crypto.NonceCipher.INDCPA`, modeling
AES-256-GCM with unique per-chunk nonces, `thm:blind`, `main.tex:370-385`)**: if `E` satisfies
`NonceCipher.INDCPA` (with polynomial-time ciphertext bound `ctBound`) and `cidFn` is computable
in polynomial time without keys, then both:
1. the Drop view exposing `(ct, cidFn n ct)`, and
2. the CID-only observer view exposing `cidFn n ct`
satisfy `NonceCipher.INDCPA`. -/
theorem blind_verifiability_nonceCipher
    {E : ℕ → NonceCipher (List Bool) (List Bool) Unit (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ} {cidFn : ℕ → List Bool → List Bool}
    (hCPA : NonceCipher.INDCPA E sampleKey valid validNonce)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encPair encUnary encUnary) encUnary)
    (hlen : ∀ n k, k ∈ (ProbComp.eval (sampleKey n)).support →
      ∀ m₀ m₁ nonce, valid n m₀ m₁ = true → validNonce n nonce = true →
      ∀ b : Bool,
        ((E n).encrypt k ((MessagePair.mk m₀ m₁).select b) () nonce).length ≤
          ctBound n (frame m₀ ++ frame m₁ ++ nonce).length)
    (hcid : ComputableInPolyTime (fun p : ℕ × List Bool => cidFn p.1 p.2)
      (encPair encUnary encBits) encBits) :
    NonceCipher.INDCPA
      (fun n => mapNonceCipherOutput (E n) (fun ct => encPair encBits encBits (ct, cidFn n ct)))
      sampleKey valid validNonce ∧
    NonceCipher.INDCPA (fun n => mapNonceCipherOutput (E n) (cidFn n))
      sampleKey valid validNonce := by
  have hdropPoly : ComputableInPolyTime
      (fun p : ℕ × List Bool => encPair encBits encBits (p.2, cidFn p.1 p.2))
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.snd encUnary encBits).prod hcid) fun _ => rfl
  refine ⟨fun W hW => ?_, fun W hW => ?_⟩
  · have hsec := hCPA (postProcessNonceDistinguisher ctBound
        (fun n ct => encPair encBits encBits (ct, cidFn n ct)) W)
      (isOraclePPT_postProcessNonceDistinguisher hctBound hdropPoly hW)
    simpa only [eval_nonceCipher_cpaExperiment_postProcess hlen] using hsec
  · have hsec := hCPA (postProcessNonceDistinguisher ctBound cidFn W)
      (isOraclePPT_postProcessNonceDistinguisher hctBound hcid hW)
    simpa only [eval_nonceCipher_cpaExperiment_postProcess hlen] using hsec

/-! ### Position Binding Remark (`main.tex:397-401`) and Concrete Executable Witness -/

/-- An associated-data-binding nonce cipher rejects decryption whenever the supplied associated
data differs from the associated data used at encryption. -/
def HasAADBinding {K M D C N : Type} (E : NonceCipher K M D C N) : Prop :=
  ∀ k m d₁ d₂ nonce, d₁ ≠ d₂ → E.decrypt k (E.encrypt k m d₁ nonce) d₂ nonce = none

/-- **Position-binding remark (`main.tex:397-401`)**: because `chunkAAD i = "safecloud.chunk:" || i`
is injective in the absolute chunk index `i`, transplanting a ciphertext encrypted at position `i`
to any other position `i' ≠ i` causes decryption under `chunkAAD i'` to fail for any AAD-binding
authenticated cipher, even if the adversary holds both chunk keys. -/
theorem position_binding_swap_rejected {K M C N : Type}
    (E : NonceCipher K M (List Byte) C N) (hbind : HasAADBinding E)
    (k : K) (m : M) (nonce : N) {i i' : ℕ} (hne : i ≠ i') :
    E.decrypt k (E.encrypt k m (chunkAAD i) nonce) (chunkAAD i') nonce = none :=
  hbind k m (chunkAAD i) (chunkAAD i') nonce fun h => hne (chunkAAD_injective h)

/-- Concrete byte-level XOR masking with a stream derived from `HMAC-SHA256(k, nonce || ctr)`. -/
private def xorWithKeystream (k nonce msg : List Byte) : List Byte :=
  let mask := (HMAC.hmacSHA256 k nonce).toList
  (List.range msg.length).map fun idx =>
    let b := msg.getD idx ⟨0, by decide⟩
    let s := mask.getD (idx % 32) ⟨0, by decide⟩
    ⟨b.val ^^^ s.val, Nat.xor_lt_two_pow b.isLt s.isLt⟩

private theorem xorWithKeystream_involutive (k nonce msg : List Byte) :
    xorWithKeystream k nonce (xorWithKeystream k nonce msg) = msg := by
  have hlen (m : List Byte) : (xorWithKeystream k nonce m).length = m.length := by
    simp [xorWithKeystream]
  refine List.ext_getElem (by rw [hlen, hlen]) fun i hi₁ hi₂ => ?_
  have hi : i < msg.length := hi₂
  have hi' : i < (xorWithKeystream k nonce msg).length := by rwa [hlen]
  apply Fin.ext
  have hstep (m : List Byte) (hm : i < m.length) :
      ((xorWithKeystream k nonce m)[i]'(by rwa [hlen])).val =
        (m[i]'hm).val ^^^ ((HMAC.hmacSHA256 k nonce).toList.getD (i % 32) ⟨0, by decide⟩).val := by
    simp [xorWithKeystream, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rw [hstep (xorWithKeystream k nonce msg) hi', hstep msg hi, Nat.xor_assoc, Nat.xor_self,
    Nat.xor_zero]

/-- Concrete executable associated-data-authenticating `NonceCipher` (tag = `HMAC-SHA256` over
`aad || nonce || ct` paired with `aad` verification), serving as an unconditional non-degenerate
witness for `NonceCipher.Correct`, `HasAADBinding`, and `position_binding_swap_rejected`. -/
def concreteEtMCipher :
    NonceCipher (List Byte) (List Byte) (List Byte)
      (List Byte × List Byte × FixedBytes 32) (List Byte) where
  encrypt k m aad nonce :=
    let ct := xorWithKeystream k nonce m
    let tag := HMAC.hmacSHA256 k (aad ++ nonce ++ ct)
    (ct, aad, tag)
  decrypt k c aad nonce :=
    let (ct, committedAAD, tag) := c
    if aad == committedAAD && tag == HMAC.hmacSHA256 k (aad ++ nonce ++ ct) then
      some (xorWithKeystream k nonce ct)
    else
      none

/-- `concreteEtMCipher` satisfies perfect decryption correctness (`NonceCipher.Correct`). -/
theorem concreteEtMCipher_correct : concreteEtMCipher.Correct := by
  intro k m aad nonce
  simp only [concreteEtMCipher, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    xorWithKeystream_involutive]

/-- `concreteEtMCipher` binds associated data (`HasAADBinding`). -/
theorem concreteEtMCipher_hasAADBinding : HasAADBinding concreteEtMCipher := by
  intro k m d₁ d₂ nonce hne
  simp [concreteEtMCipher, hne.symm]

/-- Concrete non-degenerate witness of Theorem 4 (keyless CIDv1 verification with SHA-256) and
position binding (`chunkAAD 3` vs `chunkAAD 4`) on non-empty byte strings. -/
theorem blind_verifiability_concrete_witness :
    let k : List Byte := asciiBytes "safecloud-chunk-key-003"
    let nonce : List Byte := asciiBytes "nonce-12byte"
    let msg : List Byte := asciiBytes "video-frame-payload-3"
    let ctPkg := concreteEtMCipher.encrypt k msg (chunkAAD 3) nonce
    let cid := chunkCIDBytes ctPkg.1 ctPkg.2.2.toList
    dropVerifyCIDBytes ctPkg.1 ctPkg.2.2.toList cid = true ∧
      concreteEtMCipher.decrypt k ctPkg (chunkAAD 3) nonce = some msg ∧
      concreteEtMCipher.decrypt k ctPkg (chunkAAD 4) nonce = none := by
  refine ⟨dropVerifyCIDBytes_complete _ _, concreteEtMCipher_correct _ _ _ _, ?_⟩
  exact position_binding_swap_rejected concreteEtMCipher concreteEtMCipher_hasAADBinding
    _ _ _ (by decide)

end Papers.arxiv_2606_09870
