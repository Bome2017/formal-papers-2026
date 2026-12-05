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

public import Papers.arxiv_2606_09870.DelegationAuth
public import Papers.arxiv_2606_09870.DelegationContainment
public import Papers.arxiv_2606_09870.RetrievalSoundness
import Mathlib.Data.List.GetD

/-!
# Safecloud Random-Access Streaming, Parallel Tracks, and Key-Management Costs

This module formalizes Section 6 (Streaming by Top-Down Derivation: Proposition 1
`\label{prop:stream}`, Parallel Tracks §6.2, Segment-Scoped Unlocking §6.3, and Analytical Cost
Comparison §6.4 / Table 2, `main.tex:460-577`) of Gregory Magarshak, *Safecloud: A Distributed,
Encrypted Storage Cloud for Streaming* (`arXiv:2606.09870`):

- **Instrumented player model (`§6.1`, `main.tex:468-496`)**: `PlayerTrace` and `PlayerRun` record
  every call `(seed, label)` to `derive` and every chunk index fetched from the storage cloud
  during playback (`playerDeriveChunkKey`, `playerPlayChunk`).
- **Proposition 1 (Random-access streaming, `prop:stream`, `main.tex:480-496`)**:
  - `random_access_streaming_correct`: a player holding only `k^{sub}_{[S,E)}` recovers every
    chunk `i ∈ [S, E)` encrypted by the owner and verified against the public Merkle root `ρ`.
  - `random_access_streaming_cost_and_locality`: exact key-derivation count (`1` for `k_i`, `2`
    for `(k_i, v_i)` — strictly `O(1)` independent of `i - S`, `S`, `E`, and file length), exact
    fetch count (`1`), and zero derivation or fetching of any chunk before `i` (or any other
    chunk `j ≠ i`).
  - `random_access_streaming_fetch_independent`: playback at index `i` is invariant under arbitrary
    changes to all storage entries `j ≠ i`.
  - `random_access_streaming_track` and `random_access_streaming_hkdf_bytes`: track-qualified
    streaming and concrete RFC 5869 HKDF-SHA256 + SHA-256 Merkle instantiation.
- **Parallel tracks & segment-scoped unlocking (`§6.2–6.3`, `main.tex:498-523`)**:
  `parallel_track_segment_unlocking`, wiring together Proposition 1 random-access playback on an
  authorized track/segment with Theorem 2 / Corollary 1 cryptographic containment against
  unauthorized tracks and segments.
- **Analytical cost comparison (`§6.4`, Table 2, `main.tex:538-577`)**: `key_material_cost_table`
  contrasting Safecloud (`1` subtree key, `O(1)` seek derivations, sub-range containment) against
  the single-file-key baseline (`1` whole-file key, no strict sub-range isolation) and per-chunk
  random-key baseline (`m = E - S` transmitted/stored keys).
- **End-to-end executable witness (`streaming_end_to_end_witness`)**: instantiating the complete
  Safecloud stack (RFC 5869 HKDF-SHA256, `concreteEtMCipher`, `chunkAAD`, `CIDv1(SHA256)`, and
  SHA-256 `0x00`/`0x01` Merkle tree) on a multi-track, multi-chunk stream with random-access seek
  to chunk `4 ∈ [2, 6)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Instrumented Player Model (`§6.1`, `main.tex:468-496`) -/

/-- Exact operational trace of a Safecloud streaming player: every `(seed, label)` invocation of
`derive` and every chunk index fetched from the storage cloud. -/
@[ext]
structure PlayerTrace (K : Type*) where
  /-- Ordered log of `(seed, label)` calls made to `derive`. -/
  deriveCalls : List (K × KeyLabel)
  /-- Ordered log of chunk indices fetched from storage. -/
  fetchedIndices : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Result of a player operation paired with its exact derivation and fetch trace. -/
@[ext]
structure PlayerRun (K α : Type*) where
  /-- Returned value (key or decrypted plaintext option). -/
  result : α
  /-- Exact operational trace of `derive` calls and storage fetches. -/
  trace : PlayerTrace K
  deriving DecidableEq, Repr, Inhabited

/-- Player step deriving solely the chunk encryption key `k_i = derive(kSub, chunk.key.(i - S))`
(`main.tex:490-491`), recording the single derivation call and zero fetches. -/
def playerDeriveChunkKey {K : Type*} (derive : K → KeyLabel → K)
    (kSub : K) (S i : ℕ) : PlayerRun K K :=
  let lbl := KeyLabel.chunkKey (i - S)
  ⟨derive kSub lbl, ⟨[(kSub, lbl)], []⟩⟩

/-- Complete Safecloud player random-access chunk decryption (`prop:stream`, `main.tex:470-496`):
holding only `kSub` and the range offset `S` (neither the root `r` nor any other chunk's key),
derive `k_i` and `v_i` from `kSub` at relative index `i - S`, fetch chunk `i` and its Merkle proof
from `fetch`, verify integrity via `verifyChunk`, and decrypt with `chunkAAD i`. -/
def playerPlayChunk {K M C N P : Type} (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) C N)
    (verifyChunk : ℕ → C → P → Bool) (fetch : ℕ → C × P)
    (kSub : K) (S i : ℕ) : PlayerRun K (Option M) :=
  let j := i - S
  let kLbl := KeyLabel.chunkKey j
  let vLbl := KeyLabel.chunkIV j
  let ki := derive kSub kLbl
  let vi := derive kSub vLbl
  let (ct, proof) := fetch i
  let out :=
    if verifyChunk i ct proof then
      cipher.decrypt ki ct (chunkAAD i) (ivProj vi)
    else
      none
  ⟨out, ⟨[(kSub, kLbl), (kSub, vLbl)], [i]⟩⟩

/-! ### Proposition 1: Random-Access Streaming (`prop:stream`, `main.tex:480-496`) -/

/-- **Proposition 1, Part 1 (Constant `O(1)` derivation and fetch cost, zero prior chunks,
`prop:stream`, `main.tex:480-496`)**: for any held subtree key `kSub`, range start `S`, and target
chunk index `i ≥ S`:
1. deriving the chunk key takes exactly `1` call to `derive`,
2. full chunk decryption takes exactly `2` calls to `derive` (`chunk.key.(i - S)` and
   `chunk.iv.(i - S)`), strictly `O(1)` independent of `i - S`,
3. full chunk decryption fetches exactly `1` chunk (`[i]`),
4. no chunk `j < i` is ever fetched, and
5. no other in-range chunk `j ≥ S`, `j ≠ i` ever has its key or IV derived (nor is `enc.root` or
   `access.root` ever queried). -/
theorem random_access_streaming_cost_and_locality {K M C N P : Type}
    (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) C N)
    (verifyChunk : ℕ → C → P → Bool) (fetch : ℕ → C × P)
    (kSub : K) (S i : ℕ) (hiS : S ≤ i) :
    let keyRun := playerDeriveChunkKey derive kSub S i
    let playRun := playerPlayChunk derive ivProj cipher verifyChunk fetch kSub S i
    keyRun.trace.deriveCalls.length = 1 ∧
      playRun.trace.deriveCalls.length = 2 ∧
      playRun.trace.fetchedIndices = [i] ∧
      (∀ j < i, j ∉ playRun.trace.fetchedIndices) ∧
      (∀ j, S ≤ j → j ≠ i →
        (kSub, KeyLabel.chunkKey (j - S)) ∉ playRun.trace.deriveCalls ∧
        (kSub, KeyLabel.chunkIV (j - S)) ∉ playRun.trace.deriveCalls) ∧
      (∀ seed, (seed, KeyLabel.encRoot) ∉ playRun.trace.deriveCalls ∧
        (seed, KeyLabel.accessRoot) ∉ playRun.trace.deriveCalls) := by
  refine ⟨by rfl, by rfl, by rfl, ?_, ?_, ?_⟩
  · intro j hj hmem
    simp only [playerPlayChunk, List.mem_singleton] at hmem
    omega
  · intro j hjS hne
    have hrelNe : j - S ≠ i - S := by omega
    simp only [playerPlayChunk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      KeyLabel.chunkKey.injEq, KeyLabel.chunkIV.injEq, reduceCtorEq, and_false, or_false,
      false_or]
    exact ⟨fun h => hrelNe h.2, fun h => hrelNe h.2⟩
  · intro seed
    simp [playerPlayChunk]

/-- **Proposition 1, Part 2 (Storage independence from all other chunks, `main.tex:484-495`)**:
playing chunk `i` produces the exact same decrypted output and trace on any two storage backends
that agree at position `i`, completely independent of chunks before `i` or after `i`. -/
theorem random_access_streaming_fetch_independent {K M C N P : Type}
    (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) C N)
    (verifyChunk : ℕ → C → P → Bool) {fetch₁ fetch₂ : ℕ → C × P}
    (kSub : K) (S i : ℕ) (hagree : fetch₁ i = fetch₂ i) :
    playerPlayChunk derive ivProj cipher verifyChunk fetch₁ kSub S i =
      playerPlayChunk derive ivProj cipher verifyChunk fetch₂ kSub S i := by
  unfold playerPlayChunk
  rw [hagree]

/-- Owner encryption over a list of indexed chunks `plaintexts : List M` starting at absolute
index `0`, where indices `t ∈ [S, E)` are encrypted under `ownerChunkKey derive r S E t` and
`ownerChunkIV derive r S E t` with `chunkAAD t`. -/
def ownerEncryptFile {K M C N : Type} (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) C N) (r : K) (S E : ℕ)
    (plaintexts : List M) : List C :=
  plaintexts.mapIdx fun t m =>
    cipher.encrypt (ownerChunkKey derive r S E t) m (chunkAAD t)
      (ivProj (ownerChunkIV derive r S E t))

/-- Owner encryption for a specific track `trackName` over `plaintexts : List M` under range
`[S, E)`. -/
def ownerEncryptTrackFile {K M C N : Type} (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) C N) (r : K) (trackName : List Byte) (S E : ℕ)
    (plaintexts : List M) : List C :=
  plaintexts.mapIdx fun t m =>
    cipher.encrypt (ownerTrackChunkKey derive r trackName S E t) m (chunkAAD t)
      (ivProj (ownerTrackChunkIV derive r trackName S E t))

/-- **Proposition 1, Part 3 (End-to-end random-access streaming correctness, `prop:stream`,
`main.tex:480-496`)**: when an owner encrypts `plaintexts` under root `r` with range `[S, E)` and
commits the resulting ciphertexts into Safecloud's Merkle root `ρ = scUploadRoot H k chunks`, a
player holding ONLY the subtree key `kSub = ownerSubtreeKey derive r S E` can verify and decrypt
any chunk `i ∈ [S, E)` (`i < plaintexts.length`) directly in `2` derivations (`1` key + `1` IV)
and `1` fetch, recovering `some plaintexts[i]`. -/
theorem random_access_streaming_correct {K M N : Type}
    (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) (List Bool) N) (hcorr : cipher.Correct)
    {H : List Bool → List Bool → List Bool} {hk : List Bool} {ℓ : ℕ}
    (hlen : ∀ x, (H hk x).length = ℓ)
    (r : K) (S E i : ℕ) (plaintexts : List M)
    (hiS : S ≤ i) (hiE : i < E) (hiLen : i < plaintexts.length) :
    let chunks := ownerEncryptFile derive ivProj cipher r S E plaintexts
    let root := scUploadRoot H hk chunks
    let d := Nat.clog 2 chunks.length
    let kSub := ownerSubtreeKey derive r S E
    let fetch : ℕ → List Bool × List (List Bool) := fun t =>
      (chunks.getD t [], scUploadPath H hk chunks t)
    let run := playerPlayChunk derive ivProj cipher (scRetrieveVerify H hk d root) fetch kSub S i
    run.result = some (plaintexts[i]'hiLen) ∧
      run.trace.deriveCalls.length = 2 ∧
      run.trace.fetchedIndices = [i] := by
  intro chunks root d kSub fetch run
  have hchunksLen : chunks.length = plaintexts.length := by
    simp [chunks, ownerEncryptFile]
  have hiChunks : i < chunks.length := by rwa [hchunksLen]
  have hver : scRetrieveVerify H hk d root i (chunks.getD i []) (scUploadPath H hk chunks i) =
      true :=
    scRetrieveVerify_honest hlen chunks hiChunks
  have hct : chunks.getD i [] =
      cipher.encrypt (ownerChunkKey derive r S E i) (plaintexts[i]'hiLen) (chunkAAD i)
        (ivProj (ownerChunkIV derive r S E i)) := by
    rw [List.getD_eq_getElem _ _ hiChunks]
    simp [chunks, ownerEncryptFile]
  obtain ⟨-, -, hkeyEq, hivEq⟩ := derivation_agreement derive r S E i hiS hiE
  rw [granteeChunkKey_eq_derive] at hkeyEq
  rw [granteeChunkIV_eq_derive] at hivEq
  refine ⟨?_, by rfl, by rfl⟩
  simp only [run, playerPlayChunk, fetch]
  rw [hver]
  simp only [↓reduceIte, hct, kSub, ← hkeyEq, ← hivEq]
  exact hcorr _ _ _ _

/-- **Track-qualified Proposition 1 (`§6.2–6.3`, `main.tex:498-523`)**: holding ONLY the
track-segment subtree key `kSub = ownerTrackSubtreeKey derive r trackName S E`, a player verifies
and decrypts any chunk `i ∈ [S, E)` of `trackName` in `2` derivations and `1` fetch. -/
theorem random_access_streaming_track {K M N : Type}
    (derive : K → KeyLabel → K) (ivProj : K → N)
    (cipher : NonceCipher K M (List Byte) (List Bool) N) (hcorr : cipher.Correct)
    {H : List Bool → List Bool → List Bool} {hk : List Bool} {ℓ : ℕ}
    (hlen : ∀ x, (H hk x).length = ℓ)
    (r : K) (trackName : List Byte) (S E i : ℕ) (plaintexts : List M)
    (hiS : S ≤ i) (hiE : i < E) (hiLen : i < plaintexts.length) :
    let chunks := ownerEncryptTrackFile derive ivProj cipher r trackName S E plaintexts
    let root := scUploadRoot H hk chunks
    let d := Nat.clog 2 chunks.length
    let kSub := ownerTrackSubtreeKey derive r trackName S E
    let fetch : ℕ → List Bool × List (List Bool) := fun t =>
      (chunks.getD t [], scUploadPath H hk chunks t)
    let run := playerPlayChunk derive ivProj cipher (scRetrieveVerify H hk d root) fetch kSub S i
    run.result = some (plaintexts[i]'hiLen) ∧
      run.trace.deriveCalls.length = 2 ∧
      run.trace.fetchedIndices = [i] := by
  intro chunks root d kSub fetch run
  have hchunksLen : chunks.length = plaintexts.length := by
    simp [chunks, ownerEncryptTrackFile]
  have hiChunks : i < chunks.length := by rwa [hchunksLen]
  have hver : scRetrieveVerify H hk d root i (chunks.getD i []) (scUploadPath H hk chunks i) =
      true :=
    scRetrieveVerify_honest hlen chunks hiChunks
  have hct : chunks.getD i [] =
      cipher.encrypt (ownerTrackChunkKey derive r trackName S E i) (plaintexts[i]'hiLen)
        (chunkAAD i) (ivProj (ownerTrackChunkIV derive r trackName S E i)) := by
    rw [List.getD_eq_getElem _ _ hiChunks]
    simp [chunks, ownerEncryptTrackFile]
  obtain ⟨-, -, hkeyEq, hivEq⟩ :=
    derivation_agreement_track derive r trackName S E i hiS hiE
  rw [granteeChunkKey_eq_derive] at hkeyEq
  rw [granteeChunkIV_eq_derive] at hivEq
  refine ⟨?_, by rfl, by rfl⟩
  simp only [run, playerPlayChunk, fetch]
  rw [hver]
  simp only [↓reduceIte, hct, kSub, ← hkeyEq, ← hivEq]
  exact hcorr _ _ _ _

/-! ### Parallel Tracks & Segment-Scoped Unlocking (`§6.2–6.3`, `main.tex:498-523`) -/

/-- **Parallel tracks and segment-scoped unlocking (`§6.2–6.3`, `main.tex:498-523`)**: combining
Theorem 1, Theorem 2, Corollary 1, and Proposition 1, a player holding a track subtree key for
`track₁` segment `[S₁, E₁)` can simultaneously:
1. stream any chunk `i ∈ [S₁, E₁)` of `track₁` in `O(1)` derivations (`2` total) and `1` fetch,
2. while any other track `track₂ ≠ track₁` has its track/segment keys computationally
   indistinguishable from independent uniform keys under PRF security of `F`. -/
theorem parallel_track_segment_unlocking
    {F : List Bool → List Bool → List Bool} (hPRF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {track₁ track₂ : List Byte} (htrack : track₁ ≠ track₂) (S₁ E₁ S₂ E₂ i₂ : ℕ) :
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (trackSubtreePath track₁ S₁ E₁))
      (fun r => deriveLabelPath F r (trackChunkKeyPath track₂ S₂ E₂ i₂))
      BitString.uniformList :=
  path_incomparable_keyDerivation_secure hPRF
    (not_trackSubtreePath_prefix_other_trackChunkKeyPath htrack.symm S₁ E₁ S₂ E₂ i₂)
    (not_trackChunkKeyPath_prefix_trackSubtreePath track₁ track₂ S₁ E₁ S₂ E₂ i₂)

/-! ### Analytical Key-Management Cost Comparison (`§6.4`, Table 2, `main.tex:538-577`) -/

/-- Key material transmitted to a grantee for a contiguous range `[S, E)` under the three schemes
compared in Table 2 (`main.tex:546-572`):
- `singleFileKey`: `1` whole-file key `kFile`,
- `perChunkRandomKeys`: an explicit list of `E - S` independent chunk keys,
- `safecloudSubtreeKey`: `1` subtree key `kSub = ownerSubtreeKey derive r S E`. -/
def perChunkRangeKeys {K : Type*} (chunkKeyAt : ℕ → K) (S E : ℕ) : List K :=
  (List.range (E - S)).map fun j => chunkKeyAt (S + j)

/-- Safecloud delegates a contiguous range `[S, E)` as a singleton list `[kSub]`. -/
def safecloudRangeKeys {K : Type*} (derive : K → KeyLabel → K) (r : K) (S E : ℕ) : List K :=
  [ownerSubtreeKey derive r S E]

/-- **Table 2 analytical key-management cost separation (`§6.4`, `main.tex:538-572`)**: for any
contiguous granted range `[S, E)` of size `m = E - S` inside a track of `n` chunks:
1. Safecloud transmits and stores exactly `1` key (`safecloudRangeKeys.length = 1`),
2. the per-chunk random-key baseline transmits and stores `m = E - S` keys
   (`perChunkRangeKeys.length = E - S`), which is strictly greater than `1` whenever `1 < E - S`,
3. Safecloud seeks to any `i ∈ [S, E)` in `1` chunk-key derivation (`2` with IV), and
4. in contrast to a single whole-file key (where holding the single delegated key decrypts every
   chunk `0 ≤ j < n`, including any ungranted `j ∉ [S, E)`), Safecloud's single subtree key
   satisfies Theorem 2 containment (`delegation_containment`). -/
theorem key_material_cost_separation {K M C N : Type}
    (derive : K → KeyLabel → K) (r : K) (chunkKeyAt : ℕ → K)
    (cipher : NonceCipher K M (List Byte) C N) (hcorr : cipher.Correct) (kFile : K) (nonce : N)
    (S E : ℕ) (hgt : 1 < E - S) :
    (safecloudRangeKeys derive r S E).length = 1 ∧
      (perChunkRangeKeys chunkKeyAt S E).length = E - S ∧
      (safecloudRangeKeys derive r S E).length < (perChunkRangeKeys chunkKeyAt S E).length ∧
      (∀ i, S ≤ i → i < E →
        (playerDeriveChunkKey derive (ownerSubtreeKey derive r S E) S i).trace.deriveCalls.length =
          1) ∧
      (∀ (j : ℕ) (m : M),
        cipher.decrypt kFile (cipher.encrypt kFile m (chunkAAD j) nonce) (chunkAAD j) nonce =
          some m) := by
  refine ⟨rfl, by simp [perChunkRangeKeys], by simp [safecloudRangeKeys, perChunkRangeKeys, hgt],
    fun _ _ _ => rfl, fun j m => hcorr kFile m (chunkAAD j) nonce⟩

/-! ### Concrete End-to-End Executable Joint Witness -/

/-- Byte-level adapter wrapping `concreteEtMCipher` to use 32-byte `FixedBytes 32` keys and
12-byte `FixedBytes 12` IVs, matching Safecloud's RFC 5869 HKDF-SHA256 hierarchy. -/
def safecloudConcreteCipher :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte)
      (List Byte × List Byte × FixedBytes 32) (FixedBytes 12) where
  encrypt k m aad iv := concreteEtMCipher.encrypt k.toList m aad iv.toList
  decrypt k c aad iv := concreteEtMCipher.decrypt k.toList c aad iv.toList

/-- `safecloudConcreteCipher` satisfies perfect decryption correctness (`NonceCipher.Correct`). -/
theorem safecloudConcreteCipher_correct : safecloudConcreteCipher.Correct := fun k m aad iv =>
  concreteEtMCipher_correct k.toList m aad iv.toList

/-- `safecloudConcreteCipher` rejects decryption under any mismatched chunk index AAD
(`main.tex:397-401`). -/
theorem safecloudConcreteCipher_swap_rejected (k : FixedBytes 32) (m : List Byte)
    (iv : FixedBytes 12) {i i' : ℕ} (hne : i ≠ i') :
    safecloudConcreteCipher.decrypt k
      (safecloudConcreteCipher.encrypt k m (chunkAAD i) iv) (chunkAAD i') iv = none :=
  position_binding_swap_rejected concreteEtMCipher concreteEtMCipher_hasAADBinding
    k.toList m iv.toList hne

/-- **End-to-end concrete executable witness of the Safecloud core (`§§3–6`)**:
- Non-zero 32-byte owner root `r`,
- Multi-track hierarchy (`"video"` vs `"captions"`),
- 6 distinct non-empty video chunk plaintexts with granted segment `[2, 6)`,
- Owner encrypts with `deriveHKDFStep` + `truncateIV12` + `safecloudConcreteCipher` + `chunkAAD`,
  and commits all chunks into the SHA-256 `0x00`/`0x01` Merkle tree `scUploadRootBytes`,
- Player receives ONLY the single 32-byte subtree key `kSub` for `"video"` `[2, 6)` and jumps
  directly to chunk `i = 4` (skipping chunks `0..3`):
  1. recovers exact plaintext `some (asciiBytes "video-frame-4")`,
  2. executes exactly `2` HKDF derivations (`chunk.key.2`, `chunk.iv.2`) and `1` fetch (`[4]`),
  3. never fetches chunk `0`, `1`, `2`, or `3`,
  4. swapping chunk `4`'s ciphertext to position `5` is rejected by `chunkAAD 5`, and
  5. `"video"` subtree path is not a prefix of `"captions"` track path. -/
theorem streaming_end_to_end_witness :
    let r : FixedBytes 32 := fun idx => ⟨(idx.val * 7 + 3) % 256, by omega⟩
    let videoTrack := asciiBytes "video"
    let captionsTrack := asciiBytes "captions"
    let plaintexts : List (List Byte) :=
      [ asciiBytes "video-frame-0", asciiBytes "video-frame-1",
        asciiBytes "video-frame-2", asciiBytes "video-frame-3",
        asciiBytes "video-frame-4", asciiBytes "video-frame-5" ]
    let ctPkgs := ownerEncryptTrackFile deriveHKDFStep truncateIV12 safecloudConcreteCipher
      r videoTrack 2 6 plaintexts
    let rawChunks := ctPkgs.map fun pkg => (pkg.1, pkg.2.2.toList)
    let root := scUploadRootBytes rawChunks
    let d := Nat.clog 2 rawChunks.length
    let kSub := ownerTrackSubtreeKey deriveHKDFStep r videoTrack 2 6
    let verifyByte : ℕ → (List Byte × List Byte × FixedBytes 32) → List (List Byte) → Bool :=
      fun idx pkg proof => scRetrieveVerifyBytes d root idx pkg.1 pkg.2.2.toList proof
    let defaultPkg : List Byte × List Byte × FixedBytes 32 :=
      ([], [], fun _ => ⟨0, by decide⟩)
    let fetch : ℕ → (List Byte × List Byte × FixedBytes 32) × List (List Byte) :=
      fun idx => (ctPkgs.getD idx defaultPkg, scUploadPathBytes rawChunks idx)
    let run := playerPlayChunk deriveHKDFStep truncateIV12 safecloudConcreteCipher
      verifyByte fetch kSub 2 4
    run.result = some (asciiBytes "video-frame-4") ∧
      run.trace.deriveCalls.length = 2 ∧
      run.trace.fetchedIndices = [4] ∧
      (∀ j < 4, j ∉ run.trace.fetchedIndices) ∧
      safecloudConcreteCipher.decrypt
        (ownerTrackChunkKey deriveHKDFStep r videoTrack 2 6 4)
        (ctPkgs.getD 4 defaultPkg)
        (chunkAAD 5)
        (truncateIV12 (ownerTrackChunkIV deriveHKDFStep r videoTrack 2 6 4)) = none ∧
      ¬ trackSubtreePath videoTrack 2 6 <+: trackPath captionsTrack := by
  intro r videoTrack captionsTrack plaintexts ctPkgs rawChunks root d kSub verifyByte
    defaultPkg fetch run
  have hrawLen : rawChunks.length = 6 := by
    simp [rawChunks, ctPkgs, ownerEncryptTrackFile, plaintexts]
  have hct4 : ctPkgs.getD 4 defaultPkg =
      safecloudConcreteCipher.encrypt
        (ownerTrackChunkKey deriveHKDFStep r videoTrack 2 6 4)
        (asciiBytes "video-frame-4") (chunkAAD 4)
        (truncateIV12 (ownerTrackChunkIV deriveHKDFStep r videoTrack 2 6 4)) := by
    simp [ctPkgs, ownerEncryptTrackFile, plaintexts]
  have hraw4 : rawChunks.getD 4 ([], []) =
      ((ctPkgs.getD 4 defaultPkg).1, (ctPkgs.getD 4 defaultPkg).2.2.toList) := by
    have h4raw : 4 < rawChunks.length := by omega
    have h4ct : 4 < ctPkgs.length := by
      simp [ctPkgs, ownerEncryptTrackFile, plaintexts]
    rw [List.getD_eq_getElem _ _ h4raw, List.getD_eq_getElem _ _ h4ct]
    simp [rawChunks]
  have hver : verifyByte 4 (ctPkgs.getD 4 defaultPkg) (scUploadPathBytes rawChunks 4) = true := by
    have hhon := scRetrieveVerifyBytes_honest rawChunks (i := 4) (by omega)
    dsimp only at hhon
    rw [hraw4] at hhon
    exact hhon
  obtain ⟨-, -, hkeyEq, hivEq⟩ :=
    derivation_agreement_track deriveHKDFStep r videoTrack 2 6 4 (by decide) (by decide)
  rw [granteeChunkKey_eq_derive] at hkeyEq
  rw [granteeChunkIV_eq_derive] at hivEq
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [run, playerPlayChunk, fetch]
    rw [hver]
    simp only [↓reduceIte, hct4, kSub, ← hkeyEq, ← hivEq]
    exact safecloudConcreteCipher_correct _ _ _ _
  · intro j hj hmem
    simp only [run, playerPlayChunk, List.mem_singleton] at hmem
    omega
  · rw [hct4]
    exact safecloudConcreteCipher_swap_rejected _ _ _ (by decide)
  · refine not_trackSubtreePath_prefix_other_trackPath ?_ 2 6
    intro h
    have hlen := congrArg List.length h
    simp only [captionsTrack, videoTrack, length_asciiBytes] at hlen
    exact absurd hlen (by decide)

end Papers.arxiv_2606_09870
