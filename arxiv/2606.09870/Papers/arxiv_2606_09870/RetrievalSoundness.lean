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
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import Papers.arxiv_2606_09870.BlindVerifiability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import Mathlib.Data.List.GetD

/-!
# Safecloud Retrieval Soundness and Three Parallel Trees

This module formalizes Section 4 (Three Parallel Trees over One Path and Theorem 4
`\label{thm:retrieval}`, `main.tex:404-435`) of Gregory Magarshak, *Safecloud: A Distributed,
Encrypted Storage Cloud for Streaming* (`arXiv:2606.09870`):

- **Safecloud domain-separated Merkle tree (`main.tex:426-435`)**: leaves `H(0x00 || CID_i)` and
  internal nodes `H(0x01 || left || right)`, with explicit domain separation
  (`scLeafInput_ne_scNodeInput`), honest-opening completeness (`scRetrieveVerify_honest`),
  deterministic two-stage collision extraction (`extractRetrievalCollision`), and plain
  polynomial-time certificates mirroring `CslibFrontier.Crypto.Computational.MerkleTree`.
- **Theorem 4 (Retrieval soundness, `thm:retrieval`, `main.tex:416-435`)**: proved under
  `Cslib.Crypto.HashFamily H` in two computational formulations:
  1. `retrieval_soundness_binding`: no uniform strict PPT adversary opens any position `i` of a
     Merkle root `ρ` to two distinct ciphertexts `ct₁ ≠ ct₂` except with negligible probability.
  2. `retrieval_soundness_upload`: no uniform strict PPT adversary outputs an uploaded chunk list
     `chunks`, an index `i < chunks.length`, and a forged `(ct', path')` with `ct' ≠ chunks[i]`
     accepted against `scUploadRoot H k chunks` except with negligible probability.
- **Concrete SHA-256 byte-level Merkle verifier**: `scMerkleRootBytes`, `scMerklePathBytes`,
  `scRetrieveVerifyBytes`, and completeness `scRetrieveVerifyBytes_honest` over `SHA2.sha256Bytes`
  and `chunkCIDBytes`.
- **Three parallel trees over one navigation path (`§4`, `main.tex:404-415`)**: `NavigationPath`
  and `navigation_path_coherent` linking the Merkle tree, encryption tree, and access tree.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Domain-Separated Safecloud Merkle Tree (`main.tex:426-435`) -/

/-- Leaf domain-separation byte `0x00` (`main.tex:427`). -/
def scLeafTagByte : Byte := ⟨0x00, by decide⟩

/-- Internal-node domain-separation byte `0x01` (`main.tex:428`). -/
def scNodeTagByte : Byte := ⟨0x01, by decide⟩

/-- Leaf domain-separation 8-bit prefix `0x00` (`main.tex:427`). -/
def scLeafTagBits : List Bool := byteBitsBE scLeafTagByte

/-- Internal-node domain-separation 8-bit prefix `0x01` (`main.tex:428`). -/
def scNodeTagBits : List Bool := byteBitsBE scNodeTagByte

/-- Leaf hash preimage `0x00 || cid` (`main.tex:427`). -/
def scLeafInput (cid : List Bool) : List Bool :=
  scLeafTagBits ++ cid

/-- Internal-node hash preimage `0x01 || left || right` (`main.tex:428`). -/
def scNodeInput (left right : List Bool) : List Bool :=
  scNodeTagBits ++ left ++ right

/-- The `0x00` leaf tag and `0x01` internal-node tag are distinct 8-bit prefixes. -/
theorem scLeafTagBits_ne_scNodeTagBits : scLeafTagBits ≠ scNodeTagBits := by
  decide

/-- The leaf domain-separation tag has exact bit length `8`. -/
theorem length_scLeafTagBits : scLeafTagBits.length = 8 := by
  decide

/-- The internal-node domain-separation tag has exact bit length `8`. -/
theorem length_scNodeTagBits : scNodeTagBits.length = 8 := by
  decide

/-- **Domain separation between leaves and internal nodes (`main.tex:427-428`)**: no leaf hash input
`0x00 || cid` ever equals an internal-node hash input `0x01 || left || right`. -/
theorem scLeafInput_ne_scNodeInput (cid left right : List Bool) :
    scLeafInput cid ≠ scNodeInput left right := by
  intro h
  unfold scLeafInput scNodeInput at h
  rw [List.append_assoc] at h
  have hlen : scLeafTagBits.length = scNodeTagBits.length := by
    rw [length_scLeafTagBits, length_scNodeTagBits]
  exact scLeafTagBits_ne_scNodeTagBits (List.append_inj h hlen).1

/-- Leaf hash input `0x00 || cid` is unconditionally injective in `cid`. -/
theorem scLeafInput_injective : Function.Injective scLeafInput := by
  intro c₁ c₂ h
  exact List.append_cancel_left h

/-- Internal-node hash input `0x01 || left || right` is injective whenever the left digests have
equal length (in particular, when every hash digest has fixed length `ℓ`). -/
theorem scNodeInput_injective_of_length_eq {l₁ r₁ l₂ r₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : scNodeInput l₁ r₁ = scNodeInput l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  unfold scNodeInput at h
  rw [List.append_assoc, List.append_assoc] at h
  exact List.append_inj (List.append_cancel_left h) hl

section BitMerkle

variable (H : List Bool → List Bool → List Bool) (k : List Bool)

/-- Hashed leaf level of Safecloud's Merkle tree over chunk CIDs `cids`, padded to
`2 ^ Nat.clog 2 cids.length` leaves with `[]` (`main.tex:426-428`). -/
def scLeafLevel (cids : List (List Bool)) : List (List Bool) :=
  (List.range (2 ^ Nat.clog 2 cids.length)).map fun i => H k (scLeafInput (cids.getD i []))

/-- Parent level of Safecloud's Merkle tree: node `i` hashes `0x01 || left || right`. -/
def scParents (level : List (List Bool)) : List (List Bool) :=
  (List.range (level.length / 2)).map fun i =>
    H k (scNodeInput (level.getD (2 * i) []) (level.getD (2 * i + 1) []))

/-- Level `j` of Safecloud's Merkle tree over `cids`, counting up from hashed leaves at `j = 0`. -/
def scLevel (cids : List (List Bool)) (j : ℕ) : List (List Bool) :=
  (scParents H k)^[j] (scLeafLevel H k cids)

/-- The public Merkle root `ρ` committed in the manifest over ordered chunk CIDs `cids`
(`main.tex:426-428`). -/
def scMerkleRoot (cids : List (List Bool)) : List Bool :=
  (scLevel H k cids (Nat.clog 2 cids.length)).headD []

/-- One step generating a Safecloud Merkle authentication path. -/
def scMerklePathStep (state : List (List Bool) × ℕ × List (List Bool)) :
    List (List Bool) × ℕ × List (List Bool) :=
  let (level, pos, path) := state
  (scParents H k level, pos / 2, path ++ [level.getD (merkleSibling pos) []])

/-- Authentication path of chunk position `i` from leaf up to the Merkle root. -/
def scMerklePath (cids : List (List Bool)) (i : ℕ) : List (List Bool) :=
  ((scMerklePathStep H k)^[Nat.clog 2 cids.length] (scLeafLevel H k cids, i, [])).2.2

/-- One upward hashing step during Safecloud Merkle proof verification, recording each hash
preimage (`0x01 || node || sibling` for even positions, `0x01 || sibling || node` for odd). -/
def scMerkleInputsStep (state : List (List Bool) × ℕ) (sibling : List Bool) :
    List (List Bool) × ℕ :=
  let node := H k (state.1.headD [])
  ((if state.2 % 2 = 0 then scNodeInput node sibling else scNodeInput sibling node) ::
    state.1, state.2 / 2)

/-- Hash preimages met along an opening of leaf `cid` at position `i` with `path`, ordered from
the root's preimage down to `scLeafInput cid`. -/
def scMerkleInputs (cid : List Bool) (i : ℕ) (path : List (List Bool)) : List (List Bool) :=
  (path.foldl (scMerkleInputsStep H k) ([scLeafInput cid], i)).1

/-- Root recomputed from `cid` at position `i` along authentication path `path`. -/
def scMerkleRootOfPath (cid : List Bool) (i : ℕ) (path : List (List Bool)) : List Bool :=
  H k ((scMerkleInputs H k cid i path).headD [])

/-- Safecloud Merkle proof verifier for a leaf `cid` at position `i` against committed depth `d`
and root `root`. -/
def scMerkleVerify (d : ℕ) (root : List Bool) (i : ℕ) (cid : List Bool)
    (path : List (List Bool)) : Bool :=
  path.length == d && decide (i < 2 ^ d) && path.all (fun s => s.length == root.length) &&
    scMerkleRootOfPath H k cid i path == root

/-- Safecloud full chunk retrieval verifier (`thm:retrieval`, `main.tex:418-434`): compute
`CID_i = chunkCID H k ct` from the returned authenticated ciphertext `ct` and verify the Merkle
proof against the manifest's committed `(d, root)` at position `i`. -/
def scRetrieveVerify (d : ℕ) (root : List Bool) (i : ℕ) (ct : List Bool)
    (path : List (List Bool)) : Bool :=
  scMerkleVerify H k d root i (chunkCID H k ct) path

/-- Ordered chunk CIDs computed at upload from authenticated ciphertexts `chunks`. -/
def scChunkCIDs (chunks : List (List Bool)) : List (List Bool) :=
  chunks.map (chunkCID H k)

/-- Public Merkle root `ρ` committed in the manifest at upload for authenticated ciphertexts
`chunks`. -/
def scUploadRoot (chunks : List (List Bool)) : List Bool :=
  scMerkleRoot H k (scChunkCIDs H k chunks)

/-- Honest authentication path for chunk `i` computed at upload. -/
def scUploadPath (chunks : List (List Bool)) (i : ℕ) : List (List Bool) :=
  scMerklePath H k (scChunkCIDs H k chunks) i

/-- Deterministic Merkle collision extractor: scans the two openings' hash inputs from the root
down and returns the first differing pair. -/
def extractSCMerkleCollision (cid₁ cid₂ : List Bool) (i : ℕ) (path₁ path₂ : List (List Bool)) :
    List Bool × List Bool :=
  (((scMerkleInputs H k cid₁ i path₁).zip (scMerkleInputs H k cid₂ i path₂)).find?
    (fun p => p.1 != p.2)).getD ([], [])

/-- Two-stage deterministic retrieval collision extractor (`main.tex:428-434`): if `ct₁` and `ct₂`
already collide under `H k` (CID collision), return `(ct₁, ct₂)`; otherwise extract the Merkle
tree hash collision from their distinct CIDs. -/
def extractRetrievalCollision (ct₁ ct₂ : List Bool) (i : ℕ) (path₁ path₂ : List (List Bool)) :
    List Bool × List Bool :=
  if H k ct₁ == H k ct₂ then
    (ct₁, ct₂)
  else
    extractSCMerkleCollision H k (chunkCID H k ct₁) (chunkCID H k ct₂) i path₁ path₂

variable {H k}

/-- Verification checks of `scMerkleVerify` expressed as a proposition. -/
theorem scMerkleVerify_eq_true_iff {d : ℕ} {root : List Bool} {i : ℕ} {cid : List Bool}
    {path : List (List Bool)} :
    scMerkleVerify H k d root i cid path = true ↔
      path.length = d ∧ i < 2 ^ d ∧ (∀ s ∈ path, s.length = root.length) ∧
        scMerkleRootOfPath H k cid i path = root := by
  simp only [scMerkleVerify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    and_assoc]

/-- The leaf level has `2 ^ Nat.clog 2 cids.length` hashed leaves. -/
theorem length_scLeafLevel (cids : List (List Bool)) :
    (scLeafLevel H k cids).length = 2 ^ Nat.clog 2 cids.length := by
  simp [scLeafLevel]

/-- Each parent level has half as many nodes as the level below. -/
theorem length_scParents (level : List (List Bool)) :
    (scParents H k level).length = level.length / 2 := by
  simp [scParents]

private theorem getD_scParents {level : List (List Bool)} {i : ℕ} (hi : i < level.length / 2) :
    (scParents H k level).getD i [] =
      H k (scNodeInput (level.getD (2 * i) []) (level.getD (2 * i + 1) [])) := by
  rw [List.getD_eq_getElem _ _ (by simpa [length_scParents] using hi)]
  simp [scParents]

/-- Level `j` of Safecloud's Merkle tree has `2 ^ d / 2 ^ j` nodes. -/
theorem length_scLevel (cids : List (List Bool)) (j : ℕ) :
    (scLevel H k cids j).length = 2 ^ Nat.clog 2 cids.length / 2 ^ j := by
  induction j with
  | zero => simp [scLevel, length_scLeafLevel]
  | succ j ih =>
    rw [scLevel, Function.iterate_succ_apply', ← scLevel, length_scParents, ih,
      Nat.div_div_eq_div_mul, ← pow_succ]

private theorem scLevel_succ (cids : List (List Bool)) (j : ℕ) :
    scLevel H k cids (j + 1) = scParents H k (scLevel H k cids j) := by
  rw [scLevel, Function.iterate_succ_apply', ← scLevel]

private theorem scMerklePathStep_iterate (cids : List (List Bool)) (i j : ℕ) :
    (scMerklePathStep H k)^[j] (scLeafLevel H k cids, i, []) =
      (scLevel H k cids j, i / 2 ^ j, (List.range j).map fun t =>
        (scLevel H k cids t).getD (merkleSibling (i / 2 ^ t)) []) := by
  induction j with
  | zero => simp [scLevel]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [scMerklePathStep, scLevel_succ, Nat.div_div_eq_div_mul, ← pow_succ,
      List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem scMerklePath_eq (cids : List (List Bool)) (i : ℕ) :
    scMerklePath H k cids i = (List.range (Nat.clog 2 cids.length)).map fun t =>
      (scLevel H k cids t).getD (merkleSibling (i / 2 ^ t)) [] := by
  rw [scMerklePath, scMerklePathStep_iterate]

/-- An honest Safecloud authentication path has length `Nat.clog 2 cids.length`. -/
theorem length_scMerklePath (cids : List (List Bool)) (i : ℕ) :
    (scMerklePath H k cids i).length = Nat.clog 2 cids.length := by
  simp [scMerklePath_eq]

private theorem length_of_mem_scLeafLevel {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {cids : List (List Bool)} {y : List Bool} (hy : y ∈ scLeafLevel H k cids) :
    y.length = ℓ := by
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  exact hlen _

private theorem length_of_mem_scParents {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {level : List (List Bool)} {y : List Bool} (hy : y ∈ scParents H k level) :
    y.length = ℓ := by
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  exact hlen _

private theorem length_of_mem_scLevel {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {cids : List (List Bool)} {j : ℕ} {y : List Bool} (hy : y ∈ scLevel H k cids j) :
    y.length = ℓ := by
  cases j with
  | zero => exact length_of_mem_scLeafLevel hlen hy
  | succ j =>
    rw [scLevel_succ] at hy
    exact length_of_mem_scParents hlen hy

private theorem length_scMerkleRoot {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    (cids : List (List Bool)) : (scMerkleRoot H k cids).length = ℓ := by
  have hpos : 0 < (scLevel H k cids (Nat.clog 2 cids.length)).length := by
    rw [length_scLevel, Nat.div_self (Nat.two_pow_pos _)]
    exact Nat.one_pos
  rw [scMerkleRoot, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_eq_getElem hpos, Option.getD_some]
  exact length_of_mem_scLevel hlen (List.getElem_mem hpos)

private theorem length_of_mem_scMerklePath {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {cids : List (List Bool)} {i : ℕ} (hi : i < 2 ^ Nat.clog 2 cids.length) {s : List Bool}
    (hs : s ∈ scMerklePath H k cids i) : s.length = ℓ := by
  rw [scMerklePath_eq] at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range] at ht
  set d := Nat.clog 2 cids.length
  have hlevel : (scLevel H k cids t).length = 2 * 2 ^ (d - t - 1) := by
    rw [length_scLevel, ← pow_succ', show d - t - 1 + 1 = d - t by omega,
      Nat.pow_div (by omega) (by norm_num)]
  have hpos : i / 2 ^ t < 2 * 2 ^ (d - t - 1) := by
    rw [← pow_succ', show d - t - 1 + 1 = d - t by omega, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add, show d - t + t = d by omega]
    exact hi
  have hsib : merkleSibling (i / 2 ^ t) < (scLevel H k cids t).length := by
    rw [hlevel]
    generalize i / 2 ^ t = p at hpos ⊢
    generalize 2 ^ (d - t - 1) = f at hpos ⊢
    unfold merkleSibling
    split <;> omega
  rw [List.getD_eq_getElem _ _ hsib]
  exact length_of_mem_scLevel hlen (List.getElem_mem hsib)

private theorem scMerkleInputs_append (cid : List Bool) (i : ℕ) (path : List (List Bool))
    (sibling : List Bool) :
    (path ++ [sibling]).foldl (scMerkleInputsStep H k) ([scLeafInput cid], i) =
      scMerkleInputsStep H k (path.foldl (scMerkleInputsStep H k) ([scLeafInput cid], i))
        sibling :=
  List.foldl_concat _ _ _ _

private theorem snd_foldl_scMerkleInputsStep (cid : List Bool) (i : ℕ) (path : List (List Bool)) :
    (path.foldl (scMerkleInputsStep H k) ([scLeafInput cid], i)).2 = i / 2 ^ path.length := by
  induction path using List.reverseRecOn with
  | nil => simp
  | append_singleton path sibling ih =>
    rw [scMerkleInputs_append]
    simp only [scMerkleInputsStep, ih, List.length_append, List.length_singleton,
      Nat.div_div_eq_div_mul, ← pow_succ]

private theorem hash_head_scMerkleInputs_take (cids : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 cids.length) (j : ℕ) (hj : j ≤ Nat.clog 2 cids.length) :
    H k ((((scMerklePath H k cids i).take j).foldl (scMerkleInputsStep H k)
      ([scLeafInput (cids.getD i [])], i)).1.headD []) =
      (scLevel H k cids j).getD (i / 2 ^ j) [] := by
  induction j with
  | zero =>
    have hlt : i < (scLeafLevel H k cids).length := by simpa [length_scLeafLevel] using hi
    simp only [List.take_zero, List.foldl_nil, List.headD_cons, scLevel,
      Function.iterate_zero, id, pow_zero, Nat.div_one]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [scLeafLevel, List.getElem_map, List.getElem_range]
  | succ j ih =>
    have hpath : j < (scMerklePath H k cids i).length := by
      simpa [length_scMerklePath] using hj
    rw [List.take_succ_eq_append_getElem hpath, scMerkleInputs_append]
    have hsnd := snd_foldl_scMerkleInputsStep (H := H) (k := k) (cids.getD i []) i
      ((scMerklePath H k cids i).take j)
    rw [List.length_take_of_le hpath.le] at hsnd
    simp only [scMerkleInputsStep, List.headD_cons, hsnd, ih (Nat.le_of_succ_le hj)]
    have hsib : (scMerklePath H k cids i)[j] =
        (scLevel H k cids j).getD (merkleSibling (i / 2 ^ j)) [] := by
      simp [scMerklePath_eq]
    rw [hsib, scLevel_succ]
    have hq : i / 2 ^ (j + 1) < (scLevel H k cids j).length / 2 := by
      rw [length_scLevel, Nat.div_div_eq_div_mul, ← pow_succ]
      exact Nat.div_lt_div_of_lt_of_dvd (pow_dvd_pow 2 (by omega)) hi
    rw [getD_scParents hq, pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ j) with hp | hp
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j := by omega
      simp only [hp, ↓reduceIte, merkleSibling, h1]
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j - 1 := by omega
      have h2 : 2 * (i / 2 ^ j / 2) + 1 = i / 2 ^ j := by omega
      rw [h2, h1]
      simp only [hp, one_ne_zero, ↓reduceIte, merkleSibling]

/-- **Correctness of Safecloud Merkle openings**: opening leaf `i < 2 ^ d` with its honest path
recomputes `scMerkleRoot`. -/
theorem scMerkleRootOfPath_scMerklePath (cids : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 cids.length) :
    scMerkleRootOfPath H k (cids.getD i []) i (scMerklePath H k cids i) =
      scMerkleRoot H k cids := by
  have h := hash_head_scMerkleInputs_take (H := H) (k := k) cids hi _ le_rfl
  rw [← length_scMerklePath (H := H) (k := k) cids i, List.take_length] at h
  rw [scMerkleRootOfPath, scMerkleInputs, h, scMerkleRoot, length_scMerklePath,
    Nat.div_eq_of_lt hi, List.headD_eq_getD]

/-- **Completeness of `scMerkleVerify`**: every honest opening passes verification when all digests
of `H k` have fixed length `ℓ`. -/
theorem scMerkleVerify_scMerklePath {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    (cids : List (List Bool)) {i : ℕ} (hi : i < 2 ^ Nat.clog 2 cids.length) :
    scMerkleVerify H k (Nat.clog 2 cids.length) (scMerkleRoot H k cids) i (cids.getD i [])
      (scMerklePath H k cids i) = true :=
  scMerkleVerify_eq_true_iff.mpr ⟨length_scMerklePath cids i, hi, fun _ hs => by
    rw [length_of_mem_scMerklePath hlen hi hs, length_scMerkleRoot hlen],
    scMerkleRootOfPath_scMerklePath cids hi⟩

/-- **Completeness of Safecloud retrieval verification**: every chunk `chunks.getD i []` with
`i < chunks.length` passes `scRetrieveVerify` against the upload root `scUploadRoot H k chunks`
with its honest proof `scUploadPath H k chunks i`. -/
theorem scRetrieveVerify_honest {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    (chunks : List (List Bool)) {i : ℕ} (hi : i < chunks.length) :
    scRetrieveVerify H k (Nat.clog 2 chunks.length) (scUploadRoot H k chunks) i
      (chunks.getD i []) (scUploadPath H k chunks i) = true := by
  have hcidLen : (scChunkCIDs H k chunks).length = chunks.length := by
    simp [scChunkCIDs]
  have hiPow : i < 2 ^ Nat.clog 2 (scChunkCIDs H k chunks).length := by
    rw [hcidLen]
    exact lt_of_lt_of_le hi (Nat.le_pow_clog (by decide) _)
  have hget : (scChunkCIDs H k chunks).getD i [] = chunkCID H k (chunks.getD i []) := by
    rw [List.getD_eq_getElem _ _ (by rwa [hcidLen]), List.getD_eq_getElem _ _ hi]
    simp [scChunkCIDs]
  unfold scRetrieveVerify scUploadRoot scUploadPath
  rw [← hcidLen, ← hget]
  exact scMerkleVerify_scMerklePath hlen (scChunkCIDs H k chunks) hiPow

/-! ### Deterministic Collision Extraction for Safecloud Retrieval -/

private def SCScanFinds (H : List Bool → List Bool → List Bool) (k : List Bool)
    (inputs₁ inputs₂ : List (List Bool)) : Prop :=
  H k (inputs₁.headD []) = H k (inputs₂.headD []) →
    ∃ x₁ x₂, (inputs₁.zip inputs₂).find? (fun p => p.1 != p.2) = some (x₁, x₂) ∧
      H k x₁ = H k x₂

private theorem scScanFinds_cons {inputs₁ inputs₂ : List (List Bool)} {a b : List Bool}
    (h : SCScanFinds H k inputs₁ inputs₂)
    (hab : a = b → H k (inputs₁.headD []) = H k (inputs₂.headD [])) :
    SCScanFinds H k (a :: inputs₁) (b :: inputs₂) := by
  intro hhash
  rw [List.headD_cons, List.headD_cons] at hhash
  rw [List.zip_cons_cons, List.find?_cons]
  by_cases hab' : a = b
  · subst hab'
    simp only [bne_self_eq_false]
    exact h (hab rfl)
  · simp only [bne_iff_ne.mpr hab']
    exact ⟨a, b, rfl, hhash⟩

private theorem scScanFinds_step {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {inputs₁ inputs₂ : List (List Bool)} {i : ℕ} (h : SCScanFinds H k inputs₁ inputs₂)
    {sibling₁ sibling₂ : List Bool} (hs₁ : sibling₁.length = ℓ) (hs₂ : sibling₂.length = ℓ) :
    SCScanFinds H k (scMerkleInputsStep H k (inputs₁, i) sibling₁).1
      (scMerkleInputsStep H k (inputs₂, i) sibling₂).1 := by
  unfold scMerkleInputsStep
  split_ifs
  · refine scScanFinds_cons h fun hab => ?_
    have hnl : (H k (inputs₁.headD [])).length = (H k (inputs₂.headD [])).length := by
      rw [hlen, hlen]
    exact (scNodeInput_injective_of_length_eq hnl hab).1
  · refine scScanFinds_cons h fun hab => ?_
    have hsl : sibling₁.length = sibling₂.length := hs₁.trans hs₂.symm
    exact (scNodeInput_injective_of_length_eq hsl hab).2

private theorem scScanFinds_foldl {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {inputs₁ inputs₂ : List (List Bool)} {i : ℕ} (h : SCScanFinds H k inputs₁ inputs₂)
    (path₁ path₂ : List (List Bool)) (hplen : path₁.length = path₂.length)
    (hs₁ : ∀ s ∈ path₁, s.length = ℓ) (hs₂ : ∀ s ∈ path₂, s.length = ℓ) :
    SCScanFinds H k (path₁.foldl (scMerkleInputsStep H k) (inputs₁, i)).1
      (path₂.foldl (scMerkleInputsStep H k) (inputs₂, i)).1 := by
  induction path₁ generalizing path₂ inputs₁ inputs₂ i with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hplen.symm
    exact h
  | cons s₁ path₁ ih =>
    cases path₂ with
    | nil => simp at hplen
    | cons s₂ path₂ =>
      exact ih
        (scScanFinds_step hlen h (hs₁ s₁ List.mem_cons_self) (hs₂ s₂ List.mem_cons_self))
        path₂ (Nat.succ.inj hplen)
        (fun s hs => hs₁ s (List.mem_cons_of_mem _ hs))
        (fun s hs => hs₂ s (List.mem_cons_of_mem _ hs))

/-- Two accepted Safecloud Merkle openings of the same position to distinct CIDs yield a hash
collision of `H k`, extracted deterministically by `extractSCMerkleCollision`. -/
theorem isCollision_extractSCMerkleCollision {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {d : ℕ} {root : List Bool} {i : ℕ} {cid₁ cid₂ : List Bool} {path₁ path₂ : List (List Bool)}
    (n : ℕ) (h₁ : scMerkleVerify H k d root i cid₁ path₁ = true)
    (h₂ : scMerkleVerify H k d root i cid₂ path₂ = true) (hne : cid₁ ≠ cid₂) :
    isCollision H (fun _ _ => true) n k
      (extractSCMerkleCollision H k cid₁ cid₂ i path₁ path₂).1
      (extractSCMerkleCollision H k cid₁ cid₂ i path₁ path₂).2 = true := by
  obtain ⟨hplen₁, -, hslen₁, hroot₁⟩ := scMerkleVerify_eq_true_iff.mp h₁
  obtain ⟨hplen₂, -, hslen₂, hroot₂⟩ := scMerkleVerify_eq_true_iff.mp h₂
  have hrootLen : root.length = ℓ := by rw [← hroot₁, scMerkleRootOfPath, hlen]
  have hleafNe : scLeafInput cid₁ ≠ scLeafInput cid₂ := fun heq => hne (scLeafInput_injective heq)
  have hbase : SCScanFinds H k [scLeafInput cid₁] [scLeafInput cid₂] :=
    fun hhash => ⟨scLeafInput cid₁, scLeafInput cid₂, by simp [hleafNe], hhash⟩
  obtain ⟨x₁, x₂, hfind, hhash⟩ := scScanFinds_foldl (i := i) hlen hbase path₁ path₂
    (hplen₁.trans hplen₂.symm)
    (fun s hs => (hslen₁ s hs).trans hrootLen)
    (fun s hs => (hslen₂ s hs).trans hrootLen)
    (hroot₁.trans hroot₂.symm)
  have hne' : x₁ ≠ x₂ := by simpa using List.find?_some hfind
  rw [extractSCMerkleCollision, scMerkleInputs, scMerkleInputs, hfind, Option.getD_some]
  simp [isCollision, hne', hhash]

/-- **Two-stage deterministic retrieval binding (`thm:retrieval`, `main.tex:426-435`)**: if two
distinct ciphertexts `ct₁ ≠ ct₂` both pass `scRetrieveVerify` at the same position `i` against the
same `(d, root)`, then `extractRetrievalCollision` returns a genuine collision in `H k` (either a
CID hash collision `H k ct₁ = H k ct₂` or an extracted Merkle-tree hash collision). -/
theorem isCollision_extractRetrievalCollision {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ)
    {d : ℕ} {root : List Bool} {i : ℕ} {ct₁ ct₂ : List Bool} {path₁ path₂ : List (List Bool)}
    (n : ℕ) (h₁ : scRetrieveVerify H k d root i ct₁ path₁ = true)
    (h₂ : scRetrieveVerify H k d root i ct₂ path₂ = true) (hne : ct₁ ≠ ct₂) :
    isCollision H (fun _ _ => true) n k
      (extractRetrievalCollision H k ct₁ ct₂ i path₁ path₂).1
      (extractRetrievalCollision H k ct₁ ct₂ i path₁ path₂).2 = true := by
  unfold extractRetrievalCollision
  by_cases hH : H k ct₁ = H k ct₂
  · simp [hH, isCollision, hne]
  · have hcidNe : chunkCID H k ct₁ ≠ chunkCID H k ct₂ := fun heq =>
      hH ((chunkCID_eq_iff H k ct₁ ct₂).mp heq)
    simp only [beq_eq_false_iff_ne.mpr hH, Bool.false_eq_true, ↓reduceIte]
    exact isCollision_extractSCMerkleCollision hlen n h₁ h₂ hcidNe

end BitMerkle

/-! ### Polynomial-Time Certificates for Safecloud Merkle Operations -/

section SCPolyTime

variable {H : List Bool → List Bool → List Bool} {γ : Type} {encIn : γ ↪ List Bool}

private theorem pow_clog_two_le_sc (L : ℕ) : 2 ^ Nat.clog 2 L ≤ 2 * L + 1 := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · exact (Nat.pow_clog_le_mul (by norm_num) hL).trans (Nat.le_succ _)

private def SCLevelInv (key : List Bool) (L : ℕ) (level : List (List Bool)) : Prop :=
  (∀ y ∈ level, y.length = key.length) ∧ level.length ≤ 2 ^ Nat.clog 2 L

private theorem scLevelInv_leaf (hlen : ∀ k x, (H k x).length = k.length)
    (key : List Bool) (cids : List (List Bool)) :
    SCLevelInv key cids.length (scLeafLevel H key cids) :=
  ⟨fun _ hy => length_of_mem_scLeafLevel (hlen key) hy, (length_scLeafLevel cids).le⟩

private theorem SCLevelInv.parents {key : List Bool} {L : ℕ} {level : List (List Bool)}
    (h : SCLevelInv key L level) (hlen : ∀ k x, (H k x).length = k.length) :
    SCLevelInv key L (scParents H key level) :=
  ⟨fun _ hy => length_of_mem_scParents (hlen key) hy,
    (length_scParents level).le.trans ((Nat.div_le_self _ _).trans h.2)⟩

private theorem length_encList_scLevel_le {L : ℕ} {key : List Bool} {level : List (List Bool)}
    (hy : ∀ y ∈ level, y.length ≤ key.length) (hL : level.length ≤ 2 ^ Nat.clog 2 L) :
    (encList encBits level).length ≤ (2 * L + 1) * (2 * key.length + 1) :=
  (length_encList_le encBits _ hy).trans (Nat.mul_le_mul_right _ (hL.trans (pow_clog_two_le_sc L)))

@[local fun_prop]
private theorem computableInPolyTime_scLeafInput {f : γ → List Bool}
    (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => scLeafInput (f a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend (.const scLeafTagBits) hf

@[local fun_prop]
private theorem computableInPolyTime_scNodeInput {f g : γ → List Bool}
    (hf : ComputableInPolyTime f encIn encBits) (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => scNodeInput (f a) (g a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend (.const scNodeTagBits) hf) hg

@[local fun_prop]
private theorem computableInPolyTime_scLeafLevel
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k : γ → List Bool} {cids : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcids : ComputableInPolyTime cids encIn (encList encBits)) :
    ComputableInPolyTime (fun a => scLeafLevel H (k a) (cids a)) encIn (encList encBits) := by
  polytime [scLeafLevel]

@[local fun_prop]
private theorem computableInPolyTime_scParents
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    {k : γ → List Bool} {level : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encBits)
    (hlevel : ComputableInPolyTime level encIn (encList encBits)) :
    ComputableInPolyTime (fun a => scParents H (k a) (level a)) encIn (encList encBits) := by
  dsimp only [scParents]
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime)
  polytime

private theorem computableInPolyTime_scMerklePathStep
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × (List (List Bool) × ℕ × List (List Bool)) =>
        scMerklePathStep H p.1 p.2)
      (encPair encBits (encPair (encList encBits) (encPair encUnary (encList encBits))))
      (encPair (encList encBits) (encPair encUnary (encList encBits))) := by
  polytime [scMerklePathStep, merkleSibling]

/-- Computing a Safecloud Merkle authentication path is plain polynomial-time whenever `H` is
polynomial-time and outputs `k.length`-bit digests. -/
theorem computableInPolyTime_scMerklePath
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × List (List Bool) × ℕ => scMerklePath H p.1 p.2.1 p.2.2)
      (encPair encBits (encPair (encList encBits) encUnary)) (encList encBits) := by
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encPair encBits (encPair (encList encBits) encUnary))
    (par := fun p : List Bool × List (List Bool) × ℕ => p.1)
    (count := fun p => Nat.clog 2 p.2.1.length)
    (init := fun p => (scLeafLevel H p.1 p.2.1, p.2.2, []))
    (step := fun k state => scMerklePathStep H k state)
    (by polytime) (by polytime) (by polytime) (computableInPolyTime_scMerklePathStep hH)
    (fun p j state => SCLevelInv p.1 p.2.1.length state.1 ∧ state.2.1 ≤ p.2.2 ∧
      (∀ y ∈ state.2.2, y.length ≤ p.1.length) ∧ state.2.2.length ≤ j)
    (fun p => ⟨scLevelInv_leaf hlen p.1 p.2.1, le_rfl, by simp, by simp⟩)
    (fun p j state _ hinv => ⟨hinv.1.parents hlen,
      (Nat.div_le_self _ _).trans hinv.2.1,
      by
        intro y hy
        simp only [scMerklePathStep, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hinv.2.2.1 y hy
        · rcases List.getD_mem_or state.1 (merkleSibling state.2.1) [] with hmem | hnil
          · exact (hinv.1.1 _ hmem).le
          · simp only [hnil, List.length_nil, zero_le],
      by simpa [scMerklePathStep] using hinv.2.2.2⟩)
    (size := fun p => 3 * ((2 * p.2.1.length + 1) * (2 * p.1.length + 1)) + 2 * p.2.2 + 2)
    (by growth_poly) ?_).1
  · exact (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hiter)
  · intro p j state hj hinv
    have hlevel := length_encList_scLevel_le (fun y hy => (hinv.1.1 y hy).le) hinv.1.2
    have hpath := length_encList_scLevel_le hinv.2.2.1
      (hinv.2.2.2.trans (hj.trans (Nat.lt_pow_self (by norm_num)).le))
    simp only [encPair_apply, encUnary_apply, List.length_append, length_frame,
      List.length_replicate]
    have := hinv.2.1
    omega

@[local fun_prop]
private theorem computableInPolyTime_scMerkleInputs
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length)
    {k cid : γ → List Bool} {i : γ → ℕ} {path : γ → List (List Bool)}
    (hk : ComputableInPolyTime k encIn encBits)
    (hcid : ComputableInPolyTime cid encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hpath : ComputableInPolyTime path encIn (encList encBits)) :
    ComputableInPolyTime (fun a => scMerkleInputs H (k a) (cid a) (i a) (path a)) encIn
      (encList encBits) := by
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBits) (encL := encList encBits) (encP := encBits)
    (encB := encPair (encList encBits) encUnary)
    (init := fun a => ([scLeafInput (cid a)], i a))
    (step := fun k state sibling => scMerkleInputsStep H k state sibling)
    hk hpath (by polytime) (by polytime [scMerkleInputsStep])
    (growth := fun a => 8 * (k a).length + 8 * (encList encBits (path a)).length + 40)
    ((((PolyBounded.const 8).mul hk.polyBounded_length).add
      ((PolyBounded.const 8).mul hpath.polyBounded_length)).add (.const 40))
    (by
      intro a state sibling hmem
      have hsib : sibling.length ≤ (encList encBits (path a)).length := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : List Bool => x.length) hmem)
        exact this.trans ((sum_length_le_length_encList encBits (path a)).trans_eq' (by simp))
      have hnode := hlen (k a) (state.1.headD [])
      unfold scMerkleInputsStep
      split_ifs <;>
      · simp only [scNodeInput, encPair_apply, encBits_apply, encUnary_apply, encList_cons,
          List.length_append, length_frame, List.length_replicate, hnode, length_scNodeTagBits]
        have := Nat.div_le_self state.2 2
        omega)
  exact (ComputableInPolyTime.fst _ _).comp hfold

/-- Extracting a Safecloud Merkle collision is plain polynomial-time. -/
theorem computableInPolyTime_extractSCMerkleCollision
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) × ℕ × List (List Bool) × List (List Bool) =>
        extractSCMerkleCollision H p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encBits (encPair (encPair encBits encBits)
        (encPair encUnary (encPair (encList encBits) (encList encBits)))))
      (encPair encBits encBits) := by
  let E := encPair encBits (encPair (encPair encBits encBits)
    (encPair encUnary (encPair (encList encBits) (encList encBits))))
  have hinputs₁ : ComputableInPolyTime
      (fun p => scMerkleInputs H p.1 p.2.1.1 p.2.2.1 p.2.2.2.1) E (encList encBits) := by
    polytime
  have hinputs₂ : ComputableInPolyTime
      (fun p => scMerkleInputs H p.1 p.2.1.2 p.2.2.1 p.2.2.2.2) E (encList encBits) := by
    polytime
  have hzip := (ComputableInPolyTime.zip encBits encBits).comp (hinputs₁.prod hinputs₂)
  exact ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput (test := fun _ p => p.1 != p.2) hzip (by polytime))
    (.const ([], []))

/-- Extracting a full two-stage retrieval collision (CID or Merkle) is plain polynomial-time. -/
theorem computableInPolyTime_extractRetrievalCollision
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = k.length) :
    ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) × ℕ × List (List Bool) × List (List Bool) =>
        extractRetrievalCollision H p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encBits (encPair (encPair encBits encBits)
        (encPair encUnary (encPair (encList encBits) (encList encBits)))))
      (encPair encBits encBits) := by
  have hcidPoly := computableInPolyTime_chunkCID hH
  have hmerklePoly := computableInPolyTime_extractSCMerkleCollision hH hlen
  unfold extractRetrievalCollision
  polytime

end SCPolyTime

/-! ### Theorem 4: Retrieval Soundness (`thm:retrieval`, `main.tex:416-435`) -/

/-- Position-binding retrieval game (`thm:retrieval`, binding form): sample a uniform `n`-bit hash
key `k`, run `adversary n k` to obtain a root `ρ`, position `i`, and two chunk openings, and win if
both ciphertexts pass `scRetrieveVerify` at depth `out.first.path.length` yet differ. -/
noncomputable def retrievalBindingGame (H : List Bool → List Bool → List Bool)
    (adversary : MerkleBindingAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let out ← adversary n k
  return scRetrieveVerify H k out.first.path.length out.root out.position out.first.leaf
      out.first.path &&
    scRetrieveVerify H k out.first.path.length out.root out.position out.second.leaf
      out.second.path &&
    (out.first.leaf != out.second.leaf)

/-- Collision finder reducing `retrievalBindingGame` directly to `collisionGame H`. -/
private def retrievalBindingCollisionFinder (H : List Bool → List Bool → List Bool)
    (adversary : MerkleBindingAdversary) : CollisionFinder := fun n k => do
  let out ← adversary n k
  return extractRetrievalCollision H k out.first.leaf out.second.leaf out.position
    out.first.path out.second.path

/-- **Theorem 4, Form 1 (Position-binding retrieval soundness, `thm:retrieval`,
`main.tex:416-435`)**: under `Cslib.Crypto.HashFamily H`, no uniform strict PPT adversary can open
any position `i` of a Merkle root `ρ` to two distinct authenticated ciphertexts except with
negligible probability. -/
theorem retrieval_soundness_binding {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : MerkleBindingAdversary)
    (hadversary : IsPPT encMerkleBindingOutput adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (retrievalBindingGame H adversary n)) := by
  have hfinderPPT : IsPPT (encPair encBits encBits)
      (retrievalBindingCollisionFinder H adversary) := by
    have hpost := (computableInPolyTime_extractRetrievalCollision hH.polyTime hH.length_eq).comp
      (show ComputableInPolyTime
        (fun p : (ℕ × List Bool) × MerkleBindingOutput =>
          (p.1.2, (p.2.first.leaf, p.2.second.leaf), p.2.position, p.2.first.path,
            p.2.second.path))
        (encPair (encPair encUnary encBits) encMerkleBindingOutput) _ by fun_prop)
    exact hadversary.bind_with hpost.isPPTOn
  refine negligible_of_le (hH.collisionResistant.negligible _ hfinderPPT) fun n => ?_
  apply Game.succProbability_mono
  simp only [retrievalBindingGame, collisionGame, retrievalBindingCollisionFinder, pmf_norm,
    BitString.eval_sampleList]
  refine PMF.bind_apply_mono_on_support _ _ fun k _ =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin :
      (scRetrieveVerify H k out.first.path.length out.root out.position out.first.leaf
        out.first.path &&
       scRetrieveVerify H k out.first.path.length out.root out.position out.second.leaf
        out.second.path &&
       (out.first.leaf != out.second.leaf))
  · simp
  · obtain ⟨⟨h₁, h₂⟩, hne⟩ := by simpa only [Bool.and_eq_true] using hwin
    rw [isCollision_extractRetrievalCollision (hH.length_eq k) n h₁ h₂ (bne_iff_ne.mp hne)]

/-- Output of an upload-then-retrieve adversary (`thm:retrieval`): an uploaded sequence of
authenticated ciphertext chunks `chunks`, a target chunk index `index`, and a forged retrieval
opening `(forged.leaf, forged.path)`. -/
@[ext]
structure UploadRetrievalOutput where
  /-- Uploaded authenticated ciphertext chunks committed into `ρ = scUploadRoot H k chunks`. -/
  chunks : List (List Bool)
  /-- Retrieved chunk position `i`. -/
  index : ℕ
  /-- Forged ciphertext and Merkle authentication path returned by the storage node. -/
  forged : MerkleOpening (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical polynomial-time encoding of `UploadRetrievalOutput` (with `index` in unary). -/
def encUploadRetrievalOutput : UploadRetrievalOutput ↪ List Bool :=
  encOfEquiv
    { toFun out := ((out.chunks, out.index), out.forged)
      invFun | ((chunks, index), forged) => ⟨chunks, index, forged⟩
      left_inv _ := rfl
      right_inv | ((_, _), _) => rfl }
    (encPair (encPair (encList encBits) encUnary) encMerkleOpening)

private theorem encUploadRetrievalOutput_fields_polyTime :
    ComputableInPolyTime
      (fun out : UploadRetrievalOutput => ((out.chunks, out.index), out.forged))
      encUploadRetrievalOutput
      (encPair (encPair (encList encBits) encUnary) encMerkleOpening) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop]
private theorem encUploadRetrievalOutput_chunks_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → UploadRetrievalOutput} (h : ComputableInPolyTime g encIn encUploadRetrievalOutput) :
    ComputableInPolyTime (fun a => (g a).chunks) encIn (encList encBits) :=
  encUploadRetrievalOutput_fields_polyTime.fst'.fst'.comp h

@[local fun_prop]
private theorem encUploadRetrievalOutput_index_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → UploadRetrievalOutput} (h : ComputableInPolyTime g encIn encUploadRetrievalOutput) :
    ComputableInPolyTime (fun a => (g a).index) encIn encUnary :=
  encUploadRetrievalOutput_fields_polyTime.fst'.snd'.comp h

@[local fun_prop]
private theorem encUploadRetrievalOutput_forged_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → UploadRetrievalOutput} (h : ComputableInPolyTime g encIn encUploadRetrievalOutput) :
    ComputableInPolyTime (fun a => (g a).forged) encIn encMerkleOpening :=
  encUploadRetrievalOutput_fields_polyTime.snd'.comp h

/-- Upload-then-retrieve adversary producing `(chunks, i, (ct', path'))`. -/
abbrev UploadRetrievalAdversary := ℕ → List Bool → ProbComp UploadRetrievalOutput

/-- Upload-commitment retrieval game (`thm:retrieval`, `main.tex:416-423`): sample a uniform `n`-bit
hash key `k`, run `adversary n k` to obtain uploaded chunks `chunks`, position `i`, and forged
opening `(ct', path')`, and accept if `i < chunks.length`, `ct' ≠ chunks[i]`, yet
`scRetrieveVerify` accepts `(ct', path')` against the committed upload root
`ρ = scUploadRoot H k chunks`. -/
noncomputable def uploadRetrievalGame (H : List Bool → List Bool → List Bool)
    (adversary : UploadRetrievalAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let out ← adversary n k
  return decide (out.index < out.chunks.length) &&
    (out.forged.leaf != out.chunks.getD out.index []) &&
    scRetrieveVerify H k (Nat.clog 2 out.chunks.length) (scUploadRoot H k out.chunks)
      out.index out.forged.leaf out.forged.path

/-- Collision finder reducing `uploadRetrievalGame` to `collisionGame H` by regenerating the honest
Merkle path for `out.index` and running `extractRetrievalCollision`. -/
private def uploadRetrievalCollisionFinder (H : List Bool → List Bool → List Bool)
    (adversary : UploadRetrievalAdversary) : CollisionFinder := fun n k => do
  let out ← adversary n k
  return extractRetrievalCollision H k out.forged.leaf (out.chunks.getD out.index [])
    out.index out.forged.path (scUploadPath H k out.chunks out.index)

/-- **Theorem 4, Form 2 (Upload-commitment retrieval soundness, `thm:retrieval`,
`main.tex:416-435`)**: under `Cslib.Crypto.HashFamily H`, no uniform strict PPT adversary can
substitute or corrupt any committed chunk `chunks[i]` and forge a Merkle proof accepted against the
manifest root `ρ = scUploadRoot H k chunks` except with negligible probability. -/
theorem retrieval_soundness_upload {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    (adversary : UploadRetrievalAdversary)
    (hadversary : IsPPT encUploadRetrievalOutput adversary) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (uploadRetrievalGame H adversary n)) := by
  have hfinderPPT : IsPPT (encPair encBits encBits)
      (uploadRetrievalCollisionFinder H adversary) := by
    let E := encPair (encPair encUnary encBits) encUploadRetrievalOutput
    have hcidPoly := computableInPolyTime_chunkCID hH.polyTime
    have hcids : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × UploadRetrievalOutput => scChunkCIDs H p.1.2 p.2.chunks)
        E (encList encBits) := by
      dsimp only [scChunkCIDs]
      exact ComputableInPolyTime.mapWithInput (by dsimp only [E]; fun_prop)
        (hcidPoly.comp (((ComputableInPolyTime.fst _ _).snd'.comp (.fst _ _)).prod (.snd _ _)))
    have hhonestPath : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × UploadRetrievalOutput =>
          scUploadPath H p.1.2 p.2.chunks p.2.index) E (encList encBits) :=
      (computableInPolyTime_scMerklePath hH.polyTime hH.length_eq).comp
        (((ComputableInPolyTime.fst _ _).snd').prod
          (hcids.prod (by dsimp only [E]; fun_prop)))
    have hhonestCt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × UploadRetrievalOutput => p.2.chunks.getD p.2.index [])
        E encBits := by
      dsimp only [E]
      polytime
    have hpost := (computableInPolyTime_extractRetrievalCollision hH.polyTime hH.length_eq).comp
      (((ComputableInPolyTime.fst _ _).snd').prod
        ((((by dsimp only [E]; fun_prop) : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × UploadRetrievalOutput => p.2.forged.leaf) E encBits).prod
          hhonestCt).prod
        (((by dsimp only [E]; fun_prop) : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × UploadRetrievalOutput => p.2.index) E encUnary).prod
          (((by dsimp only [E]; fun_prop) : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × UploadRetrievalOutput => p.2.forged.path) E
            (encList encBits)).prod hhonestPath))))
    exact hadversary.bind_with hpost.isPPTOn
  refine negligible_of_le (hH.collisionResistant.negligible _ hfinderPPT) fun n => ?_
  apply Game.succProbability_mono
  simp only [uploadRetrievalGame, collisionGame, uploadRetrievalCollisionFinder, pmf_norm,
    BitString.eval_sampleList]
  refine PMF.bind_apply_mono_on_support _ _ fun k _ =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin :
      (decide (out.index < out.chunks.length) &&
       (out.forged.leaf != out.chunks.getD out.index []) &&
       scRetrieveVerify H k (Nat.clog 2 out.chunks.length) (scUploadRoot H k out.chunks)
         out.index out.forged.leaf out.forged.path)
  · simp
  · obtain ⟨⟨hlt, hne⟩, hforged⟩ := by simpa only [Bool.and_eq_true] using hwin
    have hhonest := scRetrieveVerify_honest (hH.length_eq k) out.chunks (of_decide_eq_true hlt)
    rw [isCollision_extractRetrievalCollision (hH.length_eq k) n hforged hhonest
      (bne_iff_ne.mp hne)]

/-! ### Concrete SHA-256 Byte-Level Safecloud Merkle Tree -/

/-- Byte-level SHA-256 hash wrapper for Safecloud's concrete Merkle tree (`main.tex:426-428`). -/
def scLeafLevelBytes (cids : List (List Byte)) : List (List Byte) :=
  (List.range (2 ^ Nat.clog 2 cids.length)).map fun i =>
    SHA2.sha256Bytes (scLeafTagByte :: cids.getD i [])

/-- Parent level in the concrete SHA-256 byte-level Merkle tree: `SHA256(0x01 || left || right)`. -/
def scParentsBytes (level : List (List Byte)) : List (List Byte) :=
  (List.range (level.length / 2)).map fun i =>
    SHA2.sha256Bytes (scNodeTagByte :: level.getD (2 * i) [] ++ level.getD (2 * i + 1) [])

/-- Level `j` of the concrete SHA-256 byte-level Merkle tree over `cids`. -/
def scLevelBytes (cids : List (List Byte)) (j : ℕ) : List (List Byte) :=
  (scParentsBytes)^[j] (scLeafLevelBytes cids)

/-- Concrete SHA-256 Merkle root `ρ` over byte-level chunk CIDs. -/
def scMerkleRootBytes (cids : List (List Byte)) : List Byte :=
  (scLevelBytes cids (Nat.clog 2 cids.length)).headD []

/-- One step generating a concrete SHA-256 byte-level authentication path. -/
def scMerklePathStepBytes (state : List (List Byte) × ℕ × List (List Byte)) :
    List (List Byte) × ℕ × List (List Byte) :=
  let (level, pos, path) := state
  (scParentsBytes level, pos / 2, path ++ [level.getD (merkleSibling pos) []])

/-- Concrete SHA-256 Merkle authentication path for chunk index `i`. -/
def scMerklePathBytes (cids : List (List Byte)) (i : ℕ) : List (List Byte) :=
  ((scMerklePathStepBytes)^[Nat.clog 2 cids.length] (scLeafLevelBytes cids, i, [])).2.2

/-- Recompute the concrete SHA-256 Merkle root from leaf `cid`, position `i`, and `path`. -/
def scMerkleRootOfPathBytes (cid : List Byte) (i : ℕ) (path : List (List Byte)) : List Byte :=
  (path.foldl
    (fun (state : List Byte × ℕ) (sib : List Byte) =>
      let parent :=
        if state.2 % 2 = 0 then
          SHA2.sha256Bytes (scNodeTagByte :: state.1 ++ sib)
        else
          SHA2.sha256Bytes (scNodeTagByte :: sib ++ state.1)
      (parent, state.2 / 2))
    (SHA2.sha256Bytes (scLeafTagByte :: cid), i)).1

/-- Concrete SHA-256 Merkle verifier for byte-level CIDs. -/
def scMerkleVerifyBytes (d : ℕ) (root : List Byte) (i : ℕ) (cid : List Byte)
    (path : List (List Byte)) : Bool :=
  path.length == d && decide (i < 2 ^ d) && path.all (fun s => s.length == root.length) &&
    scMerkleRootOfPathBytes cid i path == root

/-- Concrete SHA-256 retrieval verifier for an authenticated ciphertext `(ct, tag)` against `(d,
root)` at position `i`. -/
def scRetrieveVerifyBytes (d : ℕ) (root : List Byte) (i : ℕ) (ct tag : List Byte)
    (path : List (List Byte)) : Bool :=
  scMerkleVerifyBytes d root i (chunkCIDBytes ct tag) path

/-- Ordered concrete `CIDv1(SHA256(c_i || t_i))` list for uploaded chunks `(ct, tag)`. -/
def scUploadCIDsBytes (chunks : List (List Byte × List Byte)) : List (List Byte) :=
  chunks.map fun p => chunkCIDBytes p.1 p.2

/-- Concrete SHA-256 Merkle root committed at upload. -/
def scUploadRootBytes (chunks : List (List Byte × List Byte)) : List Byte :=
  scMerkleRootBytes (scUploadCIDsBytes chunks)

/-- Concrete SHA-256 Merkle authentication path computed at upload. -/
def scUploadPathBytes (chunks : List (List Byte × List Byte)) (i : ℕ) : List (List Byte) :=
  scMerklePathBytes (scUploadCIDsBytes chunks) i

private theorem length_sha256Bytes (x : List Byte) : (SHA2.sha256Bytes x).length = 32 := by
  rw [SHA2.sha256Bytes_eq_toList, FixedBytes.length_toList]

private theorem length_scLeafLevelBytes (cids : List (List Byte)) :
    (scLeafLevelBytes cids).length = 2 ^ Nat.clog 2 cids.length := by
  simp [scLeafLevelBytes]

private theorem length_scParentsBytes (level : List (List Byte)) :
    (scParentsBytes level).length = level.length / 2 := by
  simp [scParentsBytes]

private theorem length_scLevelBytes (cids : List (List Byte)) (j : ℕ) :
    (scLevelBytes cids j).length = 2 ^ Nat.clog 2 cids.length / 2 ^ j := by
  induction j with
  | zero => simp [scLevelBytes, length_scLeafLevelBytes]
  | succ j ih =>
    rw [scLevelBytes, Function.iterate_succ_apply', ← scLevelBytes, length_scParentsBytes, ih,
      Nat.div_div_eq_div_mul, ← pow_succ]

private theorem scLevelBytes_succ (cids : List (List Byte)) (j : ℕ) :
    scLevelBytes cids (j + 1) = scParentsBytes (scLevelBytes cids j) := by
  rw [scLevelBytes, Function.iterate_succ_apply', ← scLevelBytes]

private theorem scMerklePathStepBytes_iterate (cids : List (List Byte)) (i j : ℕ) :
    (scMerklePathStepBytes)^[j] (scLeafLevelBytes cids, i, []) =
      (scLevelBytes cids j, i / 2 ^ j, (List.range j).map fun t =>
        (scLevelBytes cids t).getD (merkleSibling (i / 2 ^ t)) []) := by
  induction j with
  | zero => simp [scLevelBytes]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [scMerklePathStepBytes, scLevelBytes_succ, Nat.div_div_eq_div_mul, ← pow_succ,
      List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem scMerklePathBytes_eq (cids : List (List Byte)) (i : ℕ) :
    scMerklePathBytes cids i = (List.range (Nat.clog 2 cids.length)).map fun t =>
      (scLevelBytes cids t).getD (merkleSibling (i / 2 ^ t)) [] := by
  rw [scMerklePathBytes, scMerklePathStepBytes_iterate]

private theorem length_of_mem_scLevelBytes {cids : List (List Byte)} {j : ℕ} {y : List Byte}
    (hy : y ∈ scLevelBytes cids j) : y.length = 32 := by
  cases j with
  | zero =>
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact length_sha256Bytes _
  | succ j =>
    rw [scLevelBytes_succ] at hy
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact length_sha256Bytes _

private theorem length_scMerkleRootBytes (cids : List (List Byte)) :
    (scMerkleRootBytes cids).length = 32 := by
  have hpos : 0 < (scLevelBytes cids (Nat.clog 2 cids.length)).length := by
    rw [length_scLevelBytes, Nat.div_self (Nat.two_pow_pos _)]
    exact Nat.one_pos
  rw [scMerkleRootBytes, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_eq_getElem hpos, Option.getD_some]
  exact length_of_mem_scLevelBytes (List.getElem_mem hpos)

private theorem length_of_mem_scMerklePathBytes {cids : List (List Byte)} {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 cids.length) {s : List Byte} (hs : s ∈ scMerklePathBytes cids i) :
    s.length = 32 := by
  rw [scMerklePathBytes_eq] at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range] at ht
  set d := Nat.clog 2 cids.length
  have hlevel : (scLevelBytes cids t).length = 2 * 2 ^ (d - t - 1) := by
    rw [length_scLevelBytes, ← pow_succ', show d - t - 1 + 1 = d - t by omega,
      Nat.pow_div (by omega) (by norm_num)]
  have hpos : i / 2 ^ t < 2 * 2 ^ (d - t - 1) := by
    rw [← pow_succ', show d - t - 1 + 1 = d - t by omega, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add, show d - t + t = d by omega]
    exact hi
  have hsib : merkleSibling (i / 2 ^ t) < (scLevelBytes cids t).length := by
    rw [hlevel]
    generalize i / 2 ^ t = p at hpos ⊢
    generalize 2 ^ (d - t - 1) = f at hpos ⊢
    unfold merkleSibling
    split <;> omega
  rw [List.getD_eq_getElem _ _ hsib]
  exact length_of_mem_scLevelBytes (List.getElem_mem hsib)

private theorem foldl_scMerkleRootOfPathBytes_take (cids : List (List Byte)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 cids.length) (j : ℕ) (hj : j ≤ Nat.clog 2 cids.length) :
    ((scMerklePathBytes cids i).take j).foldl
      (fun (state : List Byte × ℕ) (sib : List Byte) =>
        let parent :=
          if state.2 % 2 = 0 then
            SHA2.sha256Bytes (scNodeTagByte :: state.1 ++ sib)
          else
            SHA2.sha256Bytes (scNodeTagByte :: sib ++ state.1)
        (parent, state.2 / 2))
      (SHA2.sha256Bytes (scLeafTagByte :: cids.getD i []), i) =
      ((scLevelBytes cids j).getD (i / 2 ^ j) [], i / 2 ^ j) := by
  induction j with
  | zero =>
    have hlt : i < (scLeafLevelBytes cids).length := by
      simpa [length_scLeafLevelBytes] using hi
    simp only [List.take_zero, List.foldl_nil, scLevelBytes, Function.iterate_zero, id, pow_zero,
      Nat.div_one]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [scLeafLevelBytes]
  | succ j ih =>
    have hpath : j < (scMerklePathBytes cids i).length := by
      simpa [scMerklePathBytes_eq] using hj
    rw [List.take_succ_eq_append_getElem hpath, List.foldl_concat, ih (Nat.le_of_succ_le hj)]
    have hsib : (scMerklePathBytes cids i)[j] =
        (scLevelBytes cids j).getD (merkleSibling (i / 2 ^ j)) [] := by
      simp [scMerklePathBytes_eq]
    rw [hsib, scLevelBytes_succ]
    have hq : i / 2 ^ (j + 1) < (scLevelBytes cids j).length / 2 := by
      rw [length_scLevelBytes, Nat.div_div_eq_div_mul, ← pow_succ]
      exact Nat.div_lt_div_of_lt_of_dvd (pow_dvd_pow 2 (by omega)) hi
    have hget : (scParentsBytes (scLevelBytes cids j)).getD (i / 2 ^ (j + 1)) [] =
        SHA2.sha256Bytes (scNodeTagByte :: (scLevelBytes cids j).getD (2 * (i / 2 ^ (j + 1))) [] ++
          (scLevelBytes cids j).getD (2 * (i / 2 ^ (j + 1)) + 1) []) := by
      rw [List.getD_eq_getElem _ _ (by simpa [length_scParentsBytes] using hq)]
      simp [scParentsBytes]
    rw [hget, pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ j) with hp | hp
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j := by omega
      simp [hp, merkleSibling, h1]
    · have h1 : 2 * (i / 2 ^ j / 2) = i / 2 ^ j - 1 := by omega
      have h2 : 2 * (i / 2 ^ j / 2) + 1 = i / 2 ^ j := by omega
      rw [h2, h1]
      simp [hp, merkleSibling]

/-- **Completeness of concrete SHA-256 byte-level retrieval verification**: every honestly uploaded
chunk `chunks.getD i ([], [])` with `i < chunks.length` passes `scRetrieveVerifyBytes` against
`scUploadRootBytes chunks`. -/
theorem scRetrieveVerifyBytes_honest (chunks : List (List Byte × List Byte)) {i : ℕ}
    (hi : i < chunks.length) :
    let chunk := chunks.getD i ([], [])
    scRetrieveVerifyBytes (Nat.clog 2 chunks.length) (scUploadRootBytes chunks) i chunk.1 chunk.2
      (scUploadPathBytes chunks i) = true := by
  have hcidLen : (scUploadCIDsBytes chunks).length = chunks.length := by
    simp [scUploadCIDsBytes]
  have hiPow : i < 2 ^ Nat.clog 2 (scUploadCIDsBytes chunks).length := by
    rw [hcidLen]
    exact lt_of_lt_of_le hi (Nat.le_pow_clog (by decide) _)
  have hget : (scUploadCIDsBytes chunks).getD i [] =
      chunkCIDBytes (chunks.getD i ([], [])).1 (chunks.getD i ([], [])).2 := by
    rw [List.getD_eq_getElem _ _ (by rwa [hcidLen]), List.getD_eq_getElem _ _ hi]
    simp [scUploadCIDsBytes]
  have hroot := congrArg Prod.fst
    (foldl_scMerkleRootOfPathBytes_take (scUploadCIDsBytes chunks) hiPow _ le_rfl)
  have htake : (scMerklePathBytes (scUploadCIDsBytes chunks) i).take
      (Nat.clog 2 (scUploadCIDsBytes chunks).length) =
      scMerklePathBytes (scUploadCIDsBytes chunks) i := by
    apply List.take_of_length_le
    simp [scMerklePathBytes_eq]
  rw [htake, Nat.div_eq_of_lt hiPow, ← List.headD_eq_getD] at hroot
  simp only [scRetrieveVerifyBytes, scMerkleVerifyBytes, scUploadRootBytes, scUploadPathBytes,
    scMerkleRootOfPathBytes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by simp [scMerklePathBytes_eq, hcidLen], by rwa [← hcidLen]⟩, ?_⟩, ?_⟩
  · intro s hs
    rw [length_of_mem_scMerklePathBytes hiPow hs, length_scMerkleRootBytes]
  · rw [← hget]
    exact hroot

/-! ### Three Parallel Trees over One Navigation Path (`§4`, `main.tex:404-415`) -/

/-- A single Safecloud navigation path addressing simultaneously:
(i) a chunk position in the public Merkle tree,
(ii) a key derivation path in the encryption tree (`trackChunkKeyPath` / `trackChunkIVPath`), and
(iii) a scoped delegation range `(track, startIdx, endIdx)` in the access tree
(`main.tex:407-414`). -/
@[ext]
structure NavigationPath where
  /-- Track identifier (e.g., `"video"`, `"audio"`, `"captions"`). -/
  track : List Byte
  /-- Start index `S` of the delegated segment `[S, E)`. -/
  startIdx : ℕ
  /-- Exclusive end index `E` of the delegated segment `[S, E)`. -/
  endIdx : ℕ
  /-- Absolute chunk index `i` addressed by this path. -/
  chunkIdx : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encryption-tree key path located by `nav`. -/
def NavigationPath.keyPath (nav : NavigationPath) : List KeyLabel :=
  trackChunkKeyPath nav.track nav.startIdx nav.endIdx nav.chunkIdx

/-- Encryption-tree IV path located by `nav`. -/
def NavigationPath.ivPath (nav : NavigationPath) : List KeyLabel :=
  trackChunkIVPath nav.track nav.startIdx nav.endIdx nav.chunkIdx

/-- Access-tree range-membership predicate for `nav`. -/
def NavigationPath.inScope (nav : NavigationPath) : Prop :=
  nav.startIdx ≤ nav.chunkIdx ∧ nav.chunkIdx < nav.endIdx

/-- **Coherence of the three parallel trees (`§4`, `main.tex:407-414`)**: for any in-scope
`NavigationPath` addressing chunk `i < chunks.length`, the same path simultaneously locates
(i) an accepted Merkle retrieval proof against `scUploadRoot`,
(ii) agreeing owner/grantee encryption keys and IVs via Theorem 1, and
(iii) a valid access-tree scope `[startIdx, endIdx)` covering `chunkIdx`. -/
theorem navigation_path_coherent {K : Type*} (derive : K → KeyLabel → K) (r : K)
    {H : List Bool → List Bool → List Bool} {k : List Bool} {ℓ : ℕ}
    (hlen : ∀ x, (H k x).length = ℓ) (chunks : List (List Bool))
    (nav : NavigationPath) (hscope : nav.inScope) (hi : nav.chunkIdx < chunks.length) :
    let kSub := ownerTrackSubtreeKey derive r nav.track nav.startIdx nav.endIdx
    scRetrieveVerify H k (Nat.clog 2 chunks.length) (scUploadRoot H k chunks) nav.chunkIdx
        (chunks.getD nav.chunkIdx []) (scUploadPath H k chunks nav.chunkIdx) = true ∧
      derivePath derive r nav.keyPath = granteeChunkKey derive kSub nav.startIdx nav.chunkIdx ∧
      derivePath derive r nav.ivPath = granteeChunkIV derive kSub nav.startIdx nav.chunkIdx ∧
      nav.startIdx + (nav.chunkIdx - nav.startIdx) = nav.chunkIdx := by
  obtain ⟨hS, hE⟩ := hscope
  obtain ⟨hadd, -, hk, hv⟩ :=
    derivation_agreement_track derive r nav.track nav.startIdx nav.endIdx nav.chunkIdx hS hE
  refine ⟨scRetrieveVerify_honest hlen chunks hi, ?_, ?_, hadd⟩
  · simpa [NavigationPath.keyPath, ownerTrackChunkKey_eq_derivePath] using hk
  · simpa [NavigationPath.ivPath, ownerTrackChunkIV_eq_derivePath] using hv

/-! ### Concrete Executable Non-Degenerate Witness -/

/-- Non-degenerate concrete SHA-256 witness for Theorem 4 (`scRetrieveVerifyBytes_honest`) and
domain separation (`scLeafInput_ne_scNodeInput`) on 4 distinct encrypted chunks, verifying honest
retrieval at chunk index `2`. -/
theorem retrieval_soundness_concrete_witness :
    let chunks : List (List Byte × List Byte) :=
      [ (asciiBytes "ct-0", asciiBytes "tag-0"),
        (asciiBytes "ct-1", asciiBytes "tag-1"),
        (asciiBytes "ct-2", asciiBytes "tag-2"),
        (asciiBytes "ct-3", asciiBytes "tag-3") ]
    let root := scUploadRootBytes chunks
    let path2 := scUploadPathBytes chunks 2
    scRetrieveVerifyBytes (Nat.clog 2 chunks.length) root 2
        (asciiBytes "ct-2") (asciiBytes "tag-2") path2 = true ∧
      scLeafInput (bytesToBitsBE (chunkCIDBytes (asciiBytes "ct-2") (asciiBytes "tag-2"))) ≠
        scNodeInput (bytesToBitsBE root) (bytesToBitsBE root) := by
  refine ⟨?_, scLeafInput_ne_scNodeInput _ _ _⟩
  exact scRetrieveVerifyBytes_honest
    [ (asciiBytes "ct-0", asciiBytes "tag-0"),
      (asciiBytes "ct-1", asciiBytes "tag-1"),
      (asciiBytes "ct-2", asciiBytes "tag-2"),
      (asciiBytes "ct-3", asciiBytes "tag-3") ] (i := 2) (by decide)

end Papers.arxiv_2606_09870
