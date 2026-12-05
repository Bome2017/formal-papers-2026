module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "FrogBard-512: Design
   and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function",
   arXiv:2606.21779, https://arxiv.org/abs/2606.21779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21779.Permutation
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FrogBard-512 Hashing Modes, Sponge Bridge, Streaming, 4-Way SIMD, and Tree Mode

This module formalizes Sections 5, 6, 7.3–7.4, 9.3, and Appendix D of Victor Duarte Melo,
*FrogBard-512: Design and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function*
(`arXiv:2606.21779`, `main.tex:310-382, 404-413, 468-484, 738-766`).

## Main definitions

* `Papers.arxiv_2606_21779.LengthInjectionOrder`, `FrogBardConfig`, `sampleConfig`: explicit
  configuration record carrying `iv`, `rc`, S-box schedule, and the length-injection lane order
  (`.hiLo` from Section 5.1 `main.tex:332` vs. `.loHi` from Appendix D `main.tex:755-756`), plus
  an unconditional non-degenerate sample witness.
* `fullBlocks`, `tailBytes`, `padFinalBlock`, `padMessage`: 128-byte block decomposition and
  `0x0b` / `0x80` final-block padding (`§5.1`, `main.tex:326-332`).
* `xorRate`, `injectLength`, `finalizeState`, `frogBard512`: sequential sponge-like hashing mode
  returning a 64-byte digest (`§5.1`, `App. D`).
* `shiftedSpongePerm`: IV-shifted conjugate of `perm` on `BitString 1024 × BitString 1024`
  connecting FrogBard-512 absorption to `Cslib.Crypto.Sponge.absorb`.
* `StreamState`, `streamInit`, `streamUpdate`, `streamFinalize`: incremental streaming API
  (`§7.4, §9.1`).
* `Vec4Word`, `Vec4State`, `perm4Way`, `frogBard512FourWay`: four-way independent-message SIMD
  execution (`§7.3`, `main.tex:404-409`).
* `treeLeafTag`, `treeParentTag`, `treeRootTag`, `leafMessage`, `parentMessage`, `rootMessage`,
  `splitLeaves`, `reduceLevel`, `reduceTree`, `frogBard512Tree`, `hashBatch4`: domain-separated
  binary Merkle tree mode (`§5.2`, `main.tex:345-371`).
* `spongeCollisionWorkExp`, `spongePreimageWorkExp`, `hammingWeight`: generic sponge design
  target exponents (`§6`, `main.tex:375-380`) and Hamming weight for ideal binomial avalanche
  moments (`§9.3`, `main.tex:480`).

## Main results

* `padMessage_ne_nil`, `padMessage_injective`: padded message absorption always produces at least
  one 128-byte block and is injective on all byte lists (`main.tex:326-332`).
* `xorRate_capacity_eq`, `toBe64List_finalDomainWord0`, `toBe64List_finalDomainWord1`,
  `length_frogBard512`: rate-only message injection preserving capacity voices, ASCII decoding
  of the final domain words `"In Frog "` and `"we Trust"`, and exact 64-byte output length.
* `injectLength_hiLo_eq_loHi_iff`, `finalizeState_hiLo_ne_loHi_of_pos_lt`: exact comparison
  between Section 5.1 (`main.tex:332`) and Appendix D (`main.tex:755-756`) length-injection lane
  orders, proving agreement on the empty message (`L = 0`) and strict divergence of the
  pre-truncation state for all `0 < L < 2⁶⁴` (including `"abc"`).
* `absorb_shiftedSpongePerm_eq`, `frogBard512_capacityCollision_or_zeroCapacity`,
  `frogBard512_badEvent_of_absorbed_out_eq`: exact absorption conjugacy with
  `Cslib.Crypto.Sponge.absorb` and collision bad-event transfer.
* `streamUpdate_append`, `streamFinalize_foldl_eq_frogBard512`: arbitrary chunk-segmentation
  equivalence between streaming and one-shot sequential hashing (`main.tex:461, 467`).
* `frogBard512FourWay_lane_eq`, `hashBatch4_eq_map`: exact lane-wise equivalence between 4-way
  SIMD execution (and 4-way tree batching) and scalar hashing (`main.tex:371, 405-409, 461`).
* `treeTag_pairwise_ne`, `treeMessage_domain_separated`, `length_parentMessage`,
  `length_rootMessage`, `leafMessage_injective`, `parentMessage_injective`,
  `rootMessage_injective`, `length_frogBard512Tree`: tree-mode domain separation, exact 160-byte
  parent and 112-byte root encodings, encoding injectivity, and 64-byte output length.
* `ideal_avalanche_mean_512`, `ideal_avalanche_variance_512`, `ideal_avalanche_std_bounds_512`:
  exact ideal 512-bit uniform avalanche mean (`256`), variance (`128`), and standard deviation
  `√128 ∈ (11.313708, 11.313709)` (`main.tex:480`).
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### 1. Configuration and non-degenerate witness -/

/-- Lane ordering convention for injecting the 128-bit byte length into `(v_{2,6}, v_{2,7})`:
* `.hiLo`: Section 5.1 (`main.tex:332`), `(L_hi, L_lo)` into `(v_{2,6}, v_{2,7})`;
* `.loHi`: Appendix D (`main.tex:755-756`), `(L_lo, L_hi)` into `(v_{2,6}, v_{2,7})`. -/
inductive LengthInjectionOrder
  | hiLo
  | loHi
  deriving DecidableEq, Repr

/-- Complete parameter configuration for a FrogBard-512 instance. -/
@[ext]
structure FrogBardConfig where
  /-- Initial 2048-bit state `IV` (`main.tex:239, 313`). -/
  iv : State
  /-- 16-round × 4-voice × 8-lane table of 512 round-constant words (`main.tex:239`). -/
  rc : RoundConstants
  /-- Round/voice selection schedule for the four CroackBoxes `S_0, …, S_3` (`main.tex:302`). -/
  sboxSchedule : Fin 16 → Fin 4 → Fin 4
  /-- Lane order for 128-bit byte-length injection (`main.tex:332` vs. `main.tex:755-756`). -/
  lengthOrder : LengthInjectionOrder

/-- Explicit non-degenerate `FrogBardConfig` witness constructed from `sigma0` and
`roundConstMask` with non-zero IV, non-zero round constants, and `defaultSBoxSchedule`. -/
@[expose] def sampleConfig : FrogBardConfig where
  iv := fun v l ↦ roundConstTransform 0 v l sigma0
  rc := fun r v l ↦ roundConstTransform r v l (splitMix64Mix (splitMix64State sigma0))
  sboxSchedule := defaultSBoxSchedule
  lengthOrder := .loHi

/-- Non-vacuity witness confirming `sampleConfig` has a non-zero IV word and non-zero round
constant word. -/
theorem sampleConfig_nontrivial :
    sampleConfig.iv 0 0 ≠ 0#64 ∧ sampleConfig.rc 0 0 0 ≠ 0#64 := by
  decide

/-! ### 2. Block splitting and `0x0b` / `0x80` padding (`§5.1`, `main.tex:326-332`) -/

/-- Decode a byte list of length 128 (zero-padded if shorter) into a `Block128`. -/
@[expose] def bytesToBlock128 (bs : List Byte) : Block128 :=
  fun i ↦ bs.getD i.val 0#8

/-- Serialize a `Block128` to a 128-element byte list. -/
@[expose] def block128ToBytes (B : Block128) : List Byte :=
  List.ofFn B

@[simp]
theorem length_block128ToBytes (B : Block128) : (block128ToBytes B).length = 128 := by
  simp only [block128ToBytes, List.length_ofFn]

@[simp]
theorem bytesToBlock128_block128ToBytes (B : Block128) :
    bytesToBlock128 (block128ToBytes B) = B := by
  funext i
  have hi : i.val < (block128ToBytes B).length := by
    rw [length_block128ToBytes]; exact i.isLt
  rw [bytesToBlock128, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [block128ToBytes, List.getElem_ofFn]

theorem block128ToBytes_bytesToBlock128 {bs : List Byte} (h : bs.length = 128) :
    block128ToBytes (bytesToBlock128 bs) = bs := by
  apply List.ext_getElem
  · simp only [length_block128ToBytes, h]
  · intro i hi1 hi2
    simp only [block128ToBytes, bytesToBlock128, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Extract all complete 128-byte blocks from a byte list `msg`. -/
@[expose] def fullBlocks (msg : List Byte) : List Block128 :=
  List.ofFn fun i : Fin (msg.length / 128) ↦
    bytesToBlock128 ((msg.drop (128 * i.val)).take 128)

/-- Extract the trailing `< 128` remainder bytes of `msg`. -/
@[expose] def tailBytes (msg : List Byte) : List Byte :=
  msg.drop (128 * (msg.length / 128))

@[simp]
theorem length_fullBlocks (msg : List Byte) : (fullBlocks msg).length = msg.length / 128 := by
  simp [fullBlocks]

theorem length_tailBytes (msg : List Byte) : (tailBytes msg).length = msg.length % 128 := by
  simp only [tailBytes, List.length_drop]
  omega

theorem length_tailBytes_lt (msg : List Byte) : (tailBytes msg).length < 128 := by
  rw [length_tailBytes]
  exact Nat.mod_lt _ (by decide)

/-- Reassembling all full 128-byte blocks followed by the tail recovers `msg`. -/
theorem fullBlocks_flatMap_append_tailBytes (msg : List Byte) :
    (fullBlocks msg).flatMap block128ToBytes ++ tailBytes msg = msg := by
  have htake : ∀ (n : ℕ) (xs : List Byte), 128 * n ≤ xs.length →
      (List.ofFn fun i : Fin n ↦
        bytesToBlock128 ((xs.drop (128 * i.val)).take 128)).flatMap block128ToBytes =
      xs.take (128 * n) := by
    intro n
    induction n with
    | zero =>
      intro xs _
      simp
    | succ k ih =>
      intro xs hlen
      rw [List.ofFn_succ, List.flatMap_cons]
      have hfirst_len : (xs.take 128).length = 128 := by
        rw [List.length_take]
        omega
      have hhead : block128ToBytes (bytesToBlock128 ((xs.drop 0).take 128)) = xs.take 128 := by
        simpa using block128ToBytes_bytesToBlock128 hfirst_len
      rw [show (128 * (0 : Fin (k + 1)).val) = 0 by simp, hhead]
      have htail_eq :
          (List.ofFn fun i : Fin k ↦
            bytesToBlock128 ((xs.drop (128 * i.succ.val)).take 128)) =
          (List.ofFn fun i : Fin k ↦
            bytesToBlock128 (((xs.drop 128).drop (128 * i.val)).take 128)) := by
        congr 1
        funext i
        rw [List.drop_drop, show 128 * i.succ.val = 128 + 128 * i.val by
          simp only [Fin.val_succ]; omega]
      rw [htail_eq, ih (xs.drop 128) (by rw [List.length_drop]; omega)]
      have hsplit : xs.take (128 * (k + 1)) = xs.take 128 ++ (xs.drop 128).take (128 * k) := by
        have := List.take_add (l := xs) (i := 128) (j := 128 * k)
        simpa [Nat.mul_add, Nat.add_comm] using this
      exact hsplit.symm
  unfold fullBlocks tailBytes
  rw [htake (msg.length / 128) msg (Nat.mul_div_le msg.length 128)]
  exact List.take_append_drop _ msg

/-- If `a` has length divisible by 128, `fullBlocks (a ++ b) = fullBlocks a ++ fullBlocks b`. -/
theorem fullBlocks_append_of_dvd {a b : List Byte} (hdvd : 128 ∣ a.length) :
    fullBlocks (a ++ b) = fullBlocks a ++ fullBlocks b := by
  obtain ⟨q, hq⟩ := hdvd
  apply List.ext_getElem
  · simp only [List.length_append, length_fullBlocks, hq]
    omega
  · intro i hi1 hi2
    simp only [fullBlocks, List.getElem_ofFn, List.getElem_append, List.length_ofFn, hq] at hi1 ⊢
    by_cases hiq : i < q
    · have hqdiv : (128 * q) / 128 = q := by omega
      simp only [hqdiv, hiq, ↓reduceDIte, Fin.val_cast]
      congr 1
      have hdrop : (a ++ b).drop (128 * i) = a.drop (128 * i) ++ b := by
        rw [List.drop_append]
        have : 128 * i ≤ a.length := by omega
        simp [Nat.sub_eq_zero_of_le this]
      rw [hdrop, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · have hqdiv : (128 * q) / 128 = q := by omega
      simp only [hqdiv, hiq, ↓reduceDIte]
      congr 1
      have hdrop : (a ++ b).drop (128 * i) = b.drop (128 * (i - q)) := by
        rw [List.drop_append]
        have hle : a.length ≤ 128 * i := by omega
        rw [List.drop_eq_nil_of_le hle, List.nil_append]
        congr 1
        omega
      rw [hdrop]

/-- If `a` has length divisible by 128, `tailBytes (a ++ b) = tailBytes b`. -/
theorem tailBytes_append_of_dvd {a b : List Byte} (hdvd : 128 ∣ a.length) :
    tailBytes (a ++ b) = tailBytes b := by
  obtain ⟨q, hq⟩ := hdvd
  unfold tailBytes
  have hdiv : (a ++ b).length / 128 = q + b.length / 128 := by
    rw [List.length_append, hq]
    omega
  rw [hdiv, List.drop_append]
  have hle : a.length ≤ 128 * (q + b.length / 128) := by omega
  rw [List.drop_eq_nil_of_le hle, List.nil_append]
  congr 1
  omega

/-- Final-block padding for `rem` (`rem.length < 128`): zero-fill to 128 bytes, XOR `0x0b` at
index `rem.length`, and XOR `0x80` at index `127` (`§5.1`, `main.tex:326-331`). -/
@[expose] def padFinalBlock (rem : List Byte) : Block128 :=
  fun i ↦
    let base := if i.val < rem.length then rem.getD i.val 0#8 else 0#8
    let with0b := if i.val = rem.length then base ^^^ 0x0b#8 else base
    if i.val = 127 then with0b ^^^ 0x80#8 else with0b

private def stripEndMarker (B : Block128) (i : Fin 128) : Byte :=
  if i.val = 127 then B i ^^^ 0x80#8 else B i

private lemma stripEndMarker_padFinalBlock {rem : List Byte} (hrem : rem.length < 128)
    (i : Fin 128) :
    stripEndMarker (padFinalBlock rem) i =
      if i.val < rem.length then rem.getD i.val 0#8
      else if i.val = rem.length then 0x0b#8
      else 0#8 := by
  unfold stripEndMarker padFinalBlock
  by_cases h127 : i.val = 127
  · simp only [h127, ↓reduceIte, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    split_ifs <;> first | omega | simp
  · simp only [h127, ↓reduceIte]
    split_ifs <;> first | omega | simp

/-- `padFinalBlock` is injective on remainder buffers of length `< 128`. -/
theorem padFinalBlock_injective {r₁ r₂ : List Byte} (h₁ : r₁.length < 128) (h₂ : r₂.length < 128)
    (heq : padFinalBlock r₁ = padFinalBlock r₂) :
    r₁ = r₂ := by
  have hstrip : ∀ i : Fin 128,
      stripEndMarker (padFinalBlock r₁) i = stripEndMarker (padFinalBlock r₂) i := fun i ↦ by
    rw [heq]
  have hlen : r₁.length = r₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := hstrip ⟨r₂.length, h₂⟩
      rw [stripEndMarker_padFinalBlock h₁, stripEndMarker_padFinalBlock h₂] at h
      have hnotlt : ¬ (r₂.length < r₁.length) := by omega
      have hneq : r₂.length ≠ r₁.length := by omega
      simp only [hnotlt, hneq, lt_irrefl, ↓reduceIte] at h
      exact absurd h (by decide)
    · have h := hstrip ⟨r₁.length, h₁⟩
      rw [stripEndMarker_padFinalBlock h₁, stripEndMarker_padFinalBlock h₂] at h
      have hnotlt : ¬ (r₁.length < r₂.length) := by omega
      have hneq : r₁.length ≠ r₂.length := by omega
      simp only [hnotlt, hneq, lt_irrefl, ↓reduceIte] at h
      exact absurd h (by decide)
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have h := hstrip ⟨i, by omega⟩
  rw [stripEndMarker_padFinalBlock h₁, stripEndMarker_padFinalBlock h₂] at h
  simp only [hi₁, hi₂, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.getD_some] at h
  exact h

/-- Complete FrogBard-512 padded block sequence: all full 128-byte blocks followed by the
mandatory padded final block (`§5.1`, `main.tex:326-332`). -/
@[expose] def padMessage (msg : List Byte) : List Block128 :=
  fullBlocks msg ++ [padFinalBlock (tailBytes msg)]

/-- A final padded block is always absorbed, even when the message length is a multiple of 128
(`main.tex:332`). -/
theorem padMessage_ne_nil (msg : List Byte) : padMessage msg ≠ [] := by
  simp [padMessage]

/-- The FrogBard-512 message padding function is injective across all byte messages. -/
theorem padMessage_injective : Function.Injective padMessage := by
  intro m₁ m₂ h
  simp only [padMessage] at h
  have hpair := List.append_inj_right' h rfl
  have hfull := List.append_inj_left' h rfl
  have hfinal : padFinalBlock (tailBytes m₁) = padFinalBlock (tailBytes m₂) :=
    List.cons.inj hpair |>.1
  have htail : tailBytes m₁ = tailBytes m₂ :=
    padFinalBlock_injective (length_tailBytes_lt m₁) (length_tailBytes_lt m₂) hfinal
  rw [← fullBlocks_flatMap_append_tailBytes m₁, ← fullBlocks_flatMap_append_tailBytes m₂,
    hfull, htail]

/-! ### 3. Sequential FrogBard-512 hashing mode (`§5.1, App. D`) -/

/-- Initial absorbed state `V^{(0)} = P(IV)` (`main.tex:313-315`). -/
@[expose] def initState (cfg : FrogBardConfig) : State :=
  perm cfg.rc cfg.sboxSchedule cfg.iv

/-- XOR a 128-byte block into the rate voices `(V₀, V₁)` leaving capacity `(V₂, V₃)` untouched
(`main.tex:317-324`). -/
@[expose] def xorRate (V : State) (B : Block128) : State :=
  let R := block128ToRate B
  fun v l ↦
    if hv : v.val < 2 then V v l ^^^ R ⟨v.val, hv⟩ l else V v l

/-- Message absorption never directly modifies capacity voices `V₂` and `V₃` (`main.tex:324`). -/
theorem xorRate_capacity_eq (V : State) (B : Block128) (l : Fin 8) :
    xorRate V B 2 l = V 2 l ∧ xorRate V B 3 l = V 3 l := by
  simp [xorRate]

/-- Single block absorption step `V ↦ P(xorRate V B)` (`main.tex:317-324`). -/
@[expose] def absorbBlock (cfg : FrogBardConfig) (V : State) (B : Block128) : State :=
  perm cfg.rc cfg.sboxSchedule (xorRate V B)

/-- Absorb a list of 128-byte blocks sequentially. -/
@[expose] def absorbBlocks (cfg : FrogBardConfig) (V : State) (blocks : List Block128) : State :=
  blocks.foldl (absorbBlock cfg) V

theorem absorbBlocks_append (cfg : FrogBardConfig) (V : State) (bs₁ bs₂ : List Block128) :
    absorbBlocks cfg V (bs₁ ++ bs₂) = absorbBlocks cfg (absorbBlocks cfg V bs₁) bs₂ := by
  simp [absorbBlocks, List.foldl_append]

/-- Low 64-bit word `L_lo` of a 128-bit byte length. -/
@[expose] def lenLo (n : ℕ) : Word :=
  BitVec.ofNat 64 n

/-- High 64-bit word `L_hi` of a 128-bit byte length. -/
@[expose] def lenHi (n : ℕ) : Word :=
  BitVec.ofNat 64 (n / 2 ^ 64)

/-- Inject the 128-bit message byte length into capacity lanes `(v_{2,6}, v_{2,7})` according to
`order` (`§5.1` line 332 `.hiLo` vs. `App. D` lines 755–756 `.loHi`). -/
@[expose] def injectLength (order : LengthInjectionOrder) (totalLen : ℕ) (V : State) : State :=
  let (w6, w7) :=
    match order with
    | .hiLo => (lenHi totalLen, lenLo totalLen)
    | .loHi => (lenLo totalLen, lenHi totalLen)
  let V1 := updateLane V 2 6 (V 2 6 ^^^ w6)
  updateLane V1 2 7 (V1 2 7 ^^^ w7)

/-- First public final-domain word `0x496e2046726f6720`, ASCII `"In Frog "` (`main.tex:334`). -/
@[expose] def finalDomainWord0 : Word := 0x496e2046726f6720#64

/-- Second public final-domain word `0x7765205472757374`, ASCII `"we Trust"` (`main.tex:334`). -/
@[expose] def finalDomainWord1 : Word := 0x7765205472757374#64

/-- First finalization marker `0x21` (`main.tex:338, 760`). -/
@[expose] def finalMarker0 : Word := 0x21#64

/-- Second finalization marker `0x2100` (`main.tex:341, 762`). -/
@[expose] def finalMarker1 : Word := 0x2100#64

/-- The big-endian bytes of `finalDomainWord0` spell `"In Frog "` (`main.tex:334`). -/
theorem toBe64List_finalDomainWord0 :
    toBe64List finalDomainWord0 = asciiBytes "In Frog " := by
  decide

/-- The big-endian bytes of `finalDomainWord1` spell `"we Trust"` (`main.tex:334`). -/
theorem toBe64List_finalDomainWord1 :
    toBe64List finalDomainWord1 = asciiBytes "we Trust" := by
  decide

/-- Apply final domain constants and the two marker-separated permutation calls (`main.tex:332-343`,
`main.tex:755-765`) after length injection. -/
@[expose] def finalizeAfterLength (cfg : FrogBardConfig) (V : State) : State :=
  let V1 := updateLane V 3 6 (V 3 6 ^^^ finalDomainWord0)
  let V2 := updateLane V1 3 7 (V1 3 7 ^^^ finalDomainWord1)
  let V3 := updateLane V2 3 0 (V2 3 0 ^^^ finalMarker0)
  let V4 := perm cfg.rc cfg.sboxSchedule V3
  let V5 := updateLane V4 3 1 (V4 3 1 ^^^ finalMarker1)
  perm cfg.rc cfg.sboxSchedule V5

/-- Complete post-absorption finalization (length injection + domain words + two marker calls). -/
@[expose] def finalizeState (cfg : FrogBardConfig) (totalLen : ℕ) (V : State) : State :=
  finalizeAfterLength cfg (injectLength cfg.lengthOrder totalLen V)

/-- Extract the 64-byte little-endian digest from voice 0 (`main.tex:343, 765`). -/
@[expose] def squeezeDigest (V : State) : List Byte :=
  List.ofFn (voiceToDigest (V 0))

@[simp]
theorem length_squeezeDigest (V : State) : (squeezeDigest V).length = 64 := by
  simp [squeezeDigest]

/-- Sequential FrogBard-512 hash function returning a 64-byte (512-bit) digest
(`§5.1`, `main.tex:312-343`, `App. D`, `main.tex:738-766`). -/
@[expose] def frogBard512 (cfg : FrogBardConfig) (msg : List Byte) : List Byte :=
  let V_abs := absorbBlocks cfg (initState cfg) (padMessage msg)
  squeezeDigest (finalizeState cfg msg.length V_abs)

/-- Sequential FrogBard-512 always outputs a 64-byte (512-bit) digest (`main.tex:113, 343`). -/
@[simp]
theorem length_frogBard512 (cfg : FrogBardConfig) (msg : List Byte) :
    (frogBard512 cfg msg).length = 64 :=
  length_squeezeDigest _

/-! ### 4. Comparison of Section 5.1 (`main.tex:332`) vs. Appendix D (`main.tex:755-756`) -/

private theorem xorLaneConst_involutive (v : Fin 4) (l : Fin 8) (c : Word) (V : State) :
    let f := fun S : State ↦ updateLane S v l (S v l ^^^ c)
    f (f V) = V := by
  funext v' l'
  simp only [updateLane_apply]
  by_cases h : v' = v ∧ l' = l
  · rcases h with ⟨rfl, rfl⟩
    simp [BitVec.xor_assoc]
  · simp [h]

private theorem finalizeAfterLength_injective (cfg : FrogBardConfig) :
    Function.Injective (finalizeAfterLength cfg) := by
  have hlane : ∀ (v : Fin 4) (l : Fin 8) (c : Word),
      Function.Injective (fun S : State ↦ updateLane S v l (S v l ^^^ c)) := fun v l c ↦
    Function.Involutive.injective (xorLaneConst_involutive v l c)
  have hp : Function.Injective (perm cfg.rc cfg.sboxSchedule) := (perm_bijective _ _).1
  exact hp.comp ((hlane 3 1 finalMarker1).comp
    (hp.comp ((hlane 3 0 finalMarker0).comp
      ((hlane 3 7 finalDomainWord1).comp (hlane 3 6 finalDomainWord0)))))

/-- Section 5.1 (`main.tex:332`, `.hiLo`) and Appendix D (`main.tex:755-756`, `.loHi`) length
injections produce the exact same state if and only if `lenLo totalLen = lenHi totalLen`. -/
theorem injectLength_hiLo_eq_loHi_iff (totalLen : ℕ) (V : State) :
    injectLength .hiLo totalLen V = injectLength .loHi totalLen V ↔
      lenLo totalLen = lenHi totalLen := by
  constructor
  · intro h
    have h26 := congrFun (congrFun h 2) 6
    simp only [injectLength, updateLane_apply, show (6 : Fin 8) ≠ 7 by decide, and_false,
      ↓reduceIte, and_self] at h26
    have hcancel := congrArg (fun w ↦ V 2 6 ^^^ w) h26
    simpa only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using hcancel.symm
  · intro h
    simp [injectLength, h]

/-- On the empty message (`L = 0`), the Section 5.1 and Appendix D length-injection conventions
agree identically. -/
theorem injectLength_agree_empty (V : State) :
    injectLength .hiLo 0 V = injectLength .loHi 0 V :=
  (injectLength_hiLo_eq_loHi_iff 0 V).mpr rfl

/-- For every message length `0 < L < 2⁶⁴` (including `"abc"`, `L = 3`), the Section 5.1
(`main.tex:332`) and Appendix D (`main.tex:755-756`) specifications produce strictly distinct
pre-truncation final 2048-bit states. -/
theorem finalizeState_hiLo_ne_loHi_of_pos_lt (cfg : FrogBardConfig) {totalLen : ℕ}
    (hpos : 0 < totalLen) (hlt : totalLen < 2 ^ 64) (V : State) :
    finalizeState { cfg with lengthOrder := .hiLo } totalLen V ≠
      finalizeState { cfg with lengthOrder := .loHi } totalLen V := by
  intro heq
  have hinj := finalizeAfterLength_injective cfg heq
  have hlen := (injectLength_hiLo_eq_loHi_iff totalLen V).mp hinj
  have hnat := congrArg BitVec.toNat hlen
  simp only [lenLo, lenHi, BitVec.toNat_ofNat, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
    Nat.zero_mod] at hnat
  omega

/-- Concrete `"abc"` witness (`L = 3`) showing Section 5.1 and Appendix D diverge on the
pre-truncation final state. -/
theorem finalizeState_hiLo_ne_loHi_abc (cfg : FrogBardConfig) (V : State) :
    finalizeState { cfg with lengthOrder := .hiLo } (asciiBytes "abc").length V ≠
      finalizeState { cfg with lengthOrder := .loHi } (asciiBytes "abc").length V :=
  finalizeState_hiLo_ne_loHi_of_pos_lt cfg (by decide) (by decide) V

/-! ### 5. Bridge to `CslibFrontier.Crypto.Primitives.Hash.Sponge` -/

/-- Word-wise XOR of two 2048-bit states. -/
@[expose] def xorState (A B : State) : State :=
  fun v l ↦ A v l ^^^ B v l

@[simp]
theorem xorState_self_right (A B : State) : xorState (xorState A B) B = A := by
  funext v l
  simp [xorState, BitVec.xor_assoc]

/-- Pack a 128-byte block into the 1024-bit rate `BitString 1024`. -/
@[expose] def block128ToBits (B : Block128) : BitString 1024 :=
  halfStateToBits (block128ToRate B)

private lemma halfStateOfBits_toBits (H : HalfState) :
    halfStateOfBits (halfStateToBits H) = H := by
  funext v l
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  change (BitString.equivBitVec fun b' : Fin 64 ↦
      halfStateToBits H ⟨512 * v.val + 64 * l.val + b'.val, by omega⟩).getLsbD b =
    (H v l).getLsbD b
  rw [show b = (⟨b, hb⟩ : Fin 64).val from rfl, BitString.getLsbD_equivBitVec,
    halfStateToBits_apply]
  have h1 : (512 * v.val + 64 * l.val + b) / 512 = v.val := by omega
  have h2 : (512 * v.val + 64 * l.val + b) % 512 / 64 = l.val := by omega
  have h3 : (512 * v.val + 64 * l.val + b) % 64 = b := by omega
  simp [h1, h2, h3]

private lemma halfStateToBits_ofBits (bits : BitString 1024) :
    halfStateToBits (halfStateOfBits bits) = bits := by
  funext k
  rw [halfStateToBits_apply]
  change (BitString.equivBitVec fun b : Fin 64 ↦
      bits ⟨512 * (k.val / 512) + 64 * (k.val % 512 / 64) + b.val, by omega⟩).getLsbD
    (k.val % 64) = bits k
  rw [show k.val % 64 = (⟨k.val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64).val from rfl,
    BitString.getLsbD_equivBitVec]
  congr 1
  ext
  dsimp
  omega

private lemma block128ToBits_injective : Function.Injective block128ToBits := by
  have hhalf : Function.Injective halfStateToBits :=
    Function.LeftInverse.injective halfStateOfBits_toBits
  have hrate : Function.Injective block128ToRate :=
    Function.LeftInverse.injective rateToBlock128_block128ToRate
  exact hhalf.comp hrate

/-- `State ≃ BitString 1024 × BitString 1024` shifted by `V0` so `V0 ↦ (0, 0)`. -/
def shiftedStateEquiv (V0 : State) : State ≃ BitString 1024 × BitString 1024 where
  toFun V :=
    (halfStateToBits (stateRate (xorState V V0)),
     halfStateToBits (stateCapacity (xorState V V0)))
  invFun rc :=
    xorState (stateOfRateCapacity (halfStateOfBits rc.1, halfStateOfBits rc.2)) V0
  left_inv V := by
    dsimp only
    rw [halfStateOfBits_toBits, halfStateOfBits_toBits]
    have hrc : stateOfRateCapacity (stateRate (xorState V V0), stateCapacity (xorState V V0)) =
        xorState V V0 := by
      funext v l
      fin_cases v <;> rfl
    rw [hrc, xorState_self_right]
  right_inv rc := by
    dsimp only
    rw [xorState_self_right]
    have hr : stateRate (stateOfRateCapacity (halfStateOfBits rc.1, halfStateOfBits rc.2)) =
        halfStateOfBits rc.1 := by
      funext i l
      fin_cases i <;> rfl
    have hc : stateCapacity (stateOfRateCapacity (halfStateOfBits rc.1, halfStateOfBits rc.2)) =
        halfStateOfBits rc.2 := by
      funext i l
      fin_cases i <;> rfl
    rw [hr, hc, halfStateToBits_ofBits, halfStateToBits_ofBits]

private lemma bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private lemma shiftedStateEquiv_init (V0 : State) : shiftedStateEquiv V0 V0 = 0 := by
  apply Prod.ext <;> funext k <;>
    simp [shiftedStateEquiv, halfStateToBits_apply, stateRate_apply, stateCapacity_apply, xorState]
  all_goals rfl

private lemma shiftedStateEquiv_xorRate (V0 V : State) (B : Block128) :
    shiftedStateEquiv V0 (xorRate V B) =
      ((shiftedStateEquiv V0 V).1 + block128ToBits B, (shiftedStateEquiv V0 V).2) := by
  apply Prod.ext
  · funext k
    simp only [shiftedStateEquiv, Equiv.coe_fn_mk, Pi.add_apply, bool_add_eq_xor,
      halfStateToBits_apply, stateRate_apply, xorState, xorRate, block128ToBits]
    have hlt : k.val / 512 < 2 := by omega
    simp only [hlt, ↓reduceDIte, BitVec.getLsbD_xor]
    have hcomm : ∀ a b c : Bool, ((a ^^ c) ^^ b) = ((a ^^ b) ^^ c) := by
      intro a b c; cases a <;> cases b <;> cases c <;> rfl
    exact hcomm _ _ _
  · funext k
    simp only [shiftedStateEquiv, Equiv.coe_fn_mk, halfStateToBits_apply, stateCapacity_apply,
      xorState, xorRate]
    have hnotlt : ¬ (k.val / 512 + 2 < 2) := by omega
    simp [hnotlt]

/-- IV-shifted conjugate of the FrogBard-512 permutation on `BitString 1024 × BitString 1024`,
sending `initState cfg` to the zero sponge origin `(0, 0)`. -/
def shiftedSpongePerm (cfg : FrogBardConfig) :
    BitString 1024 × BitString 1024 → BitString 1024 × BitString 1024 :=
  fun x ↦ shiftedStateEquiv (initState cfg)
    (perm cfg.rc cfg.sboxSchedule ((shiftedStateEquiv (initState cfg)).symm x))

/-- `shiftedSpongePerm cfg` is a bijection on `BitString 1024 × BitString 1024`. -/
theorem shiftedSpongePerm_bijective (cfg : FrogBardConfig) :
    Function.Bijective (shiftedSpongePerm cfg) :=
  (shiftedStateEquiv (initState cfg)).bijective.comp
    ((perm_bijective cfg.rc cfg.sboxSchedule).comp
      (shiftedStateEquiv (initState cfg)).symm.bijective)

/-- Exact conjugacy between FrogBard-512 block absorption and `Cslib.Crypto.Sponge.absorb`
(`CslibFrontier.Crypto.Primitives.Hash.Sponge`). -/
theorem absorb_shiftedSpongePerm_eq (cfg : FrogBardConfig) (blocks : List Block128) :
    Cslib.Crypto.Sponge.absorb (shiftedSpongePerm cfg) (blocks.map block128ToBits) =
      shiftedStateEquiv (initState cfg) (absorbBlocks cfg (initState cfg) blocks) := by
  induction blocks using List.reverseRecOn with
  | nil =>
    simp [Cslib.Crypto.Sponge.absorb_nil, absorbBlocks, shiftedStateEquiv_init]
  | append_singleton bs B ih =>
    rw [List.map_append, List.map_singleton, Cslib.Crypto.Sponge.absorb_concat, ih,
      absorbBlocks_append]
    simp only [absorbBlocks, List.foldl_cons, List.foldl_nil, absorbBlock, shiftedSpongePerm]
    rw [← shiftedStateEquiv_xorRate, Equiv.symm_apply_apply]

/-- Capacity collision transfer from `Cslib.Crypto.Sponge.capacityCollision_or_zeroCapacity`:
if two distinct messages produce equal post-absorption capacity `(V₂, V₃)`, then the shifted
FrogBard-512 sponge permutation exhibits either an internal capacity collision or a zero-capacity
hit on their absorption inputs. -/
theorem frogBard512_capacityCollision_or_zeroCapacity (cfg : FrogBardConfig)
    {m₁ m₂ : List Byte} (hne : m₁ ≠ m₂)
    (hcap : stateCapacity (absorbBlocks cfg (initState cfg) (padMessage m₁)) =
            stateCapacity (absorbBlocks cfg (initState cfg) (padMessage m₂))) :
    let ms₁ := (padMessage m₁).map block128ToBits
    let ms₂ := (padMessage m₂).map block128ToBits
    let P := shiftedSpongePerm cfg
    let Q := fun x ↦ Cslib.Crypto.Sponge.IsInput P ms₁ x ∨ Cslib.Crypto.Sponge.IsInput P ms₂ x
    Cslib.Crypto.Sponge.ImageCollision P Prod.snd Q ∨ Cslib.Crypto.Sponge.ZeroCapacity P Q := by
  have hms_ne : (padMessage m₁).map block128ToBits ≠ (padMessage m₂).map block128ToBits :=
    fun h ↦ hne (padMessage_injective (List.map_injective_iff.mpr block128ToBits_injective h))
  have hcap_bits :
      (Cslib.Crypto.Sponge.absorb (shiftedSpongePerm cfg)
        ((padMessage m₁).map block128ToBits)).2 =
      (Cslib.Crypto.Sponge.absorb (shiftedSpongePerm cfg)
        ((padMessage m₂).map block128ToBits)).2 := by
    rw [absorb_shiftedSpongePerm_eq, absorb_shiftedSpongePerm_eq]
    funext k
    simp only [shiftedStateEquiv, Equiv.coe_fn_mk, halfStateToBits_apply, stateCapacity_apply,
      xorState]
    have hword :
        absorbBlocks cfg (initState cfg) (padMessage m₁) ⟨k.val / 512 + 2, by omega⟩
          ⟨k.val % 512 / 64, by omega⟩ =
        absorbBlocks cfg (initState cfg) (padMessage m₂) ⟨k.val / 512 + 2, by omega⟩
          ⟨k.val % 512 / 64, by omega⟩ :=
      congrFun (congrFun hcap ⟨k.val / 512, by omega⟩) ⟨k.val % 512 / 64, by omega⟩
    rw [hword]
  exact Cslib.Crypto.Sponge.capacityCollision_or_zeroCapacity (shiftedSpongePerm cfg)
    ((padMessage m₁).map block128ToBits) ((padMessage m₂).map block128ToBits) hms_ne hcap_bits

/-- Absorbed-output collision transfer via `Cslib.Crypto.Sponge.badEvent_of_out_eq`:
for any extraction map `out : State → O`, distinct messages yielding equal post-absorption
outputs force an output collision, internal capacity collision, or zero-capacity hit. -/
theorem frogBard512_badEvent_of_absorbed_out_eq {O : Type*} (cfg : FrogBardConfig)
    (out : State → O) {m₁ m₂ : List Byte} (hne : m₁ ≠ m₂)
    (hout : out (absorbBlocks cfg (initState cfg) (padMessage m₁)) =
            out (absorbBlocks cfg (initState cfg) (padMessage m₂))) :
    let ms₁ := (padMessage m₁).map block128ToBits
    let ms₂ := (padMessage m₂).map block128ToBits
    let P := shiftedSpongePerm cfg
    let outBits := fun x ↦ out ((shiftedStateEquiv (initState cfg)).symm x)
    let Q := fun x ↦ Cslib.Crypto.Sponge.IsInput P ms₁ x ∨ Cslib.Crypto.Sponge.IsInput P ms₂ x
    Cslib.Crypto.Sponge.ImageCollision P outBits Q ∨
      Cslib.Crypto.Sponge.ZeroCapacity P Q ∨
      Cslib.Crypto.Sponge.ImageCollision P Prod.snd Q := by
  have hms₁ : (padMessage m₁).map block128ToBits ≠ [] := by
    simp [padMessage]
  have hms₂ : (padMessage m₂).map block128ToBits ≠ [] := by
    simp [padMessage]
  have hms_ne : (padMessage m₁).map block128ToBits ≠ (padMessage m₂).map block128ToBits :=
    fun h ↦ hne (padMessage_injective (List.map_injective_iff.mpr block128ToBits_injective h))
  have hout' :
      out ((shiftedStateEquiv (initState cfg)).symm
        (Cslib.Crypto.Sponge.absorb (shiftedSpongePerm cfg)
          ((padMessage m₁).map block128ToBits))) =
      out ((shiftedStateEquiv (initState cfg)).symm
        (Cslib.Crypto.Sponge.absorb (shiftedSpongePerm cfg)
          ((padMessage m₂).map block128ToBits))) := by
    rw [absorb_shiftedSpongePerm_eq, absorb_shiftedSpongePerm_eq,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hout
  exact Cslib.Crypto.Sponge.badEvent_of_out_eq (shiftedSpongePerm cfg)
    (fun x ↦ out ((shiftedStateEquiv (initState cfg)).symm x)) hms₁ hms₂ hms_ne hout'

/-! ### 6. Incremental streaming mode and arbitrary segmentation (`§7.4, §9.1, §9.3`) -/

/-- State of the incremental streaming FrogBard-512 API (`main.tex:412, 461`). -/
@[ext]
structure StreamState where
  /-- Current absorbed 2048-bit permutation state. -/
  state : State
  /-- Unabsorbed buffered bytes (maintains `buf.length < 128`). -/
  buf : List Byte
  /-- Total message byte length absorbed so far. -/
  totalLen : ℕ

/-- Initialize a streaming FrogBard-512 context (`V^{(0)} = P(IV)`, empty buffer, length 0). -/
@[expose] def streamInit (cfg : FrogBardConfig) : StreamState where
  state := initState cfg
  buf := []
  totalLen := 0

/-- Feed an arbitrary byte chunk into a streaming FrogBard-512 context. -/
@[expose] def streamUpdate (cfg : FrogBardConfig) (st : StreamState) (chunk : List Byte) :
    StreamState :=
  let combined := st.buf ++ chunk
  { state := absorbBlocks cfg st.state (fullBlocks combined)
    buf := tailBytes combined
    totalLen := st.totalLen + chunk.length }

/-- Finalize a streaming context into its 64-byte digest. -/
@[expose] def streamFinalize (cfg : FrogBardConfig) (st : StreamState) : List Byte :=
  let V_abs := absorbBlock cfg st.state (padFinalBlock st.buf)
  squeezeDigest (finalizeState cfg st.totalLen V_abs)

/-- Streaming updates compose associatively across arbitrary chunk boundaries. -/
theorem streamUpdate_append (cfg : FrogBardConfig) (st : StreamState) (c₁ c₂ : List Byte) :
    streamUpdate cfg (streamUpdate cfg st c₁) c₂ = streamUpdate cfg st (c₁ ++ c₂) := by
  have hprefix :
      (fullBlocks (st.buf ++ c₁)).flatMap block128ToBytes ++ tailBytes (st.buf ++ c₁) =
        st.buf ++ c₁ :=
    fullBlocks_flatMap_append_tailBytes (st.buf ++ c₁)
  have hdvd : 128 ∣ ((fullBlocks (st.buf ++ c₁)).flatMap block128ToBytes).length := by
    refine ⟨(fullBlocks (st.buf ++ c₁)).length, ?_⟩
    rw [List.length_flatMap]
    have hconst : ∀ B ∈ fullBlocks (st.buf ++ c₁), (block128ToBytes B).length = 128 := fun B _ ↦
      length_block128ToBytes B
    rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hcomb : st.buf ++ (c₁ ++ c₂) =
      (fullBlocks (st.buf ++ c₁)).flatMap block128ToBytes ++ (tailBytes (st.buf ++ c₁) ++ c₂) := by
    conv_lhs => rw [← List.append_assoc, ← hprefix, List.append_assoc]
  have hfull_pref :
      fullBlocks ((fullBlocks (st.buf ++ c₁)).flatMap block128ToBytes) =
        fullBlocks (st.buf ++ c₁) := by
    have hall : ∀ bs : List Block128, fullBlocks (bs.flatMap block128ToBytes) = bs := by
      intro bs
      induction bs with
      | nil => rfl
      | cons B rest ih =>
        rw [List.flatMap_cons, fullBlocks_append_of_dvd ⟨1, by simp⟩, ih]
        have h1 : fullBlocks (block128ToBytes B) = [B] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [fullBlocks, List.length_ofFn, length_block128ToBytes] at hi1
            have hi0 : i = 0 := by omega
            subst hi0
            simp only [fullBlocks, List.getElem_ofFn, Nat.mul_zero, List.drop_zero,
              List.getElem_cons_zero]
            rw [List.take_of_length_le (by simp), bytesToBlock128_block128ToBytes]
        rw [h1]
        rfl
    exact hall (fullBlocks (st.buf ++ c₁))
  ext1
  · simp only [streamUpdate]
    rw [hcomb, fullBlocks_append_of_dvd hdvd, hfull_pref, absorbBlocks_append]
  · simp only [streamUpdate]
    rw [hcomb, tailBytes_append_of_dvd hdvd]
  · simp only [streamUpdate, List.length_append, Nat.add_assoc]

/-- Streaming FrogBard-512 over any partition `chunks` produces the exact same 64-byte digest
as one-shot `frogBard512 cfg chunks.flatten` (`§7.4, §9.1, §9.3`, `main.tex:412, 461, 467`). -/
theorem streamFinalize_foldl_eq_frogBard512 (cfg : FrogBardConfig) (chunks : List (List Byte)) :
    streamFinalize cfg (chunks.foldl (streamUpdate cfg) (streamInit cfg)) =
      frogBard512 cfg chunks.flatten := by
  have hfold : ∀ (cs : List (List Byte)) (acc : List Byte),
      cs.foldl (streamUpdate cfg) (streamUpdate cfg (streamInit cfg) acc) =
        streamUpdate cfg (streamInit cfg) (acc ++ cs.flatten) := by
    intro cs
    induction cs with
    | nil =>
      intro acc
      simp
    | cons c rest ih =>
      intro acc
      rw [List.foldl_cons, streamUpdate_append, ih, List.flatten_cons, List.append_assoc]
  have hinit : streamUpdate cfg (streamInit cfg) [] = streamInit cfg := by
    ext1 <;> simp [streamUpdate, streamInit, fullBlocks, tailBytes, absorbBlocks]
  have hst : chunks.foldl (streamUpdate cfg) (streamInit cfg) =
      streamUpdate cfg (streamInit cfg) chunks.flatten := by
    conv_lhs => rw [← hinit]
    rw [hfold chunks [], List.nil_append]
  rw [hst]
  simp only [streamFinalize, streamUpdate, streamInit, List.nil_append, Nat.zero_add,
    frogBard512, padMessage]
  rw [absorbBlocks_append]
  rfl

/-! ### 7. Four-way independent-message SIMD execution (`§7.3`, `main.tex:404-409`) -/

/-- A 256-bit SIMD register holding the corresponding 64-bit word across 4 independent states
(`main.tex:407`). -/
public abbrev Vec4Word := Fin 4 → Word

/-- Four independent 2048-bit states packed in SIMD lane-major layout `X_{v,l}` (`main.tex:407`). -/
public abbrev Vec4State := Fin 4 → Fin 8 → Vec4Word

/-- Pack four independent states into SIMD lane-major layout. -/
@[expose] def pack4State (Ss : Fin 4 → State) : Vec4State :=
  fun v l lane ↦ Ss lane v l

/-- Unpack a SIMD lane-major state back into four independent scalar states. -/
@[expose] def unpack4State (X : Vec4State) : Fin 4 → State :=
  fun lane v l ↦ X v l lane

/-- Bijection between four scalar states and the 4-way SIMD state layout (`main.tex:407`). -/
def pack4StateEquiv : (Fin 4 → State) ≃ Vec4State where
  toFun := pack4State
  invFun := unpack4State
  left_inv _ := rfl
  right_inv _ := rfl

/-- Four-way SIMD evaluation of `perm` across four independent states. -/
@[expose] def perm4Way (rc : RoundConstants) (sched : Fin 16 → Fin 4 → Fin 4)
    (X : Vec4State) : Vec4State :=
  pack4State fun lane ↦ perm rc sched (unpack4State X lane)

/-- Four-way SIMD FrogBard-512 hashing of four equal-length independent messages
(`§7.3`, `main.tex:404-409`). -/
@[expose] def frogBard512FourWay (cfg : FrogBardConfig) (msgs : Fin 4 → List Byte)
    (_heq : ∀ i j : Fin 4, (msgs i).length = (msgs j).length) : Fin 4 → List Byte :=
  let init4 : Vec4State := perm4Way cfg.rc cfg.sboxSchedule (pack4State fun _ ↦ cfg.iv)
  let nBlocks := (padMessage (msgs 0)).length
  let step : Vec4State → Fin nBlocks → Vec4State := fun X idx ↦
    let X' := pack4State fun lane ↦
      xorRate (unpack4State X lane) ((padMessage (msgs lane)).getD idx.val (fun _ ↦ 0#8))
    perm4Way cfg.rc cfg.sboxSchedule X'
  let abs4 := (List.finRange nBlocks).foldl step init4
  fun lane ↦
    squeezeDigest (finalizeState cfg (msgs lane).length (unpack4State abs4 lane))

/-- Four-way SIMD FrogBard-512 produces the exact same 64-byte digest in every lane `k` as the
scalar sequential evaluation `frogBard512 cfg (msgs k)` (`§7.3, §9.1`, `main.tex:405-409, 461`). -/
theorem frogBard512FourWay_lane_eq (cfg : FrogBardConfig) (msgs : Fin 4 → List Byte)
    (heq : ∀ i j : Fin 4, (msgs i).length = (msgs j).length) (k : Fin 4) :
    frogBard512FourWay cfg msgs heq k = frogBard512 cfg (msgs k) := by
  have hlen : (padMessage (msgs k)).length = (padMessage (msgs 0)).length := by
    simp [padMessage, heq k 0]
  unfold frogBard512FourWay frogBard512
  dsimp only
  congr 2
  let nBlocks := (padMessage (msgs 0)).length
  let step : Vec4State → Fin nBlocks → Vec4State := fun X idx ↦
    let X' := pack4State fun lane ↦
      xorRate (unpack4State X lane) ((padMessage (msgs lane)).getD idx.val (fun _ ↦ 0#8))
    perm4Way cfg.rc cfg.sboxSchedule X'
  have hfold : ∀ (idxs : List (Fin nBlocks)) (X : Vec4State),
      unpack4State (idxs.foldl step X) k =
        (idxs.map fun idx ↦ (padMessage (msgs k)).getD idx.val (fun _ ↦ 0#8)).foldl
          (absorbBlock cfg) (unpack4State X k) := by
    intro idxs
    induction idxs with
    | nil =>
      intro X; rfl
    | cons idx rest ih =>
      intro X
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih]
      rfl
  rw [hfold]
  have hlist :
      ((List.finRange nBlocks).map fun idx ↦ (padMessage (msgs k)).getD idx.val (fun _ ↦ 0#8)) =
        padMessage (msgs k) := by
    apply List.ext_getElem
    · simp [nBlocks, hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hlist]
  rfl

/-! ### 8. Domain-separated tree mode (`§5.2`, `main.tex:345-371`) -/

/-- Exact 16-byte leaf domain tag `"FrogBardTreeL1\0\0"` (`main.tex:350`). -/
@[expose] def treeLeafTag : List Byte :=
  asciiBytes "FrogBardTreeL1" ++ [0#8, 0#8]

/-- Exact 16-byte parent domain tag `"FrogBardTreeP1\0\0"` (`main.tex:356`). -/
@[expose] def treeParentTag : List Byte :=
  asciiBytes "FrogBardTreeP1" ++ [0#8, 0#8]

/-- Exact 16-byte root domain tag `"FrogBardTreeR1\0\0"` (`main.tex:362`). -/
@[expose] def treeRootTag : List Byte :=
  asciiBytes "FrogBardTreeR1" ++ [0#8, 0#8]

/-- Default tree-mode leaf chunk size `C = 2²⁰` bytes (1 MiB, `main.tex:346`). -/
@[expose] def treeChunkSize : ℕ := 2 ^ 20

theorem length_treeLeafTag : treeLeafTag.length = 16 := by decide
theorem length_treeParentTag : treeParentTag.length = 16 := by decide
theorem length_treeRootTag : treeRootTag.length = 16 := by decide

/-- The three 16-byte tree-mode domain tags are pairwise distinct (`main.tex:350, 356, 362`). -/
theorem treeTag_pairwise_ne :
    treeLeafTag ≠ treeParentTag ∧ treeLeafTag ≠ treeRootTag ∧ treeParentTag ≠ treeRootTag := by
  decide

/-- Leaf message encoding `D_L ‖ LE(i) ‖ LE(|C_i|) ‖ C_i` (`§5.2`, `main.tex:348`). -/
@[expose] def leafMessage (idx : ℕ) (chunk : List Byte) : List Byte :=
  treeLeafTag ++ toLe64List (BitVec.ofNat 64 idx) ++
    toLe64List (BitVec.ofNat 64 chunk.length) ++ chunk

/-- Parent message encoding `D_P ‖ LE(ℓ) ‖ LE(k) ‖ L ‖ R` (`§5.2`, `main.tex:354-356`),
where `isUnary = true` sets `k = 1` and `R = 0^{64}` and `isUnary = false` sets `k = 2`. -/
@[expose] def parentMessage (level : ℕ) (isUnary : Bool) (left right : List Byte) : List Byte :=
  treeParentTag ++ toLe64List (BitVec.ofNat 64 level) ++
    toLe64List (if isUnary then 1#64 else 2#64) ++ left ++
    (if isUnary then List.replicate 64 0#8 else right)

/-- Bound root message encoding `D_R ‖ LE(F) ‖ LE(C) ‖ LE(N) ‖ LE(h) ‖ R_int`
(`§5.2`, `main.tex:360-362`). -/
@[expose] def rootMessage (fileSize chunkSize numLeaves height : ℕ)
    (internalRoot : List Byte) : List Byte :=
  treeRootTag ++ toLe64List (BitVec.ofNat 64 fileSize) ++
    toLe64List (BitVec.ofNat 64 chunkSize) ++
    toLe64List (BitVec.ofNat 64 numLeaves) ++
    toLe64List (BitVec.ofNat 64 height) ++ internalRoot

/-- Every valid parent message has exact length 160 bytes (`main.tex:352`). -/
theorem length_parentMessage (level : ℕ) (isUnary : Bool) {left right : List Byte}
    (hL : left.length = 64) (hR : isUnary = true ∨ right.length = 64) :
    (parentMessage level isUnary left right).length = 160 := by
  cases isUnary with
  | false =>
    have hR' : right.length = 64 := hR.resolve_left (by decide)
    simp [parentMessage, length_treeParentTag, hL, hR']
  | true =>
    simp [parentMessage, length_treeParentTag, hL]

/-- Every valid bound root message has exact length 112 bytes (`main.tex:360`: `16 + 4·8 + 64`). -/
theorem length_rootMessage (fileSize chunkSize numLeaves height : ℕ)
    {internalRoot : List Byte} (hR : internalRoot.length = 64) :
    (rootMessage fileSize chunkSize numLeaves height internalRoot).length = 112 := by
  simp [rootMessage, length_treeRootTag, hR]

/-- Leaf, parent, and root encodings are strictly domain-separated across all inputs (`§5.2`). -/
theorem treeMessage_domain_separated (idx level fileSize chunkSize numLeaves height : ℕ)
    (isUnary : Bool) (chunk left right internalRoot : List Byte) :
    leafMessage idx chunk ≠ parentMessage level isUnary left right ∧
    leafMessage idx chunk ≠ rootMessage fileSize chunkSize numLeaves height internalRoot ∧
    parentMessage level isUnary left right ≠
      rootMessage fileSize chunkSize numLeaves height internalRoot := by
  have h1 : ∀ (a b c d : List Byte), a.length = 16 → c.length = 16 → a ≠ c →
      a ++ b ≠ c ++ d := by
    intro a b c d ha hc hne h
    exact hne (List.append_inj_left h (ha.trans hc.symm))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [leafMessage, parentMessage, List.append_assoc] using
      h1 treeLeafTag _ treeParentTag _ length_treeLeafTag length_treeParentTag treeTag_pairwise_ne.1
  · simpa only [leafMessage, rootMessage, List.append_assoc] using
      h1 treeLeafTag _ treeRootTag _ length_treeLeafTag length_treeRootTag treeTag_pairwise_ne.2.1
  · simpa only [parentMessage, rootMessage, List.append_assoc] using
      h1 treeParentTag _ treeRootTag _ length_treeParentTag length_treeRootTag
        treeTag_pairwise_ne.2.2

private lemma ofNat64_injective {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have hn := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hn

/-- Leaf message encoding is injective for all 64-bit leaf indices (`main.tex:348`). -/
theorem leafMessage_injective {i₁ i₂ : ℕ} {c₁ c₂ : List Byte}
    (hi₁ : i₁ < 2 ^ 64) (hi₂ : i₂ < 2 ^ 64)
    (h : leafMessage i₁ c₁ = leafMessage i₂ c₂) :
    i₁ = i₂ ∧ c₁ = c₂ := by
  simp only [leafMessage, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have hi_eq := List.append_inj_left h1 (by simp)
  have h2 := List.append_inj_right h1 (by simp)
  have h3 := List.append_inj_right h2 (by simp)
  exact ⟨ofNat64_injective hi₁ hi₂ (toLe64List_injective hi_eq), h3⟩

/-- Parent message encoding is injective for 64-bit levels and 64-byte child digests
(`main.tex:354-356`). -/
theorem parentMessage_injective {l₁ l₂ : ℕ} {u₁ u₂ : Bool} {L₁ L₂ R₁ R₂ : List Byte}
    (hl₁ : l₁ < 2 ^ 64) (hl₂ : l₂ < 2 ^ 64) (hL₁ : L₁.length = 64) (hL₂ : L₂.length = 64)
    (h : parentMessage l₁ u₁ L₁ R₁ = parentMessage l₂ u₂ L₂ R₂) :
    l₁ = l₂ ∧ u₁ = u₂ ∧ L₁ = L₂ ∧ (u₁ = false → R₁ = R₂) := by
  simp only [parentMessage, List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have hlev := List.append_inj_left h1 (by simp)
  have h2 := List.append_inj_right h1 (by simp)
  have hu_list := List.append_inj_left h2 (by simp)
  have h3 := List.append_inj_right h2 (by simp)
  have hL := List.append_inj_left h3 (hL₁.trans hL₂.symm)
  have hR := List.append_inj_right h3 (hL₁.trans hL₂.symm)
  have hu_word : (if u₁ then (1#64 : Word) else 2#64) = (if u₂ then 1#64 else 2#64) :=
    toLe64List_injective hu_list
  have hu : u₁ = u₂ := by
    cases u₁ <;> cases u₂
    · rfl
    · exact absurd hu_word (by decide)
    · exact absurd hu_word (by decide)
    · rfl
  refine ⟨ofNat64_injective hl₁ hl₂ (toLe64List_injective hlev), hu, hL, ?_⟩
  intro hf
  subst hu
  simpa [hf] using hR

/-- Root message encoding is injective on all 64-bit metadata fields and internal root digests
(`main.tex:360-362`). -/
theorem rootMessage_injective {F₁ F₂ C₁ C₂ N₁ N₂ h₁ h₂ : ℕ} {R₁ R₂ : List Byte}
    (hF₁ : F₁ < 2 ^ 64) (hF₂ : F₂ < 2 ^ 64) (hC₁ : C₁ < 2 ^ 64) (hC₂ : C₂ < 2 ^ 64)
    (hN₁ : N₁ < 2 ^ 64) (hN₂ : N₂ < 2 ^ 64) (hh₁ : h₁ < 2 ^ 64) (hh₂ : h₂ < 2 ^ 64)
    (heq : rootMessage F₁ C₁ N₁ h₁ R₁ = rootMessage F₂ C₂ N₂ h₂ R₂) :
    F₁ = F₂ ∧ C₁ = C₂ ∧ N₁ = N₂ ∧ h₁ = h₂ ∧ R₁ = R₂ := by
  simp only [rootMessage, List.append_assoc] at heq
  have s0 := List.append_cancel_left heq
  have eF := List.append_inj_left s0 (by simp)
  have s1 := List.append_inj_right s0 (by simp)
  have eC := List.append_inj_left s1 (by simp)
  have s2 := List.append_inj_right s1 (by simp)
  have eN := List.append_inj_left s2 (by simp)
  have s3 := List.append_inj_right s2 (by simp)
  have eH := List.append_inj_left s3 (by simp)
  have eR := List.append_inj_right s3 (by simp)
  exact ⟨ofNat64_injective hF₁ hF₂ (toLe64List_injective eF),
    ofNat64_injective hC₁ hC₂ (toLe64List_injective eC),
    ofNat64_injective hN₁ hN₂ (toLe64List_injective eN),
    ofNat64_injective hh₁ hh₂ (toLe64List_injective eH), eR⟩

/-- Slice a nonempty byte list into chunks of size `chunkSize` (helper for `splitLeaves`). -/
def splitLeavesAux (chunkSize : ℕ) (hpos : 0 < chunkSize) : List Byte → List (List Byte)
  | [] => []
  | b :: bs =>
    let full := b :: bs
    full.take chunkSize :: splitLeavesAux chunkSize hpos (full.drop chunkSize)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Split a file into tree-mode leaves of at most `chunkSize` bytes; the empty file yields one
zero-length leaf `[[]]` (`main.tex:346, 350`). -/
def splitLeaves (chunkSize : ℕ) (msg : List Byte) : List (List Byte) :=
  if h : 0 < chunkSize ∧ msg ≠ [] then
    splitLeavesAux chunkSize h.1 msg
  else
    [msg]

theorem splitLeaves_nil (chunkSize : ℕ) : splitLeaves chunkSize [] = [[]] := by
  simp [splitLeaves]

theorem splitLeaves_ne_nil (chunkSize : ℕ) (msg : List Byte) :
    splitLeaves chunkSize msg ≠ [] := by
  unfold splitLeaves
  split_ifs with h
  · rcases msg with _ | ⟨b, bs⟩
    · exact absurd rfl h.2
    · rw [splitLeavesAux]
      exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _

/-- One reduction level of the binary Merkle tree (`main.tex:352-356`), pairing adjacent nodes
and wrapping a trailing odd node in a unary parent (`k = 1`, `R = 0^{64}`). -/
@[expose] def reduceLevel (hashFn : List Byte → List Byte) (level : ℕ) :
    List (List Byte) → List (List Byte)
  | [] => []
  | [l] => [hashFn (parentMessage level true l [])]
  | l :: r :: rest =>
    hashFn (parentMessage level false l r) :: reduceLevel hashFn level rest

theorem length_reduceLevel (hashFn : List Byte → List Byte) (level : ℕ)
    (nodes : List (List Byte)) :
    (reduceLevel hashFn level nodes).length = (nodes.length + 1) / 2 := by
  match nodes with
  | [] => rfl
  | [_] => simp [reduceLevel]
  | l :: r :: rest =>
    simp only [reduceLevel, List.length_cons, length_reduceLevel hashFn level rest]
    omega

/-- Iterated binary tree reduction returning `(internalRoot, height)` (`main.tex:358-362`). -/
def reduceTree (hashFn : List Byte → List Byte) (level : ℕ) :
    List (List Byte) → List Byte × ℕ
  | [] => (List.replicate 64 0#8, level)
  | [root] => (root, level)
  | l :: r :: rest =>
    reduceTree hashFn (level + 1) (reduceLevel hashFn level (l :: r :: rest))
termination_by nodes => nodes.length
decreasing_by
  rw [length_reduceLevel]
  simp only [List.length_cons]
  omega

/-- Domain-separated FrogBard-512 tree-mode hash (`§5.2`, `main.tex:345-363`). -/
def frogBard512Tree (cfg : FrogBardConfig) (chunkSize : ℕ) (msg : List Byte) : List Byte :=
  let leaves := splitLeaves chunkSize msg
  let leafMsgs := leaves.mapIdx fun idx chunk ↦ leafMessage idx chunk
  let leafDigests := leafMsgs.map (frogBard512 cfg)
  let (internalRoot, height) := reduceTree (frogBard512 cfg) 0 leafDigests
  frogBard512 cfg (rootMessage msg.length chunkSize leaves.length height internalRoot)

/-- Tree-mode FrogBard-512 always outputs a 64-byte (512-bit) digest. -/
@[simp]
theorem length_frogBard512Tree (cfg : FrogBardConfig) (chunkSize : ℕ) (msg : List Byte) :
    (frogBard512Tree cfg chunkSize msg).length = 64 :=
  length_frogBard512 cfg _

/-- Four-way batched message hashing (`§5.2`, `main.tex:371`): full groups of 4 equal-length
messages use `frogBard512FourWay`, while unequal or trailing messages use scalar `frogBard512`. -/
def hashBatch4 (cfg : FrogBardConfig) : List (List Byte) → List (List Byte)
  | m0 :: m1 :: m2 :: m3 :: rest =>
    if h : m0.length = m1.length ∧ m0.length = m2.length ∧ m0.length = m3.length then
      let msgs : Fin 4 → List Byte := ![m0, m1, m2, m3]
      let heq : ∀ i j : Fin 4, (msgs i).length = (msgs j).length := fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [msgs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          omega
      let outs := frogBard512FourWay cfg msgs heq
      outs 0 :: outs 1 :: outs 2 :: outs 3 :: hashBatch4 cfg rest
    else
      frogBard512 cfg m0 :: hashBatch4 cfg (m1 :: m2 :: m3 :: rest)
  | m :: rest => frogBard512 cfg m :: hashBatch4 cfg rest
  | [] => []
termination_by ms => ms.length

/-- Four-way SIMD batching produces the exact same digest list as sequential scalar hashing
for every batch of leaf or parent messages (`main.tex:371, 461`). -/
theorem hashBatch4_eq_map (cfg : FrogBardConfig) (ms : List (List Byte)) :
    hashBatch4 cfg ms = ms.map (frogBard512 cfg) := by
  match ms with
  | [] => simp [hashBatch4]
  | [m] => simp [hashBatch4]
  | [m0, m1] => simp [hashBatch4]
  | [m0, m1, m2] => simp [hashBatch4]
  | m0 :: m1 :: m2 :: m3 :: rest =>
    rw [hashBatch4]
    split_ifs with h
    · have ih := hashBatch4_eq_map cfg rest
      simp only [frogBard512FourWay_lane_eq, ih, List.map_cons]
      rfl
    · have ih := hashBatch4_eq_map cfg (m1 :: m2 :: m3 :: rest)
      rw [ih]
      rfl
termination_by ms.length

/-! ### 9. Generic sponge targets (`§6`) and ideal 512-bit binomial avalanche moments (`§9.3`) -/

/-- Generic ideal-permutation collision work exponent `min(n / 2, c / 2)` (`§6`, `main.tex:377`). -/
@[expose] def spongeCollisionWorkExp (n c : ℕ) : ℕ :=
  min (n / 2) (c / 2)

/-- Generic ideal-permutation preimage and second-preimage work exponent `min(n, c)`
(`§6`, `main.tex:378-379`). -/
@[expose] def spongePreimageWorkExp (n c : ℕ) : ℕ :=
  min n c

/-- For FrogBard-512 (`n = 512`, `c = 1024`), the idealized generic sponge targets are `2²⁵⁶`
for collision and `2⁵¹²` for preimage and second-preimage resistance (`main.tex:377-379`). -/
theorem frogBard512_generic_sponge_targets :
    spongeCollisionWorkExp 512 1024 = 256 ∧ spongePreimageWorkExp 512 1024 = 512 := by
  decide

/-- Hamming weight (number of `true` bits) of an `n`-bit string. -/
@[expose] def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

private def flipBitEquiv {n : ℕ} (i : Fin n) : BitString n ≃ BitString n where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; dsimp only; split_ifs <;> simp
  right_inv x := by funext j; dsimp only; split_ifs <;> simp

private lemma sum_centered_bit_eq_zero {n : ℕ} (i : Fin n) :
    (∑ x : BitString n, if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 0 := by
  have hneg :
      (∑ x : BitString n, if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
        -(∑ x : BitString n, if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (flipBitEquiv i) _ _ fun x ↦ ?_
    simp only [flipBitEquiv, Equiv.coe_fn_mk, ↓reduceIte]
    cases x i <;> norm_num
  linarith

private lemma sum_centered_bit_prod_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∑ x : BitString n,
      (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
        (if x j then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) = 0 := by
  have hneg :
      (∑ x : BitString n,
        (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          (if x j then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) =
      -(∑ x : BitString n,
        (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          (if x j then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (flipBitEquiv i) _ _ fun x ↦ ?_
    simp only [flipBitEquiv, Equiv.coe_fn_mk, ↓reduceIte, hij.symm]
    cases x i <;> cases x j <;> norm_num
  linarith

private lemma hammingWeight_cast_eq_sum {n : ℕ} (x : BitString n) :
    (hammingWeight x : ℝ) = ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
  simp [hammingWeight, Finset.sum_boole]

/-- Exact mean of the Hamming weight under the uniform distribution on `{0, 1}ⁿ` is `n / 2`. -/
theorem uniform_hammingWeight_mean (n : ℕ) :
    (∑ x : BitString n, (hammingWeight x : ℝ)) / (2 ^ n : ℝ) = (n : ℝ) / 2 := by
  have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hpow]
  have hterm : ∀ x : BitString n,
      (hammingWeight x : ℝ) =
        (n : ℝ) / 2 + ∑ i : Fin n, if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
    intro x
    rw [hammingWeight_cast_eq_sum]
    have hsplit : ∀ i : Fin n,
        (if x i then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) + (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
      intro i; cases x i <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    BitString.card, nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_centered_bit_eq_zero, Finset.sum_const_zero, add_zero]
  push_cast
  ring

/-- Exact variance of the Hamming weight under the uniform distribution on `{0, 1}ⁿ` is `n / 4`. -/
theorem uniform_hammingWeight_variance (n : ℕ) :
    (∑ x : BitString n, ((hammingWeight x : ℝ) - (n : ℝ) / 2) ^ 2) / (2 ^ n : ℝ) =
      (n : ℝ) / 4 := by
  have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hpow]
  have hcenter : ∀ x : BitString n,
      (hammingWeight x : ℝ) - (n : ℝ) / 2 =
        ∑ i : Fin n, if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
    intro x
    rw [hammingWeight_cast_eq_sum]
    have hsplit : ∀ i : Fin n,
        (if x i then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) + (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
      intro i; cases x i <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hcenter, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ x : BitString n, ∑ j : Fin n,
          (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
            (if x j then (1 / 2 : ℝ) else -(1 / 2 : ℝ))) =
        (2 ^ n : ℝ) * (1 / 4 : ℝ) := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hsq : ∀ x : BitString n,
          (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
            (if x i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 1 / 4 := by
        intro x; cases x i <;> norm_num
      simp_rw [hsq, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
      push_cast
      rfl
    · intro j _ hji
      exact sum_centered_bit_prod_eq_zero hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Ideal 512-bit uniform avalanche mean is `256` (`Table 3`, `main.tex:476, 480`). -/
theorem ideal_avalanche_mean_512 :
    (∑ x : BitString 512, (hammingWeight x : ℝ)) / (2 ^ 512 : ℝ) = 256 := by
  simpa only [show ((512 : ℕ) : ℝ) / 2 = 256 by norm_num] using uniform_hammingWeight_mean 512

/-- Ideal 512-bit uniform avalanche variance is `128` (`Table 3`, `main.tex:480`). -/
theorem ideal_avalanche_variance_512 :
    (∑ x : BitString 512, ((hammingWeight x : ℝ) - 256) ^ 2) / (2 ^ 512 : ℝ) = 128 := by
  simpa only [show ((512 : ℕ) : ℝ) / 2 = 256 by norm_num,
    show ((512 : ℕ) : ℝ) / 4 = 128 by norm_num] using uniform_hammingWeight_variance 512

/-- Ideal 512-bit binomial avalanche standard deviation satisfies
`√(512 · 1/2 · 1/2) = √128 ∈ (11.313708, 11.313709)` (`Table 3`, `main.tex:480`). -/
theorem ideal_avalanche_std_bounds_512 :
    Real.sqrt (512 * (1 / 2 : ℝ) * (1 / 2 : ℝ)) = Real.sqrt 128 ∧
      (11.313708 : ℝ) < Real.sqrt 128 ∧ Real.sqrt 128 < (11.313709 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end Papers.arxiv_2606_21779
