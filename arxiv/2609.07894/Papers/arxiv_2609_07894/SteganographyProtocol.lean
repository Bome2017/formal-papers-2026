module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitin Jha, Abhishek Parakh, "A Novel
   Steganography Scheme Using Quantum Hilbert Transform", arXiv:2609.07894 (v1),
   https://arxiv.org/abs/2609.07894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07894.QHT
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm

/-!
# Quantum Steganography Protocol: ECC Layer, Embedding, Majority Decoding, and Hoeffding BER

Formalizes Section 3 (cover-state model, classical ECC layer, XOR whitening, QHT-domain stego
embedding, block sign aggregation, majority decoding, unwhitening) and Section 4.2 (Hoeffding
block-majority BER concentration and Hamming(7, 4) coding threshold) of Nitin Jha and Abhishek
Parakh, *A Novel Steganography Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`).

## Main declarations

- `Papers.arxiv_2609_07894.BinaryECC`, `Papers.arxiv_2609_07894.hamming74ECC`,
  `Papers.arxiv_2609_07894.hamming74ECC_encode_injective`,
  `Papers.arxiv_2609_07894.hamming74ECC_decode_ne_of_hammingDist_eq_two`: classical binary
  error-correcting code interface and concrete `[7, 4, 3]_2` Hamming(7, 4) instance backed by
  `TauCeti.binaryHammingCode 3`, with 1-error correction and 2-error miscorrection.
- `Papers.arxiv_2609_07894.xorWhiten`, `Papers.arxiv_2609_07894.xorWhiten_false`,
  `Papers.arxiv_2609_07894.xorWhiten_xorWhiten`,
  `Papers.arxiv_2609_07894.stegoProtocolBlockStates`,
  `Papers.arxiv_2609_07894.encodeProtocolStates`,
  `Papers.arxiv_2609_07894.isNormalizedState_stegoProtocolBlockStates`,
  `Papers.arxiv_2609_07894.isNormalizedState_encodeProtocolStates`: whitening, signed phase
  encoding via canonical `QuantumInformation.bitSpin`, block-spread state preparation, and
  normalization preservation.
- `Papers.arxiv_2609_07894.blockSignSum`, `Papers.arxiv_2609_07894.majorityDecision`,
  `Papers.arxiv_2609_07894.unwhitenBits`, `Papers.arxiv_2609_07894.decodeProtocolMessage`,
  `Papers.arxiv_2609_07894.majorityDecision_eq_of_strict_majority`,
  `Papers.arxiv_2609_07894.decodeProtocolMessage_eq_of_block_error_count_le`: block
  aggregation, majority voting, unwhitening, and deterministic end-to-end message recovery.
- `Papers.arxiv_2609_07894.hoeffding_blockMajority_pos`,
  `Papers.arxiv_2609_07894.hoeffding_blockMajority_neg`,
  `Papers.arxiv_2609_07894.hoeffding_blockMajority_error`,
  `Papers.arxiv_2609_07894.hoeffding_blockMajority_small_eps`: Hoeffding concentration
  bounds for block-majority decoding error and the small-`ε` scaling
  `exp(-2 * L * c^2 * ε^2)`.
- Concrete `N = 16`, `L = 3`, `hamming74ECC` end-to-end recovery and threshold witnesses.

## Source correspondence

- `main.tex` (`arXiv:2609.07894v1`):
  - §3.1 (`\label{Sec:coverstate}`, `main.tex:452-482`): normalized cover states and `V_α(ε)`.
  - §3.2 (`\label{Sec:hiddenmess}`, `main.tex:484-617`): `BinaryECC`, `xorWhiten`,
    `QuantumInformation.bitSpin`, `stegoProtocolBlockStates`, `encodeProtocolStates`, keyless
    (`r = 0`) and `L = 1` modes.
  - §3.3 (`\label{Sec:decoding}`, `main.tex:618-723`): `blockSignSum`, `majorityDecision`,
    `unwhitenBits`, `decodeProtocolMessage`,
    `decodeProtocolMessage_eq_of_block_error_count_le`.
  - §4.2 (`\label{Sec:Numerical}`, `main.tex:805-820`, `main.tex:861-872`): Hoeffding BER
    concentration `exp(-2 L c^2 ε^2)` and Hamming(7, 4) 1-error vs 2-error threshold.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07894

open MeasureTheory

/-! ### Section 3.2 & 4.2: Classical Binary ECC Layer and Hamming(7, 4) Instance -/

section BinaryECC

/-- A classical binary error-correcting code with message length `ℓ`, block length `ℓ'`, and
guaranteed correction radius `correctRadius`. -/
@[ext]
structure BinaryECC (ℓ ℓ' : ℕ) where
  /-- Binary encoder `{0, 1}^ℓ → {0, 1}^{ℓ'}`. -/
  encode : (Fin ℓ → Bool) → (Fin ℓ' → Bool)
  /-- Binary decoder `{0, 1}^{ℓ'} → {0, 1}^ℓ`. -/
  decode : (Fin ℓ' → Bool) → (Fin ℓ → Bool)
  /-- Guaranteed Hamming correction radius. -/
  correctRadius : ℕ
  /-- Every received word within `correctRadius` Hamming distance of `encode m` decodes to
  `m`. -/
  decode_encode_of_hammingDist_le :
    ∀ (m : Fin ℓ → Bool) (y : Fin ℓ' → Bool),
      hammingDist y (encode m) ≤ correctRadius → decode y = m

/-- Decoding an uncorrupted codeword recovers the message. -/
@[simp]
theorem BinaryECC.decode_encode {ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (m : Fin ℓ → Bool) :
    ecc.decode (ecc.encode m) = m :=
  ecc.decode_encode_of_hammingDist_le m (ecc.encode m) (by simp)

/-- Any `BinaryECC` encoder is injective. -/
theorem BinaryECC.encode_injective {ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') :
    Function.Injective ecc.encode := by
  intro m₁ m₂ h
  have h1 := ecc.decode_encode m₁
  have h2 := ecc.decode_encode m₂
  rw [h] at h1
  exact h1.symm.trans h2

private def hamming74CoordEquiv : TauCeti.NonzeroBitVec 3 ≃ Fin 7 :=
  Fintype.equivFinOfCardEq (TauCeti.card_nonzeroBitVec 3)

private def hamming74WordEquiv : (Fin 7 → Bool) ≃ (TauCeti.NonzeroBitVec 3 → ZMod 2) where
  toFun y v := BooleanFunction.boolEquivZMod2 (y (hamming74CoordEquiv v))
  invFun x i := BooleanFunction.boolEquivZMod2.symm (x (hamming74CoordEquiv.symm i))
  left_inv y := funext fun i ↦ by
    dsimp only
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv x := funext fun v ↦ by
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private lemma hammingDist_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [DecidableEq α]
    (e : ι' ≃ ι) (x y : ι → α) :
    hammingDist (fun i' ↦ x (e i')) (fun i' ↦ y (e i')) = hammingDist x y := by
  classical
  simp only [hammingDist]
  refine Finset.card_bij (fun i' _ ↦ e i') (fun i' hi' ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ⟨e.symm i, ?_, e.apply_symm_apply i⟩)
  · simpa using hi'
  · simpa using hi

private lemma hammingDist_hamming74WordEquiv (y₁ y₂ : Fin 7 → Bool) :
    hammingDist (hamming74WordEquiv y₁) (hamming74WordEquiv y₂) = hammingDist y₁ y₂ := by
  change hammingDist (fun v ↦ BooleanFunction.boolEquivZMod2 (y₁ (hamming74CoordEquiv v)))
    (fun v ↦ BooleanFunction.boolEquivZMod2 (y₂ (hamming74CoordEquiv v))) = hammingDist y₁ y₂
  rw [hammingDist_comp (fun _ ↦ BooleanFunction.boolEquivZMod2)
    (fun _ ↦ BooleanFunction.boolEquivZMod2.injective)]
  exact hammingDist_comp_equiv hamming74CoordEquiv y₁ y₂

private def hamming74Basis :
    Module.Basis (Fin 4) (ZMod 2) (TauCeti.binaryHammingCode 3) :=
  Module.finBasisOfFinrankEq (ZMod 2) (TauCeti.binaryHammingCode 3) (by simp)

private def hamming74MsgEquivCodeword : (Fin 4 → Bool) ≃ TauCeti.binaryHammingCode 3 where
  toFun m := hamming74Basis.equivFun.symm (fun i ↦ BooleanFunction.boolEquivZMod2 (m i))
  invFun c i := BooleanFunction.boolEquivZMod2.symm (hamming74Basis.equivFun c i)
  left_inv m := funext fun i ↦ by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv c := by
    apply hamming74Basis.equivFun.injective
    ext i
    dsimp only
    rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma hamming74_codeword_ball_spec (y : TauCeti.NonzeroBitVec 3 → ZMod 2) :
    ∃ c ∈ (TauCeti.binaryHammingCode 3 : Set (TauCeti.NonzeroBitVec 3 → ZMod 2)),
      y ∈ TauCeti.hammingBall c 1 :=
  (TauCeti.isPerfectCode_iff.mp (TauCeti.isPerfectCode_binaryHammingCode 3)).2 y

/-- The concrete `[7, 4, 3]_2` Hamming(7, 4) code instantiated directly from
`TauCeti.binaryHammingCode 3` with 1-error correction (`correctRadius = 1`). -/
def hamming74ECC : BinaryECC 4 7 where
  encode m := hamming74WordEquiv.symm (hamming74MsgEquivCodeword m).1
  decode y :=
    let x := hamming74WordEquiv y
    let c := Classical.choose (hamming74_codeword_ball_spec x)
    let hc : c ∈ TauCeti.binaryHammingCode 3 :=
      (Classical.choose_spec (hamming74_codeword_ball_spec x)).1
    hamming74MsgEquivCodeword.symm ⟨c, hc⟩
  correctRadius := 1
  decode_encode_of_hammingDist_le m y hy := by
    dsimp only
    set x := hamming74WordEquiv y
    set c := Classical.choose (hamming74_codeword_ball_spec x)
    have hspec := Classical.choose_spec (hamming74_codeword_ball_spec x)
    have hc : c ∈ TauCeti.binaryHammingCode 3 := hspec.1
    have hball_c : x ∈ TauCeti.hammingBall c 1 := hspec.2
    let cm : TauCeti.NonzeroBitVec 3 → ZMod 2 := (hamming74MsgEquivCodeword m).1
    have hcm : cm ∈ TauCeti.binaryHammingCode 3 := (hamming74MsgEquivCodeword m).2
    have hdist : hammingDist cm x ≤ 1 := by
      rw [hammingDist_comm]
      have henc : hamming74WordEquiv (hamming74WordEquiv.symm cm) = cm :=
        hamming74WordEquiv.apply_symm_apply cm
      rw [← henc, hammingDist_hamming74WordEquiv]
      exact hy
    have hball_cm : x ∈ TauCeti.hammingBall cm 1 := TauCeti.mem_hammingBall.mpr hdist
    have hdisj := (TauCeti.isPerfectCode_iff.mp (TauCeti.isPerfectCode_binaryHammingCode 3)).1
    have hceq : c = cm := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hc hcm hne) hball_c hball_cm
    have hsub : (⟨c, hc⟩ : TauCeti.binaryHammingCode 3) = hamming74MsgEquivCodeword m :=
      Subtype.ext hceq
    rw [hsub]
    exact hamming74MsgEquivCodeword.symm_apply_apply m

@[simp, grind =]
theorem hamming74ECC_correctRadius : hamming74ECC.correctRadius = 1 := by rfl

/-- The Hamming(7, 4) encoder is injective. -/
theorem hamming74ECC_encode_injective : Function.Injective hamming74ECC.encode :=
  hamming74ECC.encode_injective

/-- Every received 7-bit word lies within Hamming distance `1` of its decoded Hamming(7, 4)
codeword (reflecting the covering radius `1` of `TauCeti.binaryHammingCode 3`). -/
theorem hamming74ECC_hammingDist_encode_decode_le_one (y : Fin 7 → Bool) :
    hammingDist y (hamming74ECC.encode (hamming74ECC.decode y)) ≤ 1 := by
  change hammingDist y (hamming74WordEquiv.symm (hamming74MsgEquivCodeword
    (hamming74MsgEquivCodeword.symm ⟨Classical.choose
      (hamming74_codeword_ball_spec (hamming74WordEquiv y)), _⟩)).1) ≤ 1
  rw [Equiv.apply_symm_apply, ← hammingDist_hamming74WordEquiv,
    hamming74WordEquiv.apply_symm_apply, hammingDist_comm]
  exact TauCeti.mem_hammingBall.mp
    (Classical.choose_spec (hamming74_codeword_ball_spec (hamming74WordEquiv y))).2

/-- Hamming(7, 4) coding threshold: flipping exactly `2` bits of a codeword moves it into the
radius-`1` decoding ball of a distinct codeword, so `hamming74ECC.decode` never recovers `m`. -/
theorem hamming74ECC_decode_ne_of_hammingDist_eq_two {m : Fin 4 → Bool} {y : Fin 7 → Bool}
    (hy : hammingDist y (hamming74ECC.encode m) = 2) :
    hamming74ECC.decode y ≠ m := by
  intro hdec
  have h1 := hamming74ECC_hammingDist_encode_decode_le_one y
  rw [hdec, hy] at h1
  omega

end BinaryECC

/-! ### Section 3.2: Whitening, Sign Mapping, and Steganographic Embedding -/

section ProtocolEmbedding

/-- Bitwise XOR whitening `b'_i = b_i ⊕ r_i`. -/
def xorWhiten {n : ℕ} (b r : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (b i) (r i)

theorem xorWhiten_def {n : ℕ} (b r : Fin n → Bool) :
    xorWhiten b r = fun i ↦ xor (b i) (r i) := by rfl

@[simp, grind =]
theorem xorWhiten_apply {n : ℕ} (b r : Fin n → Bool) (i : Fin n) :
    xorWhiten b r i = xor (b i) (r i) := by rfl

/-- Keyless mode: whitening with the all-zero key leaves `b` unchanged. -/
@[simp]
theorem xorWhiten_false {n : ℕ} (b : Fin n → Bool) :
    xorWhiten b (fun _ ↦ false) = b := by
  ext i; simp

/-- Involution property of XOR whitening: `xorWhiten (xorWhiten b r) r = b`. -/
@[simp]
theorem xorWhiten_xorWhiten {n : ℕ} (b r : Fin n → Bool) :
    xorWhiten (xorWhiten b r) r = b := by
  ext i
  cases h1 : b i <;> cases h2 : r i <;> simp [h1, h2]

/-- Block of `L` stego states prepared for a single randomized bit `b'` over cover states
`c : Fin L → EuclideanSpace ℂ (Fin N)`. -/
def stegoProtocolBlockStates (N L : ℕ) (ε : ℝ) (b' : Bool)
    (c : Fin L → EuclideanSpace ℂ (Fin N)) : Fin L → EuclideanSpace ℂ (Fin N) :=
  fun t ↦ stegoState N (QuantumInformation.bitSpin b') ε (c t)

theorem stegoProtocolBlockStates_def (N L : ℕ) (ε : ℝ) (b' : Bool)
    (c : Fin L → EuclideanSpace ℂ (Fin N)) :
    stegoProtocolBlockStates N L ε b' c =
      fun t ↦ stegoState N (QuantumInformation.bitSpin b') ε (c t) := by rfl

@[simp, grind =]
theorem stegoProtocolBlockStates_apply (N L : ℕ) (ε : ℝ) (b' : Bool)
    (c : Fin L → EuclideanSpace ℂ (Fin N)) (t : Fin L) :
    stegoProtocolBlockStates N L ε b' c t =
      stegoState N (QuantumInformation.bitSpin b') ε (c t) := by rfl

/-- Every state in a steganographic block is normalized whenever its cover states are
normalized. -/
theorem isNormalizedState_stegoProtocolBlockStates {N L : ℕ} (ε : ℝ) (b' : Bool)
    {c : Fin L → EuclideanSpace ℂ (Fin N)}
    (hc : ∀ t : Fin L, QuantumInformation.IsNormalizedState (c t)) (t : Fin L) :
    QuantumInformation.IsNormalizedState (stegoProtocolBlockStates N L ε b' c t) := by
  rw [stegoProtocolBlockStates_apply]
  exact isNormalizedState_stegoState (QuantumInformation.bitSpin b') ε (hc t)

/-- Full protocol encoder mapping message `M : Fin ℓ → Bool`, whitening key `r : Fin ℓ' → Bool`,
and cover-state schedule `c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)` to the `ℓ' × L`
stego-state blocks (`T = L * ℓ'` carriers). -/
def encodeProtocolStates {N L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (ε : ℝ)
    (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)) :
    Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N) :=
  fun i ↦ stegoProtocolBlockStates N L ε (xorWhiten (ecc.encode M) r i) (c i)

theorem encodeProtocolStates_def {N L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (ε : ℝ)
    (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)) :
    encodeProtocolStates ecc ε M r c =
      fun i ↦ stegoProtocolBlockStates N L ε (xorWhiten (ecc.encode M) r i) (c i) := by rfl

@[simp, grind =]
theorem encodeProtocolStates_apply {N L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (ε : ℝ)
    (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)) (i : Fin ℓ') (t : Fin L) :
    encodeProtocolStates ecc ε M r c i t =
      stegoState N (QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)) ε
        (c i t) := by rfl

/-- Keyless specialization (`r = fun _ ↦ false`) of `encodeProtocolStates`. -/
theorem encodeProtocolStates_keyless {N L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (ε : ℝ)
    (M : Fin ℓ → Bool) (c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)) :
    encodeProtocolStates ecc ε M (fun _ ↦ false) c =
      fun i ↦ stegoProtocolBlockStates N L ε (ecc.encode M i) (c i) := by
  ext i t k
  simp

/-- Single-carrier (`L = 1`, `T = ℓ'`) specialization of `encodeProtocolStates`. -/
theorem encodeProtocolStates_single_carrier {N ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (ε : ℝ)
    (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (c : Fin ℓ' → Fin 1 → EuclideanSpace ℂ (Fin N)) (i : Fin ℓ') :
    encodeProtocolStates ecc ε M r c i 0 =
      stegoState N (QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)) ε
        (c i 0) := by rfl

/-- Every transmitted stego state in `encodeProtocolStates` is normalized whenever every cover
state is normalized. -/
theorem isNormalizedState_encodeProtocolStates {N L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ')
    (ε : ℝ) (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    {c : Fin ℓ' → Fin L → EuclideanSpace ℂ (Fin N)}
    (hc : ∀ i t, QuantumInformation.IsNormalizedState (c i t)) (i : Fin ℓ') (t : Fin L) :
    QuantumInformation.IsNormalizedState (encodeProtocolStates ecc ε M r c i t) :=
  isNormalizedState_stegoProtocolBlockStates ε _ (hc i) t

end ProtocolEmbedding

/-! ### Section 3.3: Block Aggregation, Majority Decision, Unwhitening, and Recovery -/

section ProtocolDecoding

/-- Block sign aggregate `S_i = ∑_{t ∈ B_i} Y_t`. -/
def blockSignSum {L : ℕ} (Y : Fin L → ℝ) : ℝ :=
  ∑ t : Fin L, Y t

theorem blockSignSum_def {L : ℕ} :
    (blockSignSum (L := L)) = fun Y : Fin L → ℝ ↦ ∑ t : Fin L, Y t := by rfl

@[simp, grind =]
theorem blockSignSum_apply {L : ℕ} (Y : Fin L → ℝ) :
    blockSignSum Y = ∑ t : Fin L, Y t := by rfl

/-- Single-carrier (`L = 1`) block sign sum reduces to the single estimate `Y 0`. -/
theorem blockSignSum_one (Y : Fin 1 → ℝ) : blockSignSum Y = Y 0 := by
  simp

/-- Block majority rule: `0` (`false`) if `S_i ≥ 0`, `1` (`true`) if `S_i < 0`. -/
def majorityDecision {L : ℕ} (Y : Fin L → ℝ) : Bool :=
  by classical exact decide (blockSignSum Y < 0)

theorem majorityDecision_def {L : ℕ} :
    (majorityDecision (L := L)) = fun Y : Fin L → ℝ ↦
      by classical exact decide (blockSignSum Y < 0) := by rfl

theorem majorityDecision_apply {L : ℕ} (Y : Fin L → ℝ) :
    majorityDecision Y = by classical exact decide (blockSignSum Y < 0) := by rfl

@[simp, grind =]
theorem majorityDecision_eq_true_iff {L : ℕ} (Y : Fin L → ℝ) :
    majorityDecision Y = true ↔ ∑ t : Fin L, Y t < 0 := by
  classical
  simp [majorityDecision_apply]

@[simp]
theorem majorityDecision_eq_false_iff {L : ℕ} (Y : Fin L → ℝ) :
    majorityDecision Y = false ↔ 0 ≤ ∑ t : Fin L, Y t := by
  classical
  simp [majorityDecision_apply]

/-- Unwhitening step `b̂_i = b̃̂_i ⊕ r_i`. -/
def unwhitenBits {n : ℕ} (bHat r : Fin n → Bool) : Fin n → Bool :=
  xorWhiten bHat r

theorem unwhitenBits_def {n : ℕ} (bHat r : Fin n → Bool) :
    unwhitenBits bHat r = xorWhiten bHat r := by rfl

@[simp, grind =]
theorem unwhitenBits_apply {n : ℕ} (bHat r : Fin n → Bool) (i : Fin n) :
    unwhitenBits bHat r i = xor (bHat i) (r i) := by rfl

/-- Keyless unwhitening (`r = fun _ ↦ false`) is the identity. -/
@[simp]
theorem unwhitenBits_false {n : ℕ} (bHat : Fin n → Bool) :
    unwhitenBits bHat (fun _ ↦ false) = bHat :=
  xorWhiten_false bHat

/-- End-to-end classical decoding pipeline: per-block majority decision, unwhitening, and ECC
decoding. -/
def decodeProtocolMessage {L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (r : Fin ℓ' → Bool)
    (Y : Fin ℓ' → Fin L → ℝ) : Fin ℓ → Bool :=
  ecc.decode (unwhitenBits (fun i ↦ majorityDecision (Y i)) r)

theorem decodeProtocolMessage_def {L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (r : Fin ℓ' → Bool)
    (Y : Fin ℓ' → Fin L → ℝ) :
    decodeProtocolMessage ecc r Y =
      ecc.decode (unwhitenBits (fun i ↦ majorityDecision (Y i)) r) := by rfl

@[simp, grind =]
theorem decodeProtocolMessage_apply {L ℓ ℓ' : ℕ} (ecc : BinaryECC ℓ ℓ') (r : Fin ℓ' → Bool)
    (Y : Fin ℓ' → Fin L → ℝ) (j : Fin ℓ) :
    decodeProtocolMessage ecc r Y j =
      ecc.decode (unwhitenBits (fun i ↦ majorityDecision (Y i)) r) j := by rfl

/-- If every per-carrier estimate lies in `{-1, +1}` and strictly more than `L / 2` estimates
in the block equal `QuantumInformation.bitSpin b'`, then `majorityDecision Y = b'`. -/
theorem majorityDecision_eq_of_strict_majority {L : ℕ} {Y : Fin L → ℝ} {b' : Bool}
    (hY : ∀ t : Fin L, Y t = 1 ∨ Y t = -1)
    (hmaj : L / 2 <
      (Finset.univ.filter fun t : Fin L ↦ Y t = QuantumInformation.bitSpin b').card) :
    majorityDecision Y = b' := by
  classical
  let A : Finset (Fin L) :=
    Finset.univ.filter fun t : Fin L ↦ Y t = QuantumInformation.bitSpin b'
  let B : Finset (Fin L) :=
    Finset.univ.filter fun t : Fin L ↦ Y t ≠ QuantumInformation.bitSpin b'
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have huniv : A ∪ B = Finset.univ := by
    ext t
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hcard : A.card + B.card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
  have hBA : B.card < A.card := by
    change L / 2 < A.card at hmaj
    omega
  have hBval : ∀ t ∈ B, Y t = -QuantumInformation.bitSpin b' := by
    intro t ht
    have hne : Y t ≠ QuantumInformation.bitSpin b' := (Finset.mem_filter.mp ht).2
    rcases hY t with h1 | hneg1 <;> cases b' <;> simp_all
  have hsum :
      ∑ t : Fin L, Y t = ((A.card : ℝ) - (B.card : ℝ)) * QuantumInformation.bitSpin b' := by
    rw [← huniv, Finset.sum_union hdisj]
    have hsumA : ∑ t ∈ A, Y t = (A.card : ℝ) * QuantumInformation.bitSpin b' := by
      rw [Finset.sum_congr rfl fun t ht ↦ (Finset.mem_filter.mp ht).2, Finset.sum_const,
        nsmul_eq_mul]
    have hsumB : ∑ t ∈ B, Y t = (B.card : ℝ) * (-QuantumInformation.bitSpin b') := by
      rw [Finset.sum_congr rfl hBval, Finset.sum_const, nsmul_eq_mul]
    rw [hsumA, hsumB]
    ring
  have hdiff : (0 : ℝ) < (A.card : ℝ) - (B.card : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hBA)
  cases b'
  · rw [majorityDecision_eq_false_iff, hsum, QuantumInformation.bitSpin_false, mul_one]
    exact hdiff.le
  · rw [majorityDecision_eq_true_iff, hsum, QuantumInformation.bitSpin_true, mul_neg, mul_one]
    linarith

/-- Deterministic end-to-end recovery: if every carrier decision lies in `{-1, +1}` and at
most `ecc.correctRadius` encoded positions fail strict block majority, then
`decodeProtocolMessage` recovers the exact hidden message `M`. -/
theorem decodeProtocolMessage_eq_of_block_error_count_le {L ℓ ℓ' : ℕ}
    (ecc : BinaryECC ℓ ℓ') (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (Y : Fin ℓ' → Fin L → ℝ)
    (hY : ∀ i : Fin ℓ', ∀ t : Fin L, Y i t = 1 ∨ Y i t = -1)
    (herr : (Finset.univ.filter fun i : Fin ℓ' ↦
      ¬ (L / 2 < (Finset.univ.filter fun t : Fin L ↦
        Y i t = QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)).card)).card ≤
      ecc.correctRadius) :
    decodeProtocolMessage ecc r Y = M := by
  classical
  rw [decodeProtocolMessage_def]
  refine ecc.decode_encode_of_hammingDist_le M _ ?_
  have hsub : (Finset.univ.filter fun i : Fin ℓ' ↦
      unwhitenBits (fun j ↦ majorityDecision (Y j)) r i ≠ ecc.encode M i) ⊆
      (Finset.univ.filter fun i : Fin ℓ' ↦
        ¬ (L / 2 < (Finset.univ.filter fun t : Fin L ↦
          Y i t = QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)).card)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, fun hmaj ↦ hi.2 ?_⟩
    have hm := majorityDecision_eq_of_strict_majority (hY i) hmaj
    simp only [unwhitenBits_apply, hm, xorWhiten_apply]
    cases ecc.encode M i <;> cases r i <;> rfl
  exact (Finset.card_le_card hsub).trans herr

/-- Keyless (`r = fun _ ↦ false`) deterministic end-to-end recovery corollary. -/
theorem decodeProtocolMessage_eq_of_block_error_count_le_keyless {L ℓ ℓ' : ℕ}
    (ecc : BinaryECC ℓ ℓ') (M : Fin ℓ → Bool) (Y : Fin ℓ' → Fin L → ℝ)
    (hY : ∀ i : Fin ℓ', ∀ t : Fin L, Y i t = 1 ∨ Y i t = -1)
    (herr : (Finset.univ.filter fun i : Fin ℓ' ↦
      ¬ (L / 2 < (Finset.univ.filter fun t : Fin L ↦
        Y i t = QuantumInformation.bitSpin (ecc.encode M i)).card)).card ≤
      ecc.correctRadius) :
    decodeProtocolMessage ecc (fun _ ↦ false) Y = M := by
  refine decodeProtocolMessage_eq_of_block_error_count_le ecc M (fun _ ↦ false) Y hY ?_
  simpa using herr

/-- Single-carrier (`L = 1`) deterministic end-to-end recovery corollary. -/
theorem decodeProtocolMessage_eq_of_single_carrier_error_count_le {ℓ ℓ' : ℕ}
    (ecc : BinaryECC ℓ ℓ') (M : Fin ℓ → Bool) (r : Fin ℓ' → Bool)
    (Y : Fin ℓ' → Fin 1 → ℝ)
    (hY : ∀ i : Fin ℓ', Y i 0 = 1 ∨ Y i 0 = -1)
    (herr : (Finset.univ.filter fun i : Fin ℓ' ↦
      Y i 0 ≠ QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)).card ≤
      ecc.correctRadius) :
    decodeProtocolMessage ecc r Y = M := by
  refine decodeProtocolMessage_eq_of_block_error_count_le ecc M r Y ?_ ?_
  · intro i t
    fin_cases t
    exact hY i
  · refine (Finset.card_le_card ?_).trans herr
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, fun heq ↦ hi.2 ?_⟩
    have hfilt : (Finset.univ.filter fun t : Fin 1 ↦
        Y i t = QuantumInformation.bitSpin (xorWhiten (ecc.encode M) r i)) = {0} := by
      ext t
      fin_cases t
      simp [heq]
    rw [hfilt]
    decide

end ProtocolDecoding

/-! ### Section 4.2: Hoeffding Block-Majority BER Concentration -/

section HoeffdingConcentration

/-- Hoeffding block-majority concentration for the positive-sign hypothesis (`b' = 0`,
`α = +1`): for `L ≥ 1` independent bounded estimates `Y t ∈ [-1, 1]` with `𝔼[Y t] ≥ 1 - 2p`
(`p ≤ 1/2`), `ℙ(∑ t, Y t ≤ 0) ≤ exp(-2 L (1/2 - p)^2)`. -/
theorem hoeffding_blockMajority_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : p ≤ 1 / 2)
    {Y : Fin L → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ t : Fin L, AEMeasurable (Y t) μ)
    (hbdd : ∀ t : Fin L, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ t : Fin L, 1 - 2 * p ≤ ∫ ω, Y t ω ∂μ) :
    μ.real {ω | ∑ t : Fin L, Y t ω ≤ 0} ≤ Real.exp (-2 * (L : ℝ) * (1 / 2 - p) ^ 2) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let X : Fin L → Ω → ℝ := fun t ω ↦ (∫ ω', Y t ω' ∂μ) - Y t ω
  have hsubG : ∀ t ∈ (Finset.univ : Finset (Fin L)),
      ProbabilityTheory.HasSubgaussianMGF (X t) 1 μ := by
    intro t _
    have h0 := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas t) (hbdd t)).neg
    have hparam : (‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 : NNReal) := by
      ext; norm_num
    rw [hparam] at h0
    refine h0.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, X]
    ring
  have hindX : ProbabilityTheory.iIndepFun X μ :=
    hind.comp (fun t (y : ℝ) ↦ (∫ ω', Y t ω' ∂μ) - y)
      (fun _ ↦ measurable_const.sub measurable_id)
  have hε : 0 ≤ (L : ℝ) * (1 - 2 * p) := by
    have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindX hsubG hε
  have hsub : {ω | ∑ t : Fin L, Y t ω ≤ 0} ⊆
      {ω | (L : ℝ) * (1 - 2 * p) ≤ ∑ t ∈ (Finset.univ : Finset (Fin L)), X t ω} := by
    intro ω hω
    change ∑ t : Fin L, Y t ω ≤ 0 at hω
    change (L : ℝ) * (1 - 2 * p) ≤ ∑ t : Fin L, ((∫ ω', Y t ω' ∂μ) - Y t ω)
    rw [Finset.sum_sub_distrib]
    have hsum_mean : (L : ℝ) * (1 - 2 * p) ≤ ∑ t : Fin L, ∫ ω', Y t ω' ∂μ := by
      calc (L : ℝ) * (1 - 2 * p)
          = ∑ _t : Fin L, (1 - 2 * p) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ t : Fin L, ∫ ω', Y t ω' ∂μ := Finset.sum_le_sum fun t _ ↦ hmean t
    linarith
  refine (measureReal_mono hsub).trans (hhoeff.trans_eq ?_)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hsum1 : ((∑ _t ∈ (Finset.univ : Finset (Fin L)), (1 : NNReal) : NNReal) : ℝ) = L := by
    simp
  rw [hsum1]
  congr 1
  field_simp [hLpos.ne']

/-- Strict-inequality variant of `hoeffding_blockMajority_pos` for `{ω | ∑ t, Y t ω < 0}`. -/
theorem hoeffding_blockMajority_pos_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : p ≤ 1 / 2)
    {Y : Fin L → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ t : Fin L, AEMeasurable (Y t) μ)
    (hbdd : ∀ t : Fin L, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ t : Fin L, 1 - 2 * p ≤ ∫ ω, Y t ω ∂μ) :
    μ.real {ω | ∑ t : Fin L, Y t ω < 0} ≤ Real.exp (-2 * (L : ℝ) * (1 / 2 - p) ^ 2) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hsub : {ω | ∑ t : Fin L, Y t ω < 0} ⊆ {ω | ∑ t : Fin L, Y t ω ≤ 0} := by
    intro ω hω
    change ∑ t : Fin L, Y t ω < 0 at hω
    exact le_of_lt hω
  exact (measureReal_mono hsub).trans
    (hoeffding_blockMajority_pos hL hp hind hmeas hbdd hmean)

/-- Hoeffding block-majority concentration for the negative-sign hypothesis (`b' = 1`,
`α = -1`): when `𝔼[Y t] ≤ -(1 - 2p)`, `ℙ(0 ≤ ∑ t, Y t) ≤ exp(-2 L (1/2 - p)^2)`. -/
theorem hoeffding_blockMajority_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : p ≤ 1 / 2)
    {Y : Fin L → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ t : Fin L, AEMeasurable (Y t) μ)
    (hbdd : ∀ t : Fin L, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ t : Fin L, ∫ ω, Y t ω ∂μ ≤ -(1 - 2 * p)) :
    μ.real {ω | 0 ≤ ∑ t : Fin L, Y t ω} ≤ Real.exp (-2 * (L : ℝ) * (1 / 2 - p) ^ 2) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let Z : Fin L → Ω → ℝ := fun t ω ↦ -Y t ω
  have hindZ : ProbabilityTheory.iIndepFun Z μ :=
    hind.comp (fun _ (y : ℝ) ↦ -y) (fun _ ↦ measurable_neg)
  have hmeasZ : ∀ t : Fin L, AEMeasurable (Z t) μ := fun t ↦ (hmeas t).neg
  have hbddZ : ∀ t : Fin L, ∀ᵐ ω ∂μ, Z t ω ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t
    filter_upwards [hbdd t] with ω ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hmeanZ : ∀ t : Fin L, 1 - 2 * p ≤ ∫ ω, Z t ω ∂μ := by
    intro t
    change 1 - 2 * p ≤ ∫ ω, -Y t ω ∂μ
    rw [integral_neg]
    linarith [hmean t]
  have hbound := hoeffding_blockMajority_pos hL hp hindZ hmeasZ hbddZ hmeanZ
  have hset : {ω | 0 ≤ ∑ t : Fin L, Y t ω} ⊆ {ω | ∑ t : Fin L, Z t ω ≤ 0} := by
    intro ω hω
    change 0 ≤ ∑ t : Fin L, Y t ω at hω
    change ∑ t : Fin L, -Y t ω ≤ 0
    rw [Finset.sum_neg_distrib]
    linarith
  exact (measureReal_mono hset).trans hbound

/-- Unified Hoeffding block-majority error probability bound for any embedded bit `b' : Bool`
when `1 - 2p ≤ QuantumInformation.bitSpin b' * 𝔼[Y t]`. -/
theorem hoeffding_blockMajority_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp : p ≤ 1 / 2) (b' : Bool)
    {Y : Fin L → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ t : Fin L, AEMeasurable (Y t) μ)
    (hbdd : ∀ t : Fin L, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ t : Fin L, 1 - 2 * p ≤ QuantumInformation.bitSpin b' * ∫ ω, Y t ω ∂μ) :
    μ.real {ω | majorityDecision (fun t ↦ Y t ω) ≠ b'} ≤
      Real.exp (-2 * (L : ℝ) * (1 / 2 - p) ^ 2) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  cases b'
  · have hmean' : ∀ t : Fin L, 1 - 2 * p ≤ ∫ ω, Y t ω ∂μ := by
      intro t
      simpa [QuantumInformation.bitSpin_false] using hmean t
    have hset : {ω | majorityDecision (fun t ↦ Y t ω) ≠ false} ⊆
        {ω | ∑ t : Fin L, Y t ω < 0} := by
      intro ω hω
      simpa [majorityDecision_eq_true_iff] using hω
    exact (measureReal_mono hset).trans
      (hoeffding_blockMajority_pos_lt hL hp hind hmeas hbdd hmean')
  · have hmean' : ∀ t : Fin L, ∫ ω, Y t ω ∂μ ≤ -(1 - 2 * p) := by
      intro t
      have h := hmean t
      rw [QuantumInformation.bitSpin_true] at h
      linarith
    have hset : {ω | majorityDecision (fun t ↦ Y t ω) ≠ true} ⊆
        {ω | 0 ≤ ∑ t : Fin L, Y t ω} := by
      intro ω hω
      simpa [majorityDecision_eq_false_iff] using hω
    exact (measureReal_mono hset).trans
      (hoeffding_blockMajority_neg hL hp hind hmeas hbdd hmean')

/-- Small-`ε` Hoeffding concentration: when the effective per-carrier error satisfies
`p ≤ 1 / 2 - c * ε` (`0 ≤ c`, `0 ≤ ε`), the block-majority error probability is bounded by
`exp(-2 * L * c^2 * ε^2)`. -/
theorem hoeffding_blockMajority_small_eps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {p c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hp : p ≤ 1 / 2 - c * ε)
    (b' : Bool) {Y : Fin L → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ t : Fin L, AEMeasurable (Y t) μ)
    (hbdd : ∀ t : Fin L, ∀ᵐ ω ∂μ, Y t ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ t : Fin L, 1 - 2 * p ≤ QuantumInformation.bitSpin b' * ∫ ω, Y t ω ∂μ) :
    μ.real {ω | majorityDecision (fun t ↦ Y t ω) ≠ b'} ≤
      Real.exp (-2 * (L : ℝ) * c ^ 2 * ε ^ 2) := by
  have hp_half : p ≤ 1 / 2 := by nlinarith
  have hbase := hoeffding_blockMajority_error hL hp_half b' hind hmeas hbdd hmean
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hle : c * ε ≤ 1 / 2 - p := by linarith
  have hsq : (c * ε) ^ 2 ≤ (1 / 2 - p) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc hε) hle 2
  have hLnonneg : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc -2 * (L : ℝ) * (1 / 2 - p) ^ 2
      ≤ -2 * (L : ℝ) * (c * ε) ^ 2 := by nlinarith
    _ = -2 * (L : ℝ) * c ^ 2 * ε ^ 2 := by ring

end HoeffdingConcentration

/-! ### Non-Vacuity Witness: `N = 16` (`4` Qubits), `L = 3`, `hamming74ECC` -/

section Witness

/-- Concrete 4-qubit (`N = 16`) cover-state schedule across `7` blocks of length `L = 3`. -/
def witnessCoverStates : Fin 7 → Fin 3 → EuclideanSpace ℂ (Fin 16) :=
  fun i t ↦ EuclideanSpace.single ⟨(i.val * 2 + t.val) % 16, Nat.mod_lt _ (by decide)⟩ (1 : ℂ)

theorem witnessCoverStates_def :
    witnessCoverStates = fun (i : Fin 7) (t : Fin 3) ↦
      EuclideanSpace.single ⟨(i.val * 2 + t.val) % 16, Nat.mod_lt _ (by decide)⟩ (1 : ℂ) := by
  rfl

/-- Concrete 4-bit hidden message for the Hamming(7, 4) witness. -/
def witnessMessage : Fin 4 → Bool := ![true, false, true, true]

theorem witnessMessage_def : witnessMessage = ![true, false, true, true] := by rfl

/-- Concrete 7-bit whitening key for the Hamming(7, 4) witness. -/
def witnessKey : Fin 7 → Bool := ![false, true, false, true, true, false, false]

theorem witnessKey_def :
    witnessKey = ![false, true, false, true, true, false, false] := by rfl

/-- Concrete `7 × 3` transmitted stego states at `N = 16`, `ε = 1 / 10`. -/
def witnessStegoStates : Fin 7 → Fin 3 → EuclideanSpace ℂ (Fin 16) :=
  encodeProtocolStates hamming74ECC (1 / 10 : ℝ) witnessMessage witnessKey witnessCoverStates

theorem witnessStegoStates_def :
    witnessStegoStates =
      encodeProtocolStates hamming74ECC (1 / 10 : ℝ) witnessMessage witnessKey
        witnessCoverStates := by rfl

/-- Non-vacuity witness (`N = 16` = `2^4`, `L = 3`, `hamming74ECC`): all `21` transmitted
stego states are normalized and end-to-end decoding succeeds despite `1` failed block
(block `0`) and `1` flipped carrier inside block `1`. -/
theorem witness_endToEnd_recovery :
    (∀ i : Fin 7, ∀ t : Fin 3,
      QuantumInformation.IsNormalizedState (witnessStegoStates i t)) ∧
      decodeProtocolMessage (L := 3) hamming74ECC witnessKey
        (fun i t ↦
          if i = 0 then
            -QuantumInformation.bitSpin
              (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
          else if i = 1 ∧ t = 2 then
            -QuantumInformation.bitSpin
              (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
          else
            QuantumInformation.bitSpin
              (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)) =
        witnessMessage := by
  have hnorm_cov : ∀ i : Fin 7, ∀ t : Fin 3,
      QuantumInformation.IsNormalizedState (witnessCoverStates i t) := by
    intro i t
    rw [witnessCoverStates_def]
    simp
  rw [witnessStegoStates_def]
  refine ⟨fun i t ↦ isNormalizedState_encodeProtocolStates hamming74ECC (1 / 10 : ℝ)
    witnessMessage witnessKey hnorm_cov i t, ?_⟩
  let Y : Fin 7 → Fin 3 → ℝ := fun i t ↦
    if i = 0 then
      -QuantumInformation.bitSpin
        (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
    else if i = 1 ∧ t = 2 then
      -QuantumInformation.bitSpin
        (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
    else
      QuantumInformation.bitSpin
        (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
  refine decodeProtocolMessage_eq_of_block_error_count_le hamming74ECC witnessMessage
    witnessKey Y ?_ ?_
  · intro i t
    dsimp only [Y]
    split_ifs <;>
      cases h1 : hamming74ECC.encode witnessMessage i <;>
      cases h2 : witnessKey i <;>
      simp [h1, h2]
  · have hsub : (Finset.univ.filter fun i : Fin 7 ↦
        ¬ (3 / 2 < (Finset.univ.filter fun t : Fin 3 ↦
          Y i t = QuantumInformation.bitSpin
            (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)).card)) ⊆
        ({0} : Finset (Fin 7)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra hi0
      rw [Finset.mem_singleton] at hi0
      apply hi.2
      have hcard : {0, 1} ⊆ (Finset.univ.filter fun t : Fin 3 ↦
          Y i t = QuantumInformation.bitSpin
            (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)) := by
        intro t ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · simp [Y, hi0]
        · rw [Finset.mem_singleton] at ht'
          subst ht'
          simp [Y, hi0]
      have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      exact lt_of_lt_of_le (by decide) (h2 ▸ Finset.card_le_card hcard)
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Concrete Hamming(7, 4) 1-error correction and 2-error miscorrection threshold witness. -/
theorem witness_hamming74_one_vs_two_error_threshold :
    let cw := hamming74ECC.encode witnessMessage
    let y1 : Fin 7 → Bool := fun i ↦ if i = 0 then !cw i else cw i
    let y2 : Fin 7 → Bool := fun i ↦ if i = 0 ∨ i = 1 then !cw i else cw i
    hamming74ECC.decode y1 = witnessMessage ∧ hamming74ECC.decode y2 ≠ witnessMessage := by
  intro cw y1 y2
  refine ⟨hamming74ECC.decode_encode_of_hammingDist_le witnessMessage y1 ?_,
    hamming74ECC_decode_ne_of_hammingDist_eq_two ?_⟩
  · have hfilt : (Finset.univ.filter fun i : Fin 7 ↦ y1 i ≠ cw i) = {0} := by
      ext i
      by_cases hi : i = 0 <;> simp [y1, hi]
    rw [hammingDist, hfilt, Finset.card_singleton, hamming74ECC_correctRadius]
  · have hfilt : (Finset.univ.filter fun i : Fin 7 ↦ y2 i ≠ cw i) = {0, 1} := by
      ext i
      by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;> simp [y2, hi0, hi1]
    rw [hammingDist, hfilt, Finset.card_pair (by decide)]

/-- Concrete end-to-end 2-block-error miscorrection witness (`N = 16`, `L = 3`): when two
blocks fail majority (exceeding `hamming74ECC.correctRadius = 1`), `decodeProtocolMessage`
does not recover `witnessMessage`. -/
theorem witness_protocol_two_block_miscorrection :
    decodeProtocolMessage (L := 3) hamming74ECC witnessKey
      (fun i _t ↦
        if i = 0 ∨ i = 1 then
          -QuantumInformation.bitSpin
            (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)
        else
          QuantumInformation.bitSpin
            (xorWhiten (hamming74ECC.encode witnessMessage) witnessKey i)) ≠
      witnessMessage := by
  let b := xorWhiten (hamming74ECC.encode witnessMessage) witnessKey
  let Y : Fin 7 → Fin 3 → ℝ := fun i _t ↦
    if i = 0 ∨ i = 1 then -QuantumInformation.bitSpin (b i)
    else QuantumInformation.bitSpin (b i)
  have hmaj : ∀ i : Fin 7,
      majorityDecision (Y i) = if i = 0 ∨ i = 1 then !b i else b i := by
    intro i
    refine majorityDecision_eq_of_strict_majority (fun t ↦ ?_) ?_
    · cases hbi : b i <;> by_cases hi : i = 0 ∨ i = 1 <;> simp [Y, hi, hbi]
    · have hfilt : (Finset.univ.filter fun t : Fin 3 ↦
          Y i t = QuantumInformation.bitSpin (if i = 0 ∨ i = 1 then !b i else b i)) =
          Finset.univ := by
        ext t
        by_cases hi : i = 0 ∨ i = 1
        · cases hbi : b i <;> simp [Y, hi, hbi]
        · simp [Y, hi]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      decide
  have hunwh : unwhitenBits (fun i ↦ majorityDecision (Y i)) witnessKey =
      fun i ↦ if i = 0 ∨ i = 1 then !hamming74ECC.encode witnessMessage i
        else hamming74ECC.encode witnessMessage i := by
    ext i
    rw [unwhitenBits_apply, hmaj i]
    by_cases hi : i = 0 ∨ i = 1 <;>
      cases hm : hamming74ECC.encode witnessMessage i <;>
      cases hr : witnessKey i <;> simp [b, hi, hm, hr]
  rw [decodeProtocolMessage_def, hunwh]
  refine hamming74ECC_decode_ne_of_hammingDist_eq_two ?_
  have hfilt : (Finset.univ.filter fun i : Fin 7 ↦
      (if i = 0 ∨ i = 1 then !hamming74ECC.encode witnessMessage i
        else hamming74ECC.encode witnessMessage i) ≠ hamming74ECC.encode witnessMessage i) =
      {0, 1} := by
    ext i
    by_cases hi0 : i = 0 <;> by_cases hi1 : i = 1 <;> simp [hi0, hi1]
  rw [hammingDist, hfilt, Finset.card_pair (by decide)]

end Witness

end Papers.arxiv_2609_07894
