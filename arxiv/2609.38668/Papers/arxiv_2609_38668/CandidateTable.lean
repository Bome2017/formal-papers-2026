module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.Membership

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Candidate-Table Decryption, Seriality Work/Depth, Min-Entropy, and Trace Divergence

Formalizes Section 10 (`\eqref{eq:table}`, Listing 4), Section 11.2 (bulk ciphertext expansion
ratio, line 1014), Appendix C.2 (conditional min-entropy single-guess bound, line 1344),
Appendix C.3 (`tab:seriality`), and Figure 3 (`\label{fig:trace}`) of Andrea Rondelli,
*"Z-Sigil: A Public-Key Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice
Keys"* (`arXiv:2609.38668v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_38668`.

* **Candidate-table decryption (Section 10, `\eqref{eq:table}`, Listing 4)**:
  `candidateTable`, `candidateTable_def`, `candidateTable_apply`, `decStreamFromTableStep`,
  `decStreamFromTableStep_def`, `decStreamFromTableStep_fst`, `decStreamFromTableStep_snd`,
  `decStreamFromTableState`, `decStreamFromTableState_zero`, `decStreamFromTableState_succ_of_lt`,
  `decStreamFromTable`, `decStreamFromTable_apply`, `decMessageFromTable`,
  `decMessageFromTable_def`, `decStreamFromTableState_eq_decStreamState`,
  `decStreamFromTable_eq_decStream`, `decMessageFromTable_eq_decMessage`,
  `decStreamFromTable_encStream_of_margin`, `decMessageFromTable_encMessage_of_margin`.
* **Table size, seriality work/depth (`tab:seriality`), bulk expansion, Figure 3 (`fig:trace`)**:
  `candidateTableEntries`, `exposedTableEntries`, `candidateTableBits`,
  `default_candidateTable_sizes`, `baselineWork`, `baselineDepth`, `prescribedWork`,
  `prescribedDepth`, `tableStage1Work`, `tableStage1Depth`, `tableStage2Work`,
  `tableStage2Depth`, `candidateTableWork`, `candidateTableDepth`, `candidateTableWork_eq`,
  `candidateTableDepth_eq`, `candidateTableWork_sub_prescribedWork`,
  `prescribedWork_le_candidateTableWork`, `candidateTableDepth_le_prescribedDepth`,
  `candidateTableDepth_lt_prescribedDepth`, `baselineDepth_le_candidateTableDepth`,
  `default_table_vs_prescribed_decodings`, `default_bulk_expansion_ratio`, `figTraceOrig`,
  `figTraceFlip`, `figTrace_prefix_eq`, `figTrace_first_diff`, `delayed_divergence_trace`,
  `xorDomainHash_trace_divergence_witness`.
* **Conditional min-entropy single-guess bound (Appendix C.2, line 1344) & non-vacuity**:
  `hasCondMinEntropy`, `hasCondMinEntropy_def`, `hasCondMinEntropy_of_pointwise`,
  `singleGuess_prob_le_of_condMinEntropy`, `singleGuess_det_prob_le_of_condMinEntropy`,
  `hasCondMinEntropy_uniform`, `default_membership_and_table_nonvacuous`.

## Source correspondence

* Section 4.1, Figure 3 (`\label{fig:trace}`, lines 495–514) and Appendix A.4 (lines 1284–1287):
  `figTraceOrig`, `figTraceFlip`, `figTrace_prefix_eq`, `figTrace_first_diff`,
  `delayed_divergence_trace`, `xorDomainHash_trace_divergence_witness`.
* Section 10 (`\label{sec:serial}`, `\eqref{eq:table}`, Figure 4, Listing 4, lines 946–983):
  `candidateTable`, `decStreamFromTable*`, `decMessageFromTable*`,
  `candidateTableEntries`, `exposedTableEntries`, `candidateTableBits`,
  `default_candidateTable_sizes`.
* Section 11.2 (line 1014): `default_bulk_expansion_ratio`.
* Appendix C.2 (line 1344): `hasCondMinEntropy`, `hasCondMinEntropy_of_pointwise`,
  `singleGuess_prob_le_of_condMinEntropy`, `singleGuess_det_prob_le_of_condMinEntropy`,
  `hasCondMinEntropy_uniform`.
* Appendix C.3 (`tab:seriality`, lines 1352–1365): `baselineWork`, `baselineDepth`,
  `prescribedWork`, `prescribedDepth`, `tableStage1Work`, `tableStage1Depth`,
  `tableStage2Work`, `tableStage2Depth`, `candidateTableWork`, `candidateTableDepth`,
  `default_table_vs_prescribed_decodings`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2609_38668

/-! ### Section 10: Candidate-table decryption (`\eqref{eq:table}`, Listing 4) -/

section CandidateTable

section
variable {q n k T L : ℕ} (hn : 1 ≤ n)

/-- Precomputed parallel candidate table `d[i, t] = Decode(v_i - ⟨s_t, u_i⟩)` for all positions
`i < L` and fibre indices `t < T` (`\eqref{eq:table}`, Listing 4 stage 1). -/
def candidateTable (s : Fin T → Fin k → NegacyclicRing q n)
    (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    Fin L → Fin T → Fin n → Bool :=
  fun i t ↦ decodePoly q n hn ((c i).2 - vecInner (s t) (c i).1)

/-- Definitional expansion of `candidateTable`. -/
theorem candidateTable_def (s : Fin T → Fin k → NegacyclicRing q n)
    (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    candidateTable hn s c =
      fun i t ↦ decodePoly q n hn ((c i).2 - vecInner (s t) (c i).1) := by rfl

/-- Pointwise evaluation of `candidateTable`. -/
@[simp] theorem candidateTable_apply (s : Fin T → Fin k → NegacyclicRing q n)
    (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n) (i : Fin L) (t : Fin T) :
    candidateTable hn s c i t = decodePoly q n hn ((c i).2 - vecInner (s t) (c i).1) := by rfl

end

section TableTraversal

variable {n T L : ℕ} {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
  (table : Fin L → Fin T → Fin n → Bool)

/-- Single sequential traversal step of Listing 4: looks up `t = H.fibre x`, unmasks
`m̂ = table[i, t] ⊕ H.mask x`, and advances `x ← H.chain i x m̂`. -/
def decStreamFromTableStep (i : ℕ) (x : State) (row : Fin T → Fin n → Bool) :
    State × (Fin n → Bool) :=
  let t := H.fibre x
  let mhat : Fin n → Bool := fun j ↦ xor (row t j) (H.mask x j)
  (H.chain i x mhat, mhat)

/-- Definitional expansion of `decStreamFromTableStep`. -/
theorem decStreamFromTableStep_def (i : ℕ) (x : State) (row : Fin T → Fin n → Bool) :
    decStreamFromTableStep H i x row =
      let t := H.fibre x
      let mhat : Fin n → Bool := fun j ↦ xor (row t j) (H.mask x j)
      (H.chain i x mhat, mhat) := by rfl

/-- First component of `decStreamFromTableStep`. -/
@[simp] theorem decStreamFromTableStep_fst (i : ℕ) (x : State) (row : Fin T → Fin n → Bool) :
    (decStreamFromTableStep H i x row).1 =
      H.chain i x (fun j ↦ xor (row (H.fibre x) j) (H.mask x j)) := by rfl

/-- Second component of `decStreamFromTableStep`. -/
@[simp] theorem decStreamFromTableStep_snd (i : ℕ) (x : State) (row : Fin T → Fin n → Bool) :
    (decStreamFromTableStep H i x row).2 =
      fun j ↦ xor (row (H.fibre x) j) (H.mask x j) := by rfl

/-- Running hash state during Listing 4's sequential walk over `table`. -/
def decStreamFromTableState : ℕ → State
  | 0 => H.init iv
  | i + 1 =>
    if hi : i < L then
      (decStreamFromTableStep H i (decStreamFromTableState i) (table ⟨i, hi⟩)).1
    else decStreamFromTableState i

/-- Initial state of `decStreamFromTableState`. -/
@[simp] theorem decStreamFromTableState_zero :
    decStreamFromTableState H iv table 0 = H.init iv := by
  rw [decStreamFromTableState]

/-- Inductive step of `decStreamFromTableState` for `i < L`. -/
@[simp] theorem decStreamFromTableState_succ_of_lt {i : ℕ} (hi : i < L) :
    decStreamFromTableState H iv table (i + 1) =
      (decStreamFromTableStep H i (decStreamFromTableState H iv table i) (table ⟨i, hi⟩)).1 := by
  conv_lhs => rw [decStreamFromTableState]
  simp only [hi, ↓reduceDIte]

/-- Output plaintext block `i` produced by Listing 4's sequential walk over `table`. -/
def decStreamFromTable (i : Fin L) : Fin n → Bool :=
  (decStreamFromTableStep H i.val (decStreamFromTableState H iv table i.val) (table i)).2

/-- Pointwise evaluation of `decStreamFromTable`. -/
@[simp] theorem decStreamFromTable_apply (i : Fin L) :
    decStreamFromTable H iv table i =
      fun j ↦ xor (table i (H.fibre (decStreamFromTableState H iv table i.val)) j)
        (H.mask (decStreamFromTableState H iv table i.val) j) := by rfl

end TableTraversal

/-- End-to-end framed message decryption from the precomputed candidate table (Listing 4,
`return Unframe(m[nu:])`). -/
def decMessageFromTable {T L : ℕ} {State : Type*} (H : DomainHash State defaultN T)
    (iv : Fin 32 → UInt8) (ν : ℕ) (table : Fin L → Fin T → Fin defaultN → Bool) :
    Option (List UInt8) :=
  if hν : ν ≤ L then
    unframeBytes <| List.ofFn fun i : Fin (L - ν) ↦
      bitsToBytes32 (decStreamFromTable H iv table ⟨ν + i.val, by omega⟩)
  else none

/-- Definitional expansion of `decMessageFromTable`. -/
theorem decMessageFromTable_def {T L : ℕ} {State : Type*} (H : DomainHash State defaultN T)
    (iv : Fin 32 → UInt8) (ν : ℕ) (table : Fin L → Fin T → Fin defaultN → Bool) :
    decMessageFromTable H iv ν table =
      if hν : ν ≤ L then
        unframeBytes <| List.ofFn fun i : Fin (L - ν) ↦
          bitsToBytes32 (decStreamFromTable H iv table ⟨ν + i.val, by omega⟩)
      else none := by rfl

/-- Exact state equivalence between `decStreamFromTableState` on `candidateTable` and
`decStreamState` for all `j ≤ L` (Section 10). -/
theorem decStreamFromTableState_eq_decStreamState {q n k T L : ℕ} (hn : 1 ≤ n)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    (s : Fin T → Fin k → NegacyclicRing q n)
    (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n) :
    ∀ j ≤ L,
      decStreamFromTableState H iv (candidateTable hn s c) j = decStreamState hn H iv s c j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjL : j < L := Nat.lt_of_succ_le hj
    rw [decStreamFromTableState_succ_of_lt H iv _ hjL, decStreamState_succ_of_lt hn H iv s c hjL,
      decStreamFromTableStep_fst, decStreamStep_fst, ih (Nat.le_of_lt hjL)]
    congr 1

/-- Exact block-wise equivalence: Listing 4's `decStreamFromTable` on `candidateTable` produces
the exact same output as prescribed `decStream` (Section 10). -/
theorem decStreamFromTable_eq_decStream {q n k T L : ℕ} (hn : 1 ≤ n)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    (s : Fin T → Fin k → NegacyclicRing q n)
    (c : Fin L → (Fin k → NegacyclicRing q n) × NegacyclicRing q n) (i : Fin L) :
    decStreamFromTable H iv (candidateTable hn s c) i = decStream hn H iv s c i := by
  rw [decStreamFromTable_apply, decStream_apply,
    decStreamFromTableState_eq_decStreamState hn H iv s c i.val (Nat.le_of_lt i.isLt)]
  ext j
  simp only [candidateTable_apply, decBlockAt_def, decBlock_apply]

/-- Exact message-level equivalence between `decMessageFromTable` and `decMessage`. -/
theorem decMessageFromTable_eq_decMessage {q k T L : ℕ} {State : Type*}
    (H : DomainHash State defaultN T) (iv : Fin 32 → UInt8) (ν : ℕ)
    (s : Fin T → Fin k → NegacyclicRing q defaultN)
    (c : Fin L → (Fin k → NegacyclicRing q defaultN) × NegacyclicRing q defaultN) :
    decMessageFromTable H iv ν (candidateTable (by decide) s c) = decMessage H iv s ν c := by
  rw [decMessageFromTable_def, decMessage_def]
  by_cases hν : ν ≤ L
  · simp only [hν, ↓reduceDIte]
    congr 1
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, decStreamFromTable_eq_decStream]
  · simp [hν]

/-- Candidate-table stream decryption recovers `m` whenever the margin condition holds at all
blocks. -/
theorem decStreamFromTable_encStream_of_margin {q n k T L : ℕ} [NeZero q] (hn : 1 ≤ n)
    {State : Type*} (H : DomainHash State n T) (iv : Fin 32 → UInt8)
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q n)) (b : Fin T → Fin k → NegacyclicRing q n)
    (s_int e_int : Fin T → Fin k → NegacyclicIntRing n)
    (r_int f_int : Fin L → Fin k → NegacyclicIntRing n) (g_int : Fin L → NegacyclicIntRing n)
    (m : Fin L → Fin n → Bool)
    (hb : ∀ t, b t = A *ᵥ redModqVec q n (s_int t) + redModqVec q n (e_int t))
    (hmargin : ∀ i : Fin L, ∀ c : Fin n, |(intCoeffEquiv n hn
      (unreducedError (s_int (blockSelector H iv m i)) (e_int (blockSelector H iv m i))
        (r_int i) (f_int i) (g_int i)) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    let c := encStream hn H iv A b (fun i ↦ redModqVec q n (r_int i))
      (fun i ↦ redModqVec q n (f_int i)) (fun i ↦ redModq q n (g_int i)) m
    let s := fun t ↦ redModqVec q n (s_int t)
    ∀ i : Fin L, decStreamFromTable H iv (candidateTable hn s c) i = m i := by
  intro c s i
  rw [decStreamFromTable_eq_decStream]
  exact ((decStream_encStream_of_margin hn H iv A b s_int e_int r_int f_int g_int m hb hmargin).2
    i).2.2

/-- Candidate-table message decryption recovers `some msg` for `msg.length < 2 ^ 64` under margin.
-/
theorem decMessageFromTable_encMessage_of_margin {q k T : ℕ} [NeZero q] {State : Type*}
    (H : DomainHash State defaultN T) (iv : Fin 32 → UInt8) {ν : ℕ}
    (A : Matrix (Fin k) (Fin k) (NegacyclicRing q defaultN))
    (b : Fin T → Fin k → NegacyclicRing q defaultN)
    (s_int e_int : Fin T → Fin k → NegacyclicIntRing defaultN)
    (pad : Fin ν → (Fin 32 → UInt8)) (msg : List UInt8)
    (r_int f_int : Fin (ν + framedBlockCount msg.length) → Fin k → NegacyclicIntRing defaultN)
    (g_int : Fin (ν + framedBlockCount msg.length) → NegacyclicIntRing defaultN)
    (hmsg : msg.length < 2 ^ 64)
    (hb : ∀ t, b t = A *ᵥ redModqVec q defaultN (s_int t) + redModqVec q defaultN (e_int t))
    (hmargin : ∀ i : Fin (ν + framedBlockCount msg.length), ∀ c : Fin defaultN,
      |(intCoeffEquiv defaultN (by decide) (unreducedError
        (s_int (blockSelector H iv (prependAndEncode pad msg) i))
        (e_int (blockSelector H iv (prependAndEncode pad msg) i))
        (r_int i) (f_int i) (g_int i)) c : ℝ)| < (q : ℝ) / 4 - 1 / 2) :
    decMessageFromTable H iv ν (candidateTable (by decide) (fun t ↦ redModqVec q defaultN (s_int t))
      (encMessage H iv A b pad msg (fun i ↦ redModqVec q defaultN (r_int i))
        (fun i ↦ redModqVec q defaultN (f_int i)) (fun i ↦ redModq q defaultN (g_int i)))) =
      some msg := by
  rw [decMessageFromTable_eq_decMessage]
  exact decMessage_encMessage_of_margin H iv A b s_int e_int pad msg r_int f_int g_int
    hmsg hb hmargin

end CandidateTable

/-! ### Section 10, Section 11.2, and Appendix C.3 (`tab:seriality`): Table sizes, work, depth,
bulk expansion, and `fig:trace` -/

section SerialityAndTraces

/-- Number of entries `L * T` in the full candidate table (Section 10, line 982). -/
def candidateTableEntries (L T : ℕ) : ℕ := L * T

/-- Number of entries `L * |K|` in the partial-exposure candidate table (Section 10, line 982). -/
def exposedTableEntries {T : ℕ} (L : ℕ) (K : Finset (Fin T)) : ℕ := L * K.card

/-- Storage size in bits `L * T * n` of the decoded candidate table (Section 10, `tab:seriality`).
-/
def candidateTableBits (L T n : ℕ) : ℕ := L * T * n

/-- Default example at `T = 16, L = 64, n = 256`: `1024` candidate entries and `32768`-byte table
(Section 10, line 982; Appendix C.3, line 1365). -/
theorem default_candidateTable_sizes :
    candidateTableEntries 64 defaultT = 1024 ∧
      candidateTableBits 64 defaultT defaultN / 8 = 32768 ∧
      exposedTableEntries 64 (Finset.univ : Finset (Fin defaultT)) = 1024 := by
  decide

/-- Work of the independent labelled baseline `L * W_dec` (`tab:seriality`). -/
def baselineWork (L W_dec : ℕ) : ℕ := L * W_dec

/-- Parallel depth of the independent labelled baseline `D_dec` (`tab:seriality`). -/
def baselineDepth (D_dec : ℕ) : ℕ := D_dec

/-- Work of the prescribed chained decryption loop `L * (W_dec + W_H)` (`tab:seriality`). -/
def prescribedWork (L W_dec W_H : ℕ) : ℕ := L * (W_dec + W_H)

/-- Parallel depth of the prescribed chained decryption loop `L * (D_dec + D_H)` (`tab:seriality`).
-/
def prescribedDepth (L D_dec D_H : ℕ) : ℕ := L * (D_dec + D_H)

/-- Work of Stage 1 (parallel table construction) `L * T * W_dec` (`fig:table`, Section 10). -/
def tableStage1Work (L T W_dec : ℕ) : ℕ := L * T * W_dec

/-- Parallel depth of Stage 1 `D_dec` (Section 10, line 982). -/
def tableStage1Depth (D_dec : ℕ) : ℕ := D_dec

/-- Work of Stage 2 (walk-guided traversal) `L * W_H` (Section 10). -/
def tableStage2Work (L W_H : ℕ) : ℕ := L * W_H

/-- Parallel depth of Stage 2 `L * D_H` (Section 10). -/
def tableStage2Depth (L D_H : ℕ) : ℕ := L * D_H

/-- Total work of the candidate-table algorithm `L * T * W_dec + L * W_H` (`tab:seriality`). -/
def candidateTableWork (L T W_dec W_H : ℕ) : ℕ :=
  tableStage1Work L T W_dec + tableStage2Work L W_H

/-- Total parallel depth of the candidate-table algorithm `D_dec + L * D_H` (`tab:seriality`). -/
def candidateTableDepth (L D_dec D_H : ℕ) : ℕ :=
  tableStage1Depth D_dec + tableStage2Depth L D_H

/-- Closed-form work identity `candidateTableWork = L * T * W_dec + L * W_H`. -/
theorem candidateTableWork_eq (L T W_dec W_H : ℕ) :
    candidateTableWork L T W_dec W_H = L * T * W_dec + L * W_H := by rfl

/-- Closed-form depth identity `candidateTableDepth = D_dec + L * D_H`. -/
theorem candidateTableDepth_eq (L D_dec D_H : ℕ) :
    candidateTableDepth L D_dec D_H = D_dec + L * D_H := by rfl

/-- Exact extra decoding work `(T - 1) * L * W_dec` paid by the candidate-table method for `1 ≤ T`.
-/
theorem candidateTableWork_sub_prescribedWork {T : ℕ} (hT : 1 ≤ T) (L W_dec W_H : ℕ) :
    candidateTableWork L T W_dec W_H = prescribedWork L W_dec W_H + L * (T - 1) * W_dec := by
  rw [candidateTableWork_eq, prescribedWork]
  have hT1 : T = 1 + (T - 1) := by omega
  conv_lhs => rw [hT1]
  ring

/-- For `1 ≤ T`, candidate-table work is at least prescribed-chain work. -/
theorem prescribedWork_le_candidateTableWork {T : ℕ} (hT : 1 ≤ T) (L W_dec W_H : ℕ) :
    prescribedWork L W_dec W_H ≤ candidateTableWork L T W_dec W_H := by
  rw [candidateTableWork_sub_prescribedWork hT]
  exact Nat.le_add_right _ _

/-- For `1 ≤ L`, candidate-table parallel depth is at most prescribed-chain depth (`tab:seriality`).
-/
theorem candidateTableDepth_le_prescribedDepth {L : ℕ} (hL : 1 ≤ L) (D_dec D_H : ℕ) :
    candidateTableDepth L D_dec D_H ≤ prescribedDepth L D_dec D_H := by
  rw [candidateTableDepth_eq, prescribedDepth, mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left D_dec hL) (L * D_H)

/-- Strict depth reduction `D_dec + L * D_H < L * (D_dec + D_H)` for `2 ≤ L` and `1 ≤ D_dec`. -/
theorem candidateTableDepth_lt_prescribedDepth {L D_dec : ℕ} (hL : 2 ≤ L) (hD : 1 ≤ D_dec)
    (D_H : ℕ) :
    candidateTableDepth L D_dec D_H < prescribedDepth L D_dec D_H := by
  rw [candidateTableDepth_eq, prescribedDepth, mul_add]
  have hlt : D_dec < L * D_dec := by nlinarith
  omega

/-- Candidate-table depth is at least the independent baseline depth `D_dec`. -/
theorem baselineDepth_le_candidateTableDepth (L D_dec D_H : ℕ) :
    baselineDepth D_dec ≤ candidateTableDepth L D_dec D_H :=
  Nat.le_add_right D_dec (L * D_H)

/-- Default seriality example (`T = 16, L = 64`): candidate table performs `1024` lattice decodings
versus `64` in the prescribed chain (`16×` decoding work) and stores `32768` bytes (`tab:seriality`,
line 1365). -/
theorem default_table_vs_prescribed_decodings :
    candidateTableEntries 64 defaultT = 1024 ∧
      prescribedWork 64 1 0 = 64 ∧
      candidateTableWork 64 defaultT 1 0 = 1024 ∧
      candidateTableEntries 64 defaultT = 16 * 64 ∧
      candidateTableBits 64 defaultT defaultN / 8 = 32768 := by
  decide

/-- Section 11.2 bulk expansion ratio (line 1014): at default parameters, a `2048`-byte message
produces a `99912`-byte ciphertext (`72 + 65 * 1536`), yielding an exact ratio in
`(48.78, 48.79)` (`≈ 48.79×`), while the per-block ratio is `1536 / 32 = 48`. -/
theorem default_bulk_expansion_ratio :
    let ctBytes2048 := 72 + framedBlockCount 2048 * (ctPairBitSize 12 defaultN defaultK / 8)
    let pairBytes := ctPairBitSize 12 defaultN defaultK / 8
    ctBytes2048 = 99912 ∧ pairBytes = 1536 ∧
      (48.78 : ℝ) < (ctBytes2048 : ℝ) / 2048 ∧ (ctBytes2048 : ℝ) / 2048 < 48.79 ∧
      pairBytes / 32 = 48 := by
  intro ctBytes2048 pairBytes
  have hsz := default_byte_sizes
  have hpair : pairBytes = 1536 := hsz.2.2.1
  have hct : ctBytes2048 = 99912 := hsz.2.2.2.1
  refine ⟨hct, hpair, ?_, ?_, ?_⟩
  · rw [hct]; norm_num
  · rw [hct]; norm_num
  · rw [hpair]

/-- Original selector trace of Figure 3 (`\label{fig:trace}`, Appendix A.4 line 1286):
`[14, 2, 3, 13, 3, 5, 1, 14]` at `T = 16, ν = 0`. -/
def figTraceOrig : Fin 8 → Fin defaultT := ![14, 2, 3, 13, 3, 5, 1, 14]

/-- Bit-0-of-block-3-flipped selector trace of Figure 3 (`\label{fig:trace}`, line 1286):
`[14, 2, 3, 13, 7, 7, 13, 1]` at `T = 16, ν = 0`. -/
def figTraceFlip : Fin 8 → Fin defaultT := ![14, 2, 3, 13, 7, 7, 13, 1]

/-- Figure 3 prefix invariance: selectors `0..3` coincide (`i ≤ 3`) between `figTraceOrig` and
`figTraceFlip`. -/
theorem figTrace_prefix_eq :
    ∀ i : Fin 8, i.val ≤ 3 → figTraceOrig i = figTraceFlip i := by
  decide

/-- Figure 3 delayed divergence: first divergence occurs at block `4`, and all blocks `4..7` differ
between `figTraceOrig` and `figTraceFlip`. -/
theorem figTrace_first_diff :
    figTraceOrig 4 ≠ figTraceFlip 4 ∧
      ∀ i : Fin 8, 4 ≤ i.val → figTraceOrig i ≠ figTraceFlip i := by
  decide

/-- Abstract one-block delayed-divergence theorem: two streams first differing at block `k` share
identical selectors on blocks `0..k` for every `DomainHash` (Figure 3 mechanism). -/
theorem delayed_divergence_trace {State : Type*} {n T L : ℕ} (H : DomainHash State n T)
    (iv : Fin 32 → UInt8) (m₀ m₁ : Fin L → Fin n → Bool) (k : ℕ)
    (hm : ∀ j : Fin L, j.val < k → m₀ j = m₁ j) (i : Fin L) (hik : i.val ≤ k) :
    blockSelector H iv m₀ i = blockSelector H iv m₁ i :=
  blockSelector_eq_of_le H iv m₀ m₁ hm i hik

/-- Concrete `xorDomainHash 256 16` trace witness mirroring Figure 3: flipping bit `0` of block `3`
leaves selectors `0..3` identical and forces divergence at block `4`. -/
theorem xorDomainHash_trace_divergence_witness (iv : Fin 32 → UInt8) :
    let H := xorDomainHash defaultN defaultT
    let m₀ : Fin 8 → Fin defaultN → Bool := fun _ _ ↦ false
    let m₁ : Fin 8 → Fin defaultN → Bool := fun i j ↦ decide (i.val = 3 ∧ j.val = 0)
    (∀ i : Fin 8, i.val ≤ 3 → blockSelector H iv m₀ i = blockSelector H iv m₁ i) ∧
      blockSelector H iv m₀ 4 ≠ blockSelector H iv m₁ 4 := by
  intro H m₀ m₁
  refine ⟨fun i hi ↦ delayed_divergence_trace H iv m₀ m₁ 3 (fun j hj ↦ ?_) i hi, ?_⟩
  · ext c; simp [m₀, m₁, show j.val ≠ 3 by omega]
  · have hst3 : chainState H iv m₀ 3 = chainState H iv m₁ 3 :=
      chainState_eq_of_lt H iv m₀ m₁
        (fun j hj ↦ funext fun c ↦ by simp [m₀, m₁, show j.val ≠ 3 by omega]) 3 le_rfl
    have h4₀ : blockSelector H iv m₀ 4 = H.fibre (H.chain 3 (chainState H iv m₀ 3) (m₀ 3)) := rfl
    have h4₁ : blockSelector H iv m₁ 4 = H.fibre (H.chain 3 (chainState H iv m₀ 3) (m₁ 3)) := by
      rw [blockSelector_def]
      change H.fibre (chainState H iv m₁ (3 + 1)) = _
      rw [chainState_succ_of_lt H iv m₁ (by decide), hst3]
      rfl
    rw [h4₀, h4₁]
    set st := chainState H iv m₀ 3
    let f₀ : Fin defaultN → Bool := H.chain 3 st (m₀ 3)
    let f₁ : Fin defaultN → Bool := H.chain 3 st (m₁ 3)
    have hdiff0 : f₀ 0 = !f₁ 0 := by
      simp [f₀, f₁, H, xorDomainHash_chain, m₀, m₁]
    have hsame : ∀ j : Fin defaultN, j ≠ 0 → f₀ j = f₁ j := fun j hj ↦ by
      simp [f₀, f₁, H, xorDomainHash_chain, m₀, m₁, hj]
    let w₀ : ℕ := ∑ j : Fin defaultN, if f₀ j then 1 else 0
    let w₁ : ℕ := ∑ j : Fin defaultN, if f₁ j then 1 else 0
    have hsplit₀ : w₀ = (if f₀ 0 then 1 else 0) +
        ∑ j ∈ Finset.univ.erase (0 : Fin defaultN), if f₀ j then 1 else 0 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hsplit₁ : w₁ = (if f₁ 0 then 1 else 0) +
        ∑ j ∈ Finset.univ.erase (0 : Fin defaultN), if f₁ j then 1 else 0 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have htail : (∑ j ∈ Finset.univ.erase (0 : Fin defaultN), if f₀ j then 1 else 0) =
        ∑ j ∈ Finset.univ.erase (0 : Fin defaultN), if f₁ j then 1 else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hsame j (Finset.ne_of_mem_erase hj)]
    intro heq
    have hmod : w₀ % defaultT = w₁ % defaultT := by
      have h := congrArg Fin.val heq
      simp only [H, xorDomainHash_fibre] at h
      exact h
    rw [hsplit₀, hsplit₁, htail, hdiff0] at hmod
    cases hf1 : f₁ 0 <;> simp [hf1, defaultT_eq] at hmod <;> omega

end SerialityAndTraces

/-! ### Appendix C.2: Conditional min-entropy single-guess bound and non-vacuity -/

section ConditionalMinEntropyAndNonvacuity

/-- Average conditional min-entropy bound `H_∞(X | V) ≥ h` for a joint distribution
`J : PMF (View × α)` (Appendix C.2, line 1344): `∑' v, ⨆ x, J (v, x) ≤ 2 ^ (-h)`. -/
def hasCondMinEntropy {View α : Type*} (J : PMF (View × α)) (h : ℝ) : Prop :=
  (∑' v : View, ⨆ x : α, J (v, x)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-h))

/-- Definitional expansion of `hasCondMinEntropy`. -/
theorem hasCondMinEntropy_def {View α : Type*} (J : PMF (View × α)) (h : ℝ) :
    hasCondMinEntropy J h ↔
      (∑' v : View, ⨆ x : α, J (v, x)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-h)) := Iff.rfl

/-- Pointwise worst-case conditional min-entropy `Pr[X = x | V = v] ≤ 2 ^ (-h)` implies average
conditional min-entropy `hasCondMinEntropy J h`. -/
theorem hasCondMinEntropy_of_pointwise {View α : Type*} (J : PMF (View × α)) (h : ℝ)
    (hpt : ∀ v : View, ∀ x : α, J (v, x) ≤ J.map Prod.fst v * ENNReal.ofReal ((2 : ℝ) ^ (-h))) :
    hasCondMinEntropy J h := by
  rw [hasCondMinEntropy_def]
  have hrow : ∀ v : View, (⨆ x : α, J (v, x)) ≤
      J.map Prod.fst v * ENNReal.ofReal ((2 : ℝ) ^ (-h)) :=
    fun v ↦ iSup_le (hpt v)
  refine (tsum_le_tsum hrow).trans_eq ?_
  rw [ENNReal.tsum_mul_right, (J.map Prod.fst).tsum_coe, one_mul]

/-- Single-guess success probability bound (Appendix C.2, line 1344): if `(V, X) ~ J` has
conditional min-entropy at least `h`, then every randomized single-guess strategy `guess : View →
PMF α` succeeds with probability at most `2 ^ (-h)`. -/
theorem singleGuess_prob_le_of_condMinEntropy {View α : Type*} [DecidableEq α]
    (J : PMF (View × α)) (h : ℝ) (hh : hasCondMinEntropy J h) (guess : View → PMF α) :
    pmfAcceptProb (J.bind fun vx ↦ (guess vx.1).map fun xhat ↦ decide (xhat = vx.2)) ≤
      (2 : ℝ) ^ (-h) := by
  rw [pmfAcceptProb_def]
  have hle : (J.bind fun vx ↦ (guess vx.1).map fun xhat ↦ decide (xhat = vx.2)) true ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-h)) := by
    have hbind : (J.bind fun vx ↦ (guess vx.1).map fun xhat ↦ decide (xhat = vx.2)) true =
        ∑' v : View, ∑' x : α, J (v, x) * guess v x := by
      rw [PMF.bind_apply]
      have hterm : ∀ vx : View × α,
          J vx * ((guess vx.1).map fun xhat ↦ decide (xhat = vx.2)) true =
            J (vx.1, vx.2) * guess vx.1 vx.2 := fun ⟨v, x⟩ ↦ by
        rw [PMF.map_apply, tsum_eq_single x]
        · simp
        · intro xhat hxhat
          simp [hxhat]
      simp_rw [hterm]
      exact tsum_prod' (f := fun vx : View × α ↦ J (vx.1, vx.2) * guess vx.1 vx.2)
    have hbound : (∑' v : View, ∑' x : α, J (v, x) * guess v x) ≤
        ∑' v : View, ⨆ x' : α, J (v, x') := by
      refine tsum_le_tsum fun v ↦ ?_
      calc ∑' x : α, J (v, x) * guess v x
          ≤ ∑' x : α, (⨆ x' : α, J (v, x')) * guess v x :=
            tsum_le_tsum fun x ↦
              mul_le_mul_of_nonneg_right (le_iSup (fun x' ↦ J (v, x')) x) zero_le
        _ = (⨆ x' : α, J (v, x')) * ∑' x : α, guess v x := ENNReal.tsum_mul_left
        _ = ⨆ x' : α, J (v, x') := by rw [(guess v).tsum_coe, mul_one]
    exact hbind ▸ hbound.trans ((hasCondMinEntropy_def J h).mp hh)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-- Deterministic single-guess specialization of `singleGuess_prob_le_of_condMinEntropy`. -/
theorem singleGuess_det_prob_le_of_condMinEntropy {View α : Type*} [DecidableEq α]
    (J : PMF (View × α)) (h : ℝ) (hh : hasCondMinEntropy J h) (g : View → α) :
    pmfAcceptProb (J.map fun vx ↦ decide (g vx.1 = vx.2)) ≤ (2 : ℝ) ^ (-h) := by
  have heq : (J.map fun vx ↦ decide (g vx.1 = vx.2)) =
      (J.bind fun vx ↦ (PMF.pure (g vx.1)).map fun xhat ↦ decide (xhat = vx.2)) := by
    simp only [← PMF.bind_pure_comp, PMF.pure_bind, Function.comp_def]
  rw [heq]
  exact singleGuess_prob_le_of_condMinEntropy J h hh (fun v ↦ PMF.pure (g v))

/-- An independent uniform `b`-bit secret (`|α| = 2 ^ b`) paired with any `View` marginal `PV`
satisfies `hasCondMinEntropy J b`. -/
theorem hasCondMinEntropy_uniform {View α : Type*} [Fintype α] [Nonempty α]
    (PV : PMF View) (b : ℕ) (hcard : Fintype.card α = 2 ^ b) :
    hasCondMinEntropy (PV.bind fun v ↦ (uniformPMF α).map fun x ↦ (v, x)) (b : ℝ) := by
  classical
  rw [hasCondMinEntropy_def]
  have hmass : ∀ v : View, ∀ x : α,
      (PV.bind fun v' ↦ (uniformPMF α).map fun x' ↦ (v', x')) (v, x) =
        PV v * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := fun v x ↦ by
    rw [PMF.bind_apply, tsum_eq_single v]
    · rw [PMF.map_apply, tsum_eq_single x]
      · simp [uniformPMF_apply, hcard]
      · intro x' hx'; simp [Ne.symm hx']
    · intro v' hv'
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun x' ↦ ?_).trans tsum_zero)
      simp [show (v, x) ≠ (v', x') from fun h ↦ hv' (Prod.ext_iff.mp h).1.symm]
  have hiSup : ∀ v : View,
      (⨆ x : α, (PV.bind fun v' ↦ (uniformPMF α).map fun x' ↦ (v', x')) (v, x)) ≤
        PV v * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := fun v ↦
    iSup_le fun x ↦ (hmass v x).le
  refine (tsum_le_tsum hiSup).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PV.tsum_coe, one_mul]
  rw [show ((2 ^ b : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ b) by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat],
    ← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg zero_le_two, Real.rpow_natCast]

/-- Non-vacuity theorem at default parameters `(q = 3329, n = 256, k = 3, T = 16, η = 2,
threshold = 192)`: exhibits keys in `keyGenPMF.support` and block coins in
`encBlockCoinsPMF.support` (with `A ≠ 0, A ≠ 1`, nontrivial `s_int, e_int, r_int`), demonstrating
(1) `membershipTest = true` on a valid encrypted block, (2) `membershipTest = false` on a constant
wrong-residual block, and (3) `decStreamFromTable` round-trip recovery on a multi-block stream. -/
theorem default_membership_and_table_nonvacuous (L : ℕ) [NeZero L] (iv : Fin 32 → UInt8)
    (t : Fin defaultT) (κ : Fin defaultN → Bool) (m : Fin L → Fin defaultN → Bool) :
    let A : Matrix (Fin defaultK) (Fin defaultK) (NegacyclicRing defaultQ defaultN) :=
      Matrix.of fun i j ↦ if i = j then modMk _ _ (Polynomial.C 1 + Polynomial.X) else 1
    let s_int : Fin defaultT → Fin defaultK → NegacyclicIntRing defaultN :=
      fun _ _ ↦ 1 + intMk defaultN Polynomial.X
    let e_int : Fin defaultT → Fin defaultK → NegacyclicIntRing defaultN := fun _ _ ↦ 2
    let r_int : Fin defaultK → NegacyclicIntRing defaultN := fun _ ↦ 1
    let f_int : Fin defaultK → NegacyclicIntRing defaultN := fun _ ↦ 1
    let g_int : NegacyclicIntRing defaultN := 1
    let b : Fin defaultT → Fin defaultK → NegacyclicRing defaultQ defaultN :=
      fun t' ↦ A *ᵥ redModqVec defaultQ defaultN (s_int t') +
        redModqVec defaultQ defaultN (e_int t')
    let H := xorDomainHash defaultN defaultT
    let c := encStream (by decide) H iv A b
      (fun _ ↦ redModqVec defaultQ defaultN r_int)
      (fun _ ↦ redModqVec defaultQ defaultN f_int)
      (fun _ ↦ redModq defaultQ defaultN g_int) m
    let uv := encBlock (by decide) A (b t) (redModqVec defaultQ defaultN r_int)
      (redModqVec defaultQ defaultN f_int) (redModq defaultQ defaultN g_int) κ (m 0)
    let badV : NegacyclicRing defaultQ defaultN :=
      (coeffEquiv defaultQ defaultN (by decide)).symm (fun _ ↦ (832 : ZMod defaultQ))
    (A, b, s_int, e_int) ∈ (keyGenPMF defaultQ defaultN defaultK defaultT defaultEta).support ∧
      (r_int, f_int, g_int) ∈
        (encBlockCoinsPMF defaultN defaultK defaultEta (by decide)).support ∧
      membershipTest defaultQ defaultN (by decide) defaultMembershipThreshold
        (redModqVec defaultQ defaultN (s_int t)) uv.1 uv.2 = true ∧
      membershipTest defaultQ defaultN (by decide) defaultMembershipThreshold
        (redModqVec defaultQ defaultN (s_int t)) 0 badV = false ∧
      ∀ i : Fin L,
        decStreamFromTable H iv
          (candidateTable (by decide) (fun t' ↦ redModqVec defaultQ defaultN (s_int t')) c) i =
          m i := by
  intro A s_int e_int r_int f_int g_int b H c uv badV
  have hs_sup : ∀ t' i j, -(defaultEta : ℤ) ≤ intCoeffEquiv defaultN (by decide) (s_int t' i) j ∧
      intCoeffEquiv defaultN (by decide) (s_int t' i) j ≤ defaultEta := by
    intro t' i j
    dsimp [s_int]
    rw [intCoeffEquiv_add, Pi.add_apply, intCoeffEquiv_one, intCoeffEquiv_X defaultN (by decide)]
    split_ifs <;> omega
  have he_sup : ∀ t' i j, -(defaultEta : ℤ) ≤ intCoeffEquiv defaultN (by decide) (e_int t' i) j ∧
      intCoeffEquiv defaultN (by decide) (e_int t' i) j ≤ defaultEta := by
    intro t' i j
    dsimp [e_int]
    rw [show (2 : NegacyclicIntRing defaultN) = (2 : ℕ) • 1 by simp, map_nsmul, Pi.smul_apply,
      intCoeffEquiv_one]
    split_ifs <;> norm_num
  have hr_sup : ∀ i j, -(defaultEta : ℤ) ≤ intCoeffEquiv defaultN (by decide) (r_int i) j ∧
      intCoeffEquiv defaultN (by decide) (r_int i) j ≤ defaultEta := by
    intro i j; dsimp [r_int]; rw [intCoeffEquiv_one]; split_ifs <;> omega
  have hg_sup : ∀ j, -(defaultEta : ℤ) ≤ intCoeffEquiv defaultN (by decide) g_int j ∧
      intCoeffEquiv defaultN (by decide) g_int j ≤ defaultEta := by
    intro j; dsimp [g_int]; rw [intCoeffEquiv_one]; split_ifs <;> omega
  have herr : ∀ t', unreducedError (s_int t') (e_int t') r_int f_int g_int =
      4 - 3 * intMk defaultN Polynomial.X := fun t' ↦ by
    dsimp only [s_int, e_int, r_int, f_int, g_int]
    rw [unreducedError_def]
    simp only [vecInner_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change (3 : NegacyclicIntRing defaultN) * 2 + 1 - 3 * (1 + intMk defaultN Polynomial.X) = _
    ring
  have hbound : ∀ t' c', |(intCoeffEquiv defaultN (by decide)
      (unreducedError (s_int t') (e_int t') r_int f_int g_int) c' : ℝ)| < 417 := fun t' c' ↦ by
    rw [herr t', intCoeffEquiv_sub, Pi.sub_apply,
      show (4 : NegacyclicIntRing defaultN) = (4 : ℕ) • 1 by simp, map_nsmul, Pi.smul_apply,
      intCoeffEquiv_one,
      show (3 : NegacyclicIntRing defaultN) * intMk defaultN Polynomial.X =
        (3 : ℕ) • intMk defaultN Polynomial.X by simp,
      map_nsmul, Pi.smul_apply, intCoeffEquiv_X defaultN (by decide)]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_support_keyGenPMF]; exact ⟨fun _ ↦ rfl, hs_sup, he_sup⟩
  · rw [encBlockCoinsPMF_def]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, mem_support_cbdVecPMF,
      mem_support_cbdPolyPMF]
    exact ⟨r_int, hr_sup, f_int, hr_sup, g_int, hg_sup, rfl⟩
  · exact membershipTest_encBlock_eq_true_of_margin (by decide) (by decide) A (b t) (s_int t)
      (e_int t) r_int f_int g_int κ (m 0) rfl (hbound t)
  · rw [membershipTest_eq_false_iff, membershipCount_def]
    have hzero : (Finset.univ.filter fun c' : Fin defaultN ↦
        isNearZeroOrDelta defaultQ (coeffEquiv defaultQ defaultN (by decide)
          (badV - vecInner (redModqVec defaultQ defaultN (s_int t)) 0) c')) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c' _
      simp only [vecInner_zero_right, sub_zero, badV, coeffEquiv_apply_symm,
        isNearZeroOrDelta_eq_true_iff, not_or, not_lt]
      have hd0 : circDist defaultQ (832 : ZMod defaultQ) 0 = 832 := by
        rw [circDist_zero_right, show (832 : ZMod defaultQ) = ((832 : ℤ) : ZMod defaultQ) by rfl,
          centerRep_intCast_of_bounds (q := defaultQ) (by rw [defaultQ_eq]; omega)]
        rfl
      have hd1 : circDist defaultQ (832 : ZMod defaultQ) (bitDelta defaultQ) = 832 := by
        rw [circDist_def, bitDelta_default,
          show (832 : ZMod defaultQ) - ((1664 : ℕ) : ZMod defaultQ) =
            ((-832 : ℤ) : ZMod defaultQ) by norm_num,
          centerRep_intCast_of_bounds (q := defaultQ) (by rw [defaultQ_eq]; omega)]
        rfl
      rw [hd0, hd1, defaultQ_eq]; decide
    rw [hzero, Finset.card_empty]
    decide
  · refine decStreamFromTable_encStream_of_margin (by decide) H iv A b s_int e_int
      (fun _ ↦ r_int) (fun _ ↦ f_int) (fun _ ↦ g_int) m (fun _ ↦ rfl) fun idx c' ↦ ?_
    exact (hbound (blockSelector H iv m idx) c').trans (by norm_num [defaultQ_eq])

end ConditionalMinEntropyAndNonvacuity

end Papers.arxiv_2609_38668

end
