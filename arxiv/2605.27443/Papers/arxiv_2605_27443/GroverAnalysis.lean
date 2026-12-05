module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Ulgen, Hasan Ozgur Cildiroglu, Oğuz
   Yayla, "Quantum Circuit Realization and Grover Cryptanalysis of the Hybrid ARX-SPN Cipher
   GFSPX", arXiv:2605.27443, https://arxiv.org/abs/2605.27443, DOI:
   https://doi.org/10.1088/1402-4896/ae86c7. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27443.FullCircuit
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Grover Cryptanalysis of GFSPX (Section 5)

This module formalizes Section 5 (`sec5`, `main.tex:422-532`) of Ulgen, Cildiroglu, and Yayla
(`arXiv:2605.27443`), including:

1. **False-positive / spurious-key analysis** (`main.tex:427, 527`): `r = 3` is the minimal integer
   with `r > 128 / 64`, reducing expected spurious keys to `2⁻¹²⁸ · (2¹²⁸ - 1) · 2⁻⁶⁴ < 2⁻⁶⁴`.
2. **Executable inner-parallelized `r`-pair Grover oracle** (`main.tex:427-435, 497`): on
   `209 * r + 1` qubits (`419` for `r = 2`, `628` for `r = 3`), constructed from `r` parallel
   instances of the verified 209-qubit `gfspxCircuit`, `(r - 1) * 128` key-fanout CNOTs, the
   `64 * r`-controlled multi-ciphertext equality marker, and full uncomputation (`gfspxInvCircuit` +
   fanout reversal). We prove exact computational-basis bit-flip and `|-⟩` phase-kickback
   correctness on `Cslib.Quantum.Qubits (209 * r + 1)`.
3. **Grover key recovery and BBBV lower bound** (`main.tex:425, 500`): direct instantiation of
   `Cslib.Quantum.grover_success` and `Cslib.Quantum.card_sub_two_le` on the `N = 2¹²⁸` GFSPX key
   space.
4. **Tables 5, 6, and 7 & NIST Level 1 evaluation** (`main.tex:438-529`): exact verification of
   Wiebe–Roetteler MCX T-counts (`32t - 84`), oracle resource tables, full Grover attack scaling
   (`1.09 × 2⁸⁰` / `1.64 × 2⁸⁰` T-gates, `1.06 × 2⁸¹` / `1.53 × 2⁸¹` gates, `1.46 × 2⁷⁷` depth,
   `1.55 × 2¹⁵⁸` / `1.12 × 2¹⁵⁹` total cost), strict failure of NIST Level 1 (`< 2¹⁷⁰`, both under
   Table 5 values and after correcting the `r = 3` SWAP carryover), and Table 7 `MAXDEPTH`
   exponents (`118, 94, 62` and `119, 95, 63`).
5. **Formalization Notes witnesses**: compiling theorems documenting three minor Section 5
   arithmetic/typographical notes (`main.tex:450-451, 497, 500`) that do not affect the paper's
   security conclusions.

## Main definitions

* `Papers.arxiv_2605_27443.groverOracleQubits`: `209 * r + 1` qubit footprint.
* `Papers.arxiv_2605_27443.oracleForwardCircuit`, `oracleUncomputeCircuit`,
  `groverOracleUnitary`: inner-parallelized `r`-pair GFSPX Grover oracle on
  `Cslib.Quantum.Qubits (209 * r + 1)`.
* `Papers.arxiv_2605_27443.mcxTGates`: Wiebe–Roetteler T-count `32 * t - 84` (`t ≥ 5`).
* `Papers.arxiv_2605_27443.Table5OracleRow`, `table5RowR2`, `table5RowR3`: exact Table 5 oracle
  resource rows (`main.tex:438-456`).

## Main results

* `Papers.arxiv_2605_27443.gfspx_min_pairs_eq_three`: `r = 3` is minimal for `r > 128 / 64`.
* `Papers.arxiv_2605_27443.groverOracleUnitary_ket`,
  `Papers.arxiv_2605_27443.groverOracleUnitary_phaseKickback`: exact bit-flip and phase-kickback
  correctness of the `(209 * r + 1)`-qubit inner-parallelized GFSPX oracle with full uncomputation.
* `Papers.arxiv_2605_27443.gfspx_grover_key_recovery`,
  `Papers.arxiv_2605_27443.gfspx_bbbv_query_lower_bound`: Grover key-recovery success (`≥ 1 -
  2⁻¹²⁸` in `≤ (π/4) 2⁶⁴` queries) and BBBV `Ω(2⁶⁴)` lower bound via `Cslib.Quantum`.
* `Papers.arxiv_2605_27443.table5_and_table6_verification`,
  `Papers.arxiv_2605_27443.gfspx_below_nist_level1`,
  `Papers.arxiv_2605_27443.table7_maxdepth_verification`: complete quantitative verification of
  Section 5.
* `Papers.arxiv_2605_27443.formalization_note_mcx_tgate_double_count`,
  `Papers.arxiv_2605_27443.formalization_note_r3_depth_exponent`,
  `Papers.arxiv_2605_27443.formalization_note_r3_swap_carryover`: formal witnesses for the
  Section 5 notes recorded in `README.md`.
-/

public section

namespace Papers.arxiv_2605_27443

open Cslib.Quantum
open Cslib.BitString

private theorem ite_pos'' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_neg'' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

/-! ### 1. Spurious-Key Elimination & Pair Count `r = 3` (`main.tex:427, 527`) -/

/-- Under the standard random-cipher heuristic for a `k`-bit key and `n`-bit block, the expected
number of spurious (false-positive) keys matching `r` plaintext-ciphertext pairs is
`(2^k - 1) / 2^(n * r)`. -/
noncomputable def expectedSpuriousKeys (k n r : ℕ) : ℝ :=
  ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ (n * r)

/-- For GFSPX (`k = 128`, `n = 64`), `r = 3` is the minimal integer satisfying `r > k / n`, and
gives strictly fewer than `2⁻⁶⁴` expected spurious keys (while `r = 2` still leaves `≈ 1` false
positive on average) (`main.tex:427, 527`). -/
theorem gfspx_min_pairs_eq_three :
    (∀ r : ℕ, 128 < 64 * r ↔ 3 ≤ r) ∧
    expectedSpuriousKeys 128 64 2 = 1 - (2 : ℝ)⁻¹ ^ 128 ∧
    expectedSpuriousKeys 128 64 3 < (2 : ℝ)⁻¹ ^ 64 := by
  refine ⟨fun r => by omega, ?_, ?_⟩
  · unfold expectedSpuriousKeys
    have h2 : (2 : ℝ) ^ (64 * 2) = (2 : ℝ) ^ 128 := by norm_num
    rw [h2, sub_div, div_self (by positivity), one_div, inv_pow]
  · unfold expectedSpuriousKeys
    have h1 : (2 : ℝ) ^ (64 * 3) = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 64 := by norm_num
    rw [h1, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
    nlinarith

/-! ### 2. Inner-Parallelized `r`-Pair Grover Oracle (`main.tex:427-435, 497`) -/

/-- Qubit footprint of the inner-parallelized `r`-pair GFSPX Grover oracle: `209 * r + 1` qubits
(`419` for `r = 2`, `628` for `r = 3`; `main.tex:429, 448, 450`). -/
@[expose] def groverOracleQubits (r : ℕ) : ℕ := gfspxQubits * r + 1

/-- Supplementary routing CNOT count `2 * (r - 1) * 128 + 64 * r` for key fanout/uncomputation and
ciphertext comparison (`384` for `r = 2`, `704` for `r = 3`; `main.tex:429`). -/
@[expose] def oracleRoutingCnots (r : ℕ) : ℕ := 2 * (r - 1) * 128 + 64 * r

/-- Exact oracle qubit counts (`419`, `628`) and routing CNOT counts (`384`, `704`) for `r = 2, 3`
(`main.tex:429, 448, 450`). -/
theorem groverOracle_dimensions :
    groverOracleQubits 2 = 419 ∧
    groverOracleQubits 3 = 628 ∧
    oracleRoutingCnots 2 = 384 ∧
    oracleRoutingCnots 3 = 704 := by
  decide

/-- Pack `r` independent 209-qubit GFSPX branch states `(pts j, keys j, 0¹⁶, 0)` and the 1-qubit
phase/target wire `target` into a `(209 * r + 1)`-qubit computational basis state. -/
@[expose] def packOracleBranches {r : ℕ} (pts : Fin r → BitVec 64) (keys : Fin r → BitVec 128)
    (target : Bool) : Fin (209 * r + 1) → Bool :=
  fun q =>
    if hq : q.val < 209 * r then
      packGFSPXState (pts ⟨q.val / 209, by omega⟩) (keys ⟨q.val / 209, by omega⟩) 0#16 false
        ⟨q.val % 209, Nat.mod_lt _ (by omega)⟩
    else
      target

/-- Initial computational basis state of the `r`-pair GFSPX Grover oracle: `r` known plaintexts
`pts`, a single 128-bit candidate master key `key` in branch `0` (with zero-initialized key
registers in branches `1..r-1`), all `17 * r` ancillas at `0`, and target qubit `target`. -/
@[expose] def packOracleState {r : ℕ} (pts : Fin r → BitVec 64) (key : BitVec 128)
    (target : Bool) : Fin (209 * r + 1) → Bool :=
  packOracleBranches pts (fun j => if j.val = 0 then key else 0#128) target

/-- Key-fanout CNOT network copying the 128-bit master key from branch `0` (`[64..191]`) into every
parallel branch `1 ≤ j < r` (`[209*j + 64 .. 209*j + 191]`), using `(r - 1) * 128` CNOT gates
(`main.tex:429`). -/
@[expose] def oracleKeyFanoutCircuit (r : ℕ) : List RevGate :=
  (List.range (r - 1)).flatMap fun d =>
    (List.range 128).map fun i => RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i)

/-- Parallel encryption stage executing `r` disjoint copies of `gfspxCircuit` on blocks
`[209 * j .. 209 * j + 208]` (`main.tex:427-429`). -/
@[expose] def oracleEncryptCircuit (r : ℕ) : List RevGate :=
  (List.range r).flatMap fun j => mapWiresList (fun t => 209 * j + t) gfspxCircuit

/-- Forward half of the `r`-pair GFSPX Grover oracle (`key fanout` followed by `r` parallel GFSPX
encryptions). -/
@[expose] def oracleForwardCircuit (r : ℕ) : List RevGate :=
  oracleKeyFanoutCircuit r ++ oracleEncryptCircuit r

/-- Reverse uncomputation half of the `r`-pair GFSPX Grover oracle (`r` parallel `GFSPX⁻¹`
instances followed by key-fanout uncomputation). -/
@[expose] def oracleUncomputeCircuit (r : ℕ) : List RevGate :=
  (oracleForwardCircuit r).reverse

private theorem wellFormedList_oracleKeyFanout (r : ℕ) :
    WellFormedList (209 * r) (oracleKeyFanoutCircuit r) := by
  refine wellFormedList_flatMap fun d hd => ?_
  have hdlt : d < r - 1 := List.mem_range.mp hd
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hilt : i < 128 := List.mem_range.mp hi
  rw [RevGate.wellFormed_cnot]
  omega

private theorem wellFormedList_oracleEncrypt (r : ℕ) :
    WellFormedList (209 * r) (oracleEncryptCircuit r) := by
  refine wellFormedList_flatMap fun j hj => ?_
  have hjlt : j < r := List.mem_range.mp hj
  exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
    wellFormedList_gfspxCircuit

/-- `oracleForwardCircuit r` is well-formed on the `209 * r` cipher/key/ancilla wires (leaving the
phase qubit `209 * r` completely untouched), hence also well-formed on `209 * r + 1` qubits. -/
theorem wellFormedList_oracleForwardCircuit (r : ℕ) :
    WellFormedList (209 * r + 1) (oracleForwardCircuit r) := by
  have hbase : WellFormedList (209 * r) (oracleForwardCircuit r) :=
    wellFormedList_append.mpr ⟨wellFormedList_oracleKeyFanout r, wellFormedList_oracleEncrypt r⟩
  intro g hg
  exact (hbase g hg).mono (by omega)

/-- Exact CNOT gate count of `oracleKeyFanoutCircuit r`: `(r - 1) * 128` CNOTs. -/
theorem countsOf_oracleKeyFanoutCircuit (r : ℕ) :
    countsOf (oracleKeyFanoutCircuit r) = ⟨0, (r - 1) * 128, 0, 0⟩ := by
  have h128 : ∀ d : ℕ,
      countsOf ((List.range 128).map fun i => RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i)) =
        ⟨0, 128, 0, 0⟩ := by
    intro d
    have hlen : ∀ k : ℕ,
        countsOf ((List.range k).map fun i => RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i)) =
          ⟨0, k, 0, 0⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, countsOf_append, ih]
        ext <;> simp [ResourceCounts.ofGate_cnot]
    exact hlen 128
  rw [oracleKeyFanoutCircuit, countsOf_flatMap]
  have hfold : ∀ (l : List ℕ),
      (l.map fun d => countsOf ((List.range 128).map fun i =>
        RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i))).foldr (· + ·) 0 =
        ⟨0, l.length * 128, 0, 0⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons]
      rw [h128, ih]
      ext <;> simp ; omega
  simpa only [List.length_range] using hfold (List.range (r - 1))

private theorem evalBits_oracleKeyFanout {r : ℕ} (hr : 1 ≤ r) (pts : Fin r → BitVec 64)
    (key : BitVec 128) (target : Bool) :
    evalBits (oracleKeyFanoutCircuit r) (packOracleState pts key target) =
      packOracleBranches pts (fun _ => key) target := by
  have hone : ∀ (d : ℕ) (hd : d + 1 < r) (keys : Fin r → BitVec 128),
      keys ⟨0, by omega⟩ = key → keys ⟨d + 1, hd⟩ = 0#128 →
      evalBits ((List.range 128).map fun i => RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i))
        (packOracleBranches pts keys target) =
        packOracleBranches pts (Function.update keys ⟨d + 1, hd⟩ key) target := by
    intro d hd keys hk0 hkd
    have hstep : ∀ n, n ≤ 128 → ∀ q,
        readBit (evalBits ((List.range n).map fun i =>
          RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i))
          (packOracleBranches pts keys target)) q =
        if 209 * (d + 1) + 64 ≤ q ∧ q < 209 * (d + 1) + 64 + n then
          key.getLsbD (q - (209 * (d + 1) + 64))
        else readBit (packOracleBranches pts keys target) q := by
      intro n hn
      induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q
        rw [List.range_succ, List.map_append, List.map_singleton, evalBits_append,
          evalBits_cons, evalBits_nil, RevGate.readBit_evalStep_cnot (by omega)]
        by_cases hq : q = 209 * (d + 1) + 64 + n
        · subst q
          rw [ite_pos'' (by omega), decide_eq_true rfl, Bool.true_and,
            ih (by omega) (209 * (d + 1) + 64 + n), ite_neg'' (by omega),
            ih (by omega) (64 + n), ite_neg'' (by omega),
            readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
          simp only [packOracleBranches, show 209 * (d + 1) + 64 + n < 209 * r by omega,
            show 64 + n < 209 * r by omega, ↓reduceDIte, packGFSPXState_apply]
          have hdiv1 : (209 * (d + 1) + 64 + n) / 209 = d + 1 := by omega
          have hmod1 : (209 * (d + 1) + 64 + n) % 209 = 64 + n := by omega
          have hdiv0 : (64 + n) / 209 = 0 := by omega
          have hmod0 : (64 + n) % 209 = 64 + n := by omega
          have hfin1 : (⟨(209 * (d + 1) + 64 + n) / 209, by omega⟩ : Fin r) = ⟨d + 1, hd⟩ :=
            Fin.ext hdiv1
          have hfin0 : (⟨(64 + n) / 209, by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext hdiv0
          simp only [hfin1, hfin0, hk0, hkd, hmod1, hmod0, show ¬ (64 + n < 64) by omega,
            show 64 + n < 192 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
            BitVec.getLsbD_zero, Bool.false_xor]
        · rw [decide_eq_false hq, Bool.false_and, Bool.xor_false, ih (by omega) q]
          by_cases h : 209 * (d + 1) + 64 ≤ q ∧ q < 209 * (d + 1) + 64 + n
          · rw [ite_pos'' h, ite_pos'' (by omega)]
          · rw [ite_neg'' h, ite_neg'' (by omega)]
    refine funext_readBit fun q => ?_
    rw [hstep 128 le_rfl q]
    by_cases hq : 209 * (d + 1) + 64 ≤ q ∧ q < 209 * (d + 1) + 192
    · rw [ite_pos'' (by omega), readBit_of_lt _ (by omega)]
      simp only [packOracleBranches, show q < 209 * r by omega, ↓reduceDIte, packGFSPXState_apply]
      have hdiv : q / 209 = d + 1 := by omega
      have hmod : q % 209 = q - 209 * (d + 1) := by omega
      have hfin : (⟨q / 209, by omega⟩ : Fin r) = ⟨d + 1, hd⟩ := Fin.ext hdiv
      simp only [hfin, Function.update_self, hmod, show ¬ (q - 209 * (d + 1) < 64) by omega,
        show q - 209 * (d + 1) < 192 by omega, ↓reduceIte,
        show q - (209 * (d + 1) + 64) = q - 209 * (d + 1) - 64 by omega]
    · rw [ite_neg'' (by omega)]
      by_cases hlt : q < 209 * r + 1
      · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt]
        by_cases hqr : q < 209 * r
        · simp only [packOracleBranches, hqr, ↓reduceDIte]
          by_cases hsame : q / 209 = d + 1
          · have hmod_not : ¬ (64 ≤ q % 209 ∧ q % 209 < 192) := by omega
            simp only [packGFSPXState_apply]
            by_cases h1 : q % 209 < 64
            · simp only [h1, ↓reduceIte]
            · simp only [h1, show ¬ (q % 209 < 192) by omega, ↓reduceIte]
          · have hne : (⟨q / 209, by omega⟩ : Fin r) ≠ ⟨d + 1, hd⟩ :=
              fun he => hsame (congrArg Fin.val he)
            rw [Function.update_of_ne hne]
        · simp only [packOracleBranches, hqr, ↓reduceDIte]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hloop : ∀ m, m ≤ r - 1 →
      evalBits ((List.range m).flatMap fun d =>
        (List.range 128).map fun i => RevGate.cnot (64 + i) (209 * (d + 1) + 64 + i))
        (packOracleState pts key target) =
        packOracleBranches pts (fun j => if j.val ≤ m then key else 0#128) target := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, evalBits_nil, packOracleState]
      congr 1; funext j; simp
    | succ m ih =>
      rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton, evalBits_append,
        ih (by omega)]
      rw [hone m (by omega) _ (by simp) (by simp)]
      congr 1
      funext j
      by_cases hj : j = ⟨m + 1, by omega⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have hjne : j.val ≠ m + 1 := fun h => hj (Fin.ext h)
        by_cases hle : j.val ≤ m
        · rw [ite_pos'' hle, ite_pos'' (by omega)]
        · rw [ite_neg'' hle, ite_neg'' (by omega)]
  rw [oracleKeyFanoutCircuit, hloop (r - 1) le_rfl]
  congr 1
  funext j
  rw [ite_pos'' (by omega)]

private theorem evalBits_oracleEncrypt {r : ℕ} (pts : Fin r → BitVec 64)
    (key : BitVec 128) (target : Bool) :
    evalBits (oracleEncryptCircuit r) (packOracleBranches pts (fun _ => key) target) =
      packOracleBranches (fun j => gfspxEncrypt key (pts j))
        (fun _ => roundKeyState key 19) target := by
  have hloop : ∀ m, m ≤ r →
      evalBits ((List.range m).flatMap fun j => mapWiresList (fun t => 209 * j + t) gfspxCircuit)
        (packOracleBranches pts (fun _ => key) target) =
        packOracleBranches
          (fun j => if j.val < m then gfspxEncrypt key (pts j) else pts j)
          (fun j => if j.val < m then roundKeyState key 19 else key) target := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, evalBits_nil]
      congr 1
    | succ m ih =>
      rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton, evalBits_append,
        ih (by omega)]
      set st := packOracleBranches
        (fun j => if j.val < m then gfspxEncrypt key (pts j) else pts j)
        (fun j => if j.val < m then roundKeyState key 19 else key) target
      have hfr := evalBits_mapWiresList (k := 209) (m := 209 * r + 1) (f := fun t => 209 * m + t)
        (fun _ hi => by omega) (fun _ _ _ _ h => by omega) wellFormedList_gfspxCircuit st
      have hsl : (fun t : Fin 209 => readBit st (209 * m + t.val)) =
          packGFSPXState (pts ⟨m, by omega⟩) key 0#16 false := by
        funext t
        rw [readBit_of_lt _ (by omega)]
        simp only [st, packOracleBranches, show 209 * m + t.val < 209 * r by omega, ↓reduceDIte]
        have hdiv : (209 * m + t.val) / 209 = m := by omega
        have hmod : (209 * m + t.val) % 209 = t.val := by omega
        simp only [hdiv, hmod, show ¬ (m < m) by omega, ↓reduceIte]
      refine funext_readBit fun q => ?_
      by_cases hqm : 209 * m ≤ q ∧ q < 209 * (m + 1)
      · have h1 := hfr.1 ⟨q - 209 * m, by omega⟩
        rw [show 209 * m + (q - 209 * m) = q by omega, hsl, gfspxCircuit_evalBits] at h1
        rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        simp only [packOracleBranches, show q < 209 * r by omega, ↓reduceDIte]
        have hdiv : q / 209 = m := by omega
        have hmod : q % 209 = q - 209 * m := by omega
        simp only [hdiv, hmod, show m < m + 1 by omega, ↓reduceIte]
      · rw [hfr.2 q (fun i hi => by omega)]
        by_cases hlt : q < 209 * r + 1
        · rw [readBit_of_lt _ hlt, readBit_of_lt _ hlt]
          by_cases hqr : q < 209 * r
          · simp only [st, packOracleBranches, hqr, ↓reduceDIte]
            have hne : q / 209 ≠ m := by omega
            by_cases hltm : q / 209 < m
            · simp only [hltm, show q / 209 < m + 1 by omega, ↓reduceIte]
            · simp only [hltm, show ¬ (q / 209 < m + 1) by omega, ↓reduceIte]
          · simp only [st, packOracleBranches, hqr, ↓reduceDIte]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  rw [oracleEncryptCircuit, hloop r le_rfl]
  congr 1 <;> (funext j; simp [j.isLt])

/-- Forward oracle stage computes all `r` parallel GFSPX encryptions while preserving `target`. -/
theorem evalBits_oracleForwardCircuit {r : ℕ} (hr : 1 ≤ r) (pts : Fin r → BitVec 64)
    (key : BitVec 128) (target : Bool) :
    evalBits (oracleForwardCircuit r) (packOracleState pts key target) =
      packOracleBranches (fun j => gfspxEncrypt key (pts j))
        (fun _ => roundKeyState key 19) target := by
  rw [oracleForwardCircuit, evalBits_append, evalBits_oracleKeyFanout hr, evalBits_oracleEncrypt]

/-- Classical involution flipping the phase qubit `209 * r` iff every parallel ciphertext register
`j : Fin r` equals the reference ciphertext `cts j` (`main.tex:497`). -/
@[expose] def oracleCompareMap (r : ℕ) (cts : Fin r → BitVec 64)
    (x : Fin (209 * r + 1) → Bool) : Fin (209 * r + 1) → Bool :=
  let matchAll : Bool := decide (∀ (j : Fin r) (b : Fin 64),
    x ⟨209 * j.val + b.val, by omega⟩ = (cts j).getLsbD b.val)
  Function.update x ⟨209 * r, by omega⟩ (x ⟨209 * r, by omega⟩ ^^ matchAll)

private theorem oracleCompareMap_involutive (r : ℕ) (cts : Fin r → BitVec 64) :
    Function.Involutive (oracleCompareMap r cts) := by
  intro x
  set y := oracleCompareMap r cts x
  have hcond : ∀ (j : Fin r) (b : Fin 64),
      y ⟨209 * j.val + b.val, by omega⟩ = x ⟨209 * j.val + b.val, by omega⟩ := by
    intro j b
    simp only [y, oracleCompareMap]
    exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _ x
  funext q
  by_cases hq : q = ⟨209 * r, by omega⟩
  · subst hq
    have hdec : decide (∀ (j : Fin r) (b : Fin 64),
        y ⟨209 * j.val + b.val, by omega⟩ = (cts j).getLsbD b.val) =
        decide (∀ (j : Fin r) (b : Fin 64),
          x ⟨209 * j.val + b.val, by omega⟩ = (cts j).getLsbD b.val) :=
      decide_eq_decide.mpr (by simp only [hcond])
    have hy : y ⟨209 * r, by omega⟩ =
        (x ⟨209 * r, by omega⟩ ^^
          decide (∀ (j : Fin r) (b : Fin 64),
            x ⟨209 * j.val + b.val, by omega⟩ = (cts j).getLsbD b.val)) := by
      simp only [y, oracleCompareMap, Function.update_self]
    change oracleCompareMap r cts y ⟨209 * r, by omega⟩ = x ⟨209 * r, by omega⟩
    simp only [oracleCompareMap, Function.update_self, hdec, hy,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [oracleCompareMap, Function.update_of_ne hq, y]

/-- Unitary `(64 * r)`-controlled multi-ciphertext equality marker on `Qubits (209 * r + 1)`. -/
noncomputable def oracleMarkUnitary (r : ℕ) (cts : Fin r → BitVec 64) :
    Qubits (209 * r + 1) ≃ₗᵢ[ℂ] Qubits (209 * r + 1) :=
  unitaryEquiv (Gate.ofInvolutive (oracleCompareMap r cts) (oracleCompareMap_involutive r cts))

private theorem oracleMarkUnitary_ket (r : ℕ) (cts : Fin r → BitVec 64)
    (x : Fin (209 * r + 1) → Bool) :
    oracleMarkUnitary r cts (ket x) = ket (oracleCompareMap r cts x) := by
  ext y
  rw [oracleMarkUnitary, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [ket_apply, hz]) (by simp)]
  simp only [ket_apply, ↓reduceIte, mul_one, Gate.ofInvolutive, Gate.ofPerm_apply]
  rfl

/-- **Composite `(209 * r + 1)`-qubit inner-parallelized GFSPX Grover oracle** (`U_f`, Fig. 13,
`main.tex:427-435`): `oracleForwardCircuit r` followed by `oracleMarkUnitary r cts` followed by
full uncomputation `oracleUncomputeCircuit r`. -/
noncomputable def groverOracleUnitary (r : ℕ) (cts : Fin r → BitVec 64) :
    Qubits (209 * r + 1) ≃ₗᵢ[ℂ] Qubits (209 * r + 1) :=
  (Circuit.eval (toCircuit (209 * r + 1) (oracleForwardCircuit r))).trans
    ((oracleMarkUnitary r cts).trans
      (Circuit.eval (toCircuit (209 * r + 1) (oracleUncomputeCircuit r))))

/-- **Exact computational-basis correctness of the `(209 * r + 1)`-qubit GFSPX Grover oracle**:
flips `target` iff `key` simultaneously encrypts all `r` plaintexts `pts j` to `cts j`, while
cleanly restoring all `r` plaintexts, auxiliary key copies, and `17 * r` ancillas
(`main.tex:427-429, 497`). -/
theorem groverOracleUnitary_ket {r : ℕ} (hr : 1 ≤ r) (pts cts : Fin r → BitVec 64)
    (key : BitVec 128) (target : Bool) :
    groverOracleUnitary r cts (ket (packOracleState pts key target)) =
      ket (packOracleState pts key
        (target ^^ decide (∀ j : Fin r, gfspxEncrypt key (pts j) = cts j))) := by
  have hwf := wellFormedList_oracleForwardCircuit r
  have hwf_rev := wellFormedList_reverse hwf
  rw [groverOracleUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    toCircuit_eval_ket hwf, evalBits_oracleForwardCircuit hr, oracleMarkUnitary_ket]
  have hmark : oracleCompareMap r cts
      (packOracleBranches (fun j => gfspxEncrypt key (pts j))
        (fun _ => roundKeyState key 19) target) =
      packOracleBranches (fun j => gfspxEncrypt key (pts j))
        (fun _ => roundKeyState key 19)
        (target ^^ decide (∀ j : Fin r, gfspxEncrypt key (pts j) = cts j)) := by
    have hiff : (∀ (j : Fin r) (b : Fin 64),
        packOracleBranches (fun j => gfspxEncrypt key (pts j))
          (fun _ => roundKeyState key 19) target ⟨209 * j.val + b.val, by omega⟩ =
          (cts j).getLsbD b.val) ↔
        (∀ j : Fin r, gfspxEncrypt key (pts j) = cts j) := by
      constructor
      · intro h j
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hjb := h j ⟨i, hi⟩
        simp only [packOracleBranches, show 209 * j.val + i < 209 * r by omega, ↓reduceDIte,
          packGFSPXState_apply] at hjb
        have hdiv : (209 * j.val + i) / 209 = j.val := by omega
        have hmod : (209 * j.val + i) % 209 = i := by omega
        have hfin : (⟨(209 * j.val + i) / 209, by omega⟩ : Fin r) = j := Fin.ext hdiv
        simp only [hfin, hmod, hi, ↓reduceIte] at hjb
        exact hjb
      · intro h j b
        simp only [packOracleBranches, show 209 * j.val + b.val < 209 * r by omega, ↓reduceDIte,
          packGFSPXState_apply]
        have hdiv : (209 * j.val + b.val) / 209 = j.val := by omega
        have hmod : (209 * j.val + b.val) % 209 = b.val := by omega
        have hfin : (⟨(209 * j.val + b.val) / 209, by omega⟩ : Fin r) = j := Fin.ext hdiv
        simp only [hfin, hmod, b.isLt, ↓reduceIte, h j]
    funext q
    by_cases hq : q = ⟨209 * r, by omega⟩
    · subst hq
      have hdec : decide (∀ (j : Fin r) (b : Fin 64),
          packOracleBranches (fun j => gfspxEncrypt key (pts j))
            (fun _ => roundKeyState key 19) target ⟨209 * j.val + b.val, by omega⟩ =
            (cts j).getLsbD b.val) =
          decide (∀ j : Fin r, gfspxEncrypt key (pts j) = cts j) :=
        decide_eq_decide.mpr hiff
      simp only [oracleCompareMap, Function.update_self]
      rw [hdec]
      simp only [packOracleBranches, show ¬ (209 * r < 209 * r) by omega, ↓reduceDIte]
    · have hqlt : q.val < 209 * r := by
        have hne : q.val ≠ 209 * r := fun h => hq (Fin.ext h)
        omega
      simp only [oracleCompareMap, Function.update_of_ne hq, packOracleBranches, hqlt, ↓reduceDIte]
  rw [hmark, oracleUncomputeCircuit, toCircuit_eval_ket hwf_rev]
  have hrev := evalBits_oracleForwardCircuit hr pts key
    (target ^^ decide (∀ j : Fin r, gfspxEncrypt key (pts j) = cts j))
  rw [← hrev, evalBits_reverse_cancel hwf]

/-- Phase-kickback input state `|P₁,…,Pᵣ, K, 0, -⟩` with the target qubit initialized in
`|-⟩ = (|0⟩ - |1⟩) / √2` (`main.tex:425, 497`). -/
noncomputable def oraclePhaseKickbackState {r : ℕ} (pts : Fin r → BitVec 64) (key : BitVec 128) :
    Qubits (209 * r + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ket (packOracleState pts key false) - ket (packOracleState pts key true))

/-- **Exact Grover phase-kickback theorem** (`main.tex:425, 497`): applying `groverOracleUnitary`
with the target qubit in `|-⟩` multiplies `|P₁,…,Pᵣ, K, 0, -⟩` by `-1` iff `key` matches all `r`
plaintext-ciphertext pairs, and by `+1` otherwise. -/
theorem groverOracleUnitary_phaseKickback {r : ℕ} (hr : 1 ≤ r) (pts cts : Fin r → BitVec 64)
    (key : BitVec 128) :
    groverOracleUnitary r cts (oraclePhaseKickbackState pts key) =
      (if ∀ j : Fin r, gfspxEncrypt key (pts j) = cts j then (-1 : ℂ) else 1) •
        oraclePhaseKickbackState pts key := by
  unfold oraclePhaseKickbackState
  rw [map_smul, map_sub, groverOracleUnitary_ket hr, groverOracleUnitary_ket hr]
  by_cases hmatch : ∀ j : Fin r, gfspxEncrypt key (pts j) = cts j
  · rw [decide_eq_true hmatch, ite_pos'' hmatch, Bool.false_xor, Bool.true_xor, Bool.not_true,
      neg_smul, one_smul, ← smul_neg, neg_sub]
  · rw [decide_eq_false hmatch, ite_neg'' hmatch, Bool.false_xor, Bool.true_xor, Bool.not_false,
      one_smul]

/-! ### 3. Grover Key-Recovery & BBBV Lower Bound via `Cslib.Quantum` (`main.tex:425, 500`) -/

/-- Exact Grover search-space size `N = 2¹²⁸` for 128-bit GFSPX keys. -/
@[expose] def gfspxKeySpaceSize : ℕ := 2 ^ 128

/-- Canonical index of a 128-bit GFSPX key in `Fin (2 ^ 128)`. -/
@[expose] def keyToFin (k : BitVec 128) : Fin gfspxKeySpaceSize :=
  ⟨k.toNat, k.isLt⟩

/-- **Grover key-recovery success on the 128-bit GFSPX key space** (`main.tex:425, 500`):
directly instantiating `Cslib.Quantum.grover_success` for `N = 2¹²⁸` proves that
`T = ⌊π / (4 · groverAngle 2¹²⁸)⌋ ≤ (π / 4) · 2⁶⁴` Grover iterations recover any unique target key
`k* : BitVec 128` with measurement probability at least `1 - 2⁻¹²⁸`. -/
theorem gfspx_grover_key_recovery (kStar : BitVec 128) :
    let N := gfspxKeySpaceSize
    let T := ⌊Real.pi / (4 * groverAngle N)⌋₊
    1 - ((2 : ℝ) ^ 128)⁻¹ ≤
      regProb (run (grover N) (uniform N) (marked (keyToFin kStar)) T) (keyToFin kStar) ∧
    (T : ℝ) ≤ Real.pi / 4 * (2 : ℝ) ^ 64 := by
  have hN : 2 ≤ gfspxKeySpaceSize := by decide
  have h := grover_success hN (keyToFin kStar)
  have hcast : (gfspxKeySpaceSize : ℝ) = (2 : ℝ) ^ 128 := by
    rw [gfspxKeySpaceSize]; exact Nat.cast_pow 2 128
  have hsqrt : Real.sqrt (gfspxKeySpaceSize : ℝ) = (2 : ℝ) ^ 64 := by
    rw [hcast, show (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_⟩
  · simpa only [hcast] using h.1
  · have h2 := h.2
    rw [hsqrt] at h2
    linarith

/-- **BBBV optimality lower bound for GFSPX key search** (`main.tex:425`): directly instantiating
`Cslib.Quantum.card_sub_two_le`, any `T`-query quantum key-recovery algorithm succeeding with
probability `≥ 2 / 3` on every 128-bit GFSPX key must make `T ≥ Ω(2⁶⁴)` oracle queries
(`2¹²⁸ - 2 ≤ 144 · T²`). -/
theorem gfspx_bbbv_query_lower_bound {W : Type*} [Fintype W]
    (U : ℕ → State gfspxKeySpaceSize W →ₗᵢ[ℂ] State gfspxKeySpaceSize W)
    {ψ₀ : State gfspxKeySpaceSize W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin gfspxKeySpaceSize, 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (2 : ℝ) ^ 128 - 2 ≤ 144 * (T : ℝ) ^ 2 := by
  have h := card_sub_two_le U hψ₀ T hsucc
  have hcast : (gfspxKeySpaceSize : ℝ) = (2 : ℝ) ^ 128 := by
    rw [gfspxKeySpaceSize]; exact Nat.cast_pow 2 128
  simpa only [hcast] using h

/-! ### 4. Tables 5, 6, 7 & NIST Level 1 Quantitative Analysis (`main.tex:438-529`) -/

/-- Wiebe–Roetteler fault-tolerant T-gate count `32 * t - 84` for a `t`-fold multi-controlled NOT
(`t ≥ 5`, `main.tex:497`). -/
@[expose] def mcxTGates (t : ℕ) : ℕ := 32 * t - 84

/-- Exact Wiebe–Roetteler MCX T-gate counts for `r = 2` (`t = 128`, `4,012` T-gates) and `r = 3`
(`t = 192`, `6,060` T-gates; `main.tex:497`). -/
theorem mcxTGates_gfspx :
    mcxTGates (64 * 2) = 4012 ∧ mcxTGates (64 * 3) = 6060 := by
  decide

/-- A row of Table 5 (`Grover_resource`, `main.tex:438-456`) recording the per-iteration GFSPX
Grover oracle gate counts, SWAP count, baseline/SWAP-inclusive costs, and circuit depth. -/
@[ext] structure Table5OracleRow where
  /-- Number of plaintext-ciphertext pairs `r`. -/
  pairs : ℕ
  /-- Total oracle qubit count `209 * r + 1`. -/
  qubits : ℕ
  /-- Number of `NOT` gates per oracle call. -/
  notCount : ℕ
  /-- Number of `CNOT` gates per oracle call. -/
  cnotCount : ℕ
  /-- Number of `CCNOT` (Toffoli) gates per oracle call (`2 * r * 3112`). -/
  ccnotCount : ℕ
  /-- Number of `SWAP` gates accounted in Table 5. -/
  swapCount : ℕ
  /-- Number of multi-controlled phase-marking gates (`1`). -/
  mcxCount : ℕ
  /-- Oracle circuit depth per Grover iteration. -/
  depth : ℕ
  deriving Repr

namespace Table5OracleRow

/-- Total gates reported in the `TOTAL` column of Table 5. -/
@[expose] def totalGates (row : Table5OracleRow) : ℕ :=
  row.notCount + row.cnotCount + row.ccnotCount + row.swapCount + row.mcxCount

/-- Baseline quantum cost `NOT + CNOT + 6 · CCNOT` (`COST` column of Table 5, `GATE COST` in
Table 6). -/
@[expose] def baselineCost (row : Table5OracleRow) : ℕ :=
  row.notCount + row.cnotCount + 6 * row.ccnotCount

/-- SWAP-inclusive quantum cost `COST + 3 · SWAP` (`COST*` column of Table 5, `‡` in Table 6). -/
@[expose] def swapInclusiveCost (row : Table5OracleRow) : ℕ :=
  row.baselineCost + 3 * row.swapCount

/-- Per-iteration T-gate count `7 · CCNOT + (32 · 64r - 84)` (`main.tex:497, 500`). -/
@[expose] def oracleTGates (row : Table5OracleRow) : ℕ :=
  7 * row.ccnotCount + mcxTGates (64 * row.pairs)

/-- Per-iteration Clifford+gate count `NOT + CNOT + 8 · CCNOT + SWAP` scaled by `(π/4) 2⁶⁴` to
produce the `#GATES` column of Table 6 (`main.tex:486-489, 500`). -/
@[expose] def oracleCliffordGatesBase (row : Table5OracleRow) : ℕ :=
  row.notCount + row.cnotCount + 8 * row.ccnotCount + row.swapCount

/-- SWAP-decomposed per-iteration gate count replacing each SWAP by 3 CNOTs (`+ 2 · SWAP`), scaled
by `(π/4) 2⁶⁴` to produce the `#GATES‡` entries of Table 6 (`main.tex:487, 489, 500`). -/
@[expose] def oracleCliffordGatesSwap (row : Table5OracleRow) : ℕ :=
  row.oracleCliffordGatesBase + 2 * row.swapCount

end Table5OracleRow

/-- Table 5 (`Grover_resource`) row for `r = 2` (`main.tex:448-449`). -/
@[expose] def table5RowR2 : Table5OracleRow :=
  ⟨2, 419, 10704, 45704, 12448, 20404, 1, 15277⟩

/-- Table 5 (`Grover_resource`) row for `r = 3` as published (`main.tex:450-451`, noting that
`swapCount = 20,404` carries over the `r = 2` SWAP budget rather than `6 × 5,097 = 30,582`). -/
@[expose] def table5RowR3 : Table5OracleRow :=
  ⟨3, 628, 16056, 68684, 18672, 20404, 1, 15279⟩

/-- Corrected `r = 3` row accounting for all `6 × 5,097 = 30,582` cipher SWAP gates across the
three GFSPX and three `GFSPX⁻¹` parallel instances. -/
@[expose] def table5RowR3CorrectedSwaps : Table5OracleRow :=
  { table5RowR3 with swapCount := 6 * 5097 }

/-- Optimal Grover iteration count approximation `(π / 4) · 2⁶⁴` (`main.tex:500, 527`). -/
noncomputable def groverIterApprox : ℝ := Real.pi / 4 * (2 : ℝ) ^ 64

/-- Exact verification of Table 5 (`Grover_resource`, `main.tex:438-456`). -/
theorem table5_verification :
    table5RowR2.qubits = groverOracleQubits 2 ∧
    table5RowR2.ccnotCount = 4 * paperGFSPXCounts.ccnotCount ∧
    table5RowR2.totalGates = 89261 ∧
    table5RowR2.baselineCost = 131096 ∧
    table5RowR2.swapInclusiveCost = 192308 ∧
    table5RowR3.qubits = groverOracleQubits 3 ∧
    table5RowR3.ccnotCount = 6 * paperGFSPXCounts.ccnotCount ∧
    table5RowR3.totalGates = 123817 ∧
    table5RowR3.baselineCost = 196772 ∧
    table5RowR3.swapInclusiveCost = 257984 := by
  rw [paperGFSPXCounts_eq]
  decide

private theorem pi_div_four_bounds :
    (0.785398 : ℝ) < Real.pi / 4 ∧ Real.pi / 4 < (0.78539825 : ℝ) := by
  constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- Exact verification of Table 6 (`oracle`, `main.tex:486-489`) and Section 5 / Conclusion scaling
estimates (`main.tex:500, 527, 529`):
- `r = 2`: T-gates `≈ 1.09 × 2⁸⁰`, `#GATES ≈ 1.06 × 2⁸¹` (`1.30 × 2⁸¹` w/ SWAP), depth
  `≈ 1.46 × 2⁷⁷`, total cost `≈ 1.55 × 2¹⁵⁸` (`1.91 × 2¹⁵⁸` w/ SWAP);
- `r = 3`: T-gates `≈ 1.64 × 2⁸⁰`, `#GATES ≈ 1.53 × 2⁸¹` (`1.77 × 2⁸¹` w/ SWAP), depth
  `≈ 1.46 × 2⁷⁷`, total cost `≈ 1.12 × 2¹⁵⁹` (`1.30 × 2¹⁵⁹` w/ SWAP);
- `r = 3 / r = 2` total-cost ratio `≈ 1.44` and `r = 3` SWAP overhead `≈ 16%`. -/
theorem table6_and_scaling_verification :
    ((1.09 : ℝ) * 2 ^ 80 < (table5RowR2.oracleTGates : ℝ) * groverIterApprox ∧
     (table5RowR2.oracleTGates : ℝ) * groverIterApprox < (1.095 : ℝ) * 2 ^ 80) ∧
    ((1.055 : ℝ) * 2 ^ 81 < (table5RowR2.oracleCliffordGatesBase : ℝ) * groverIterApprox ∧
     (table5RowR2.oracleCliffordGatesBase : ℝ) * groverIterApprox < (1.06 : ℝ) * 2 ^ 81) ∧
    ((1.30 : ℝ) * 2 ^ 81 < (table5RowR2.oracleCliffordGatesSwap : ℝ) * groverIterApprox ∧
     (table5RowR2.oracleCliffordGatesSwap : ℝ) * groverIterApprox < (1.305 : ℝ) * 2 ^ 81) ∧
    ((1.46 : ℝ) * 2 ^ 77 < (table5RowR2.depth : ℝ) * groverIterApprox ∧
     (table5RowR2.depth : ℝ) * groverIterApprox < (1.465 : ℝ) * 2 ^ 77) ∧
    ((1.545 : ℝ) * 2 ^ 158 <
      ((table5RowR2.oracleCliffordGatesBase : ℝ) * groverIterApprox) *
        ((table5RowR2.depth : ℝ) * groverIterApprox) ∧
     ((table5RowR2.oracleCliffordGatesBase : ℝ) * groverIterApprox) *
        ((table5RowR2.depth : ℝ) * groverIterApprox) < (1.55 : ℝ) * 2 ^ 158) ∧
    ((1.905 : ℝ) * 2 ^ 158 <
      ((table5RowR2.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR2.depth : ℝ) * groverIterApprox) ∧
     ((table5RowR2.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR2.depth : ℝ) * groverIterApprox) < (1.91 : ℝ) * 2 ^ 158) ∧
    ((1.635 : ℝ) * 2 ^ 80 < (table5RowR3.oracleTGates : ℝ) * groverIterApprox ∧
     (table5RowR3.oracleTGates : ℝ) * groverIterApprox < (1.64 : ℝ) * 2 ^ 80) ∧
    ((1.525 : ℝ) * 2 ^ 81 < (table5RowR3.oracleCliffordGatesBase : ℝ) * groverIterApprox ∧
     (table5RowR3.oracleCliffordGatesBase : ℝ) * groverIterApprox < (1.53 : ℝ) * 2 ^ 81) ∧
    ((1.765 : ℝ) * 2 ^ 81 < (table5RowR3.oracleCliffordGatesSwap : ℝ) * groverIterApprox ∧
     (table5RowR3.oracleCliffordGatesSwap : ℝ) * groverIterApprox < (1.77 : ℝ) * 2 ^ 81) ∧
    ((1.46 : ℝ) * 2 ^ 77 < (table5RowR3.depth : ℝ) * groverIterApprox ∧
     (table5RowR3.depth : ℝ) * groverIterApprox < (1.465 : ℝ) * 2 ^ 77) ∧
    ((1.115 : ℝ) * 2 ^ 159 <
      ((table5RowR3.oracleCliffordGatesBase : ℝ) * groverIterApprox) *
        ((table5RowR3.depth : ℝ) * groverIterApprox) ∧
     ((table5RowR3.oracleCliffordGatesBase : ℝ) * groverIterApprox) *
        ((table5RowR3.depth : ℝ) * groverIterApprox) < (1.12 : ℝ) * 2 ^ 159) ∧
    ((1.295 : ℝ) * 2 ^ 159 <
      ((table5RowR3.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR3.depth : ℝ) * groverIterApprox) ∧
     ((table5RowR3.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR3.depth : ℝ) * groverIterApprox) < (1.30 : ℝ) * 2 ^ 159) := by
  have ⟨hlo, hhi⟩ := pi_div_four_bounds
  have hT2 : table5RowR2.oracleTGates = 91148 := by decide
  have hG2b : table5RowR2.oracleCliffordGatesBase = 176396 := by decide
  have hG2s : table5RowR2.oracleCliffordGatesSwap = 217204 := by decide
  have hD2 : table5RowR2.depth = 15277 := rfl
  have hT3 : table5RowR3.oracleTGates = 136764 := by decide
  have hG3b : table5RowR3.oracleCliffordGatesBase = 254520 := by decide
  have hG3s : table5RowR3.oracleCliffordGatesSwap = 295328 := by decide
  have hD3 : table5RowR3.depth = 15279 := rfl
  have hpi2_lo : (0.616850 : ℝ) < (Real.pi / 4) ^ 2 := by nlinarith
  have hpi2_hi : (Real.pi / 4) ^ 2 < (0.616851 : ℝ) := by nlinarith
  simp only [hT2, hG2b, hG2s, hD2, hT3, hG3b, hG3s, hD3, groverIterApprox]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
          ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (1.09 : ℝ) * 2 ^ 16 < 91148 * (Real.pi / 4) := by linarith
    calc (1.09 : ℝ) * 2 ^ 80 = ((1.09 : ℝ) * 2 ^ 16) * 2 ^ 64 := by ring
      _ < (91148 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (91148 : ℝ) * (Real.pi / 4) < 1.095 * 2 ^ 16 := by linarith
    calc ((91148 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (91148 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.095 * 2 ^ 16) * 2 ^ 64 := by gcongr
      _ = 1.095 * 2 ^ 80 := by ring
  · have : (1.055 : ℝ) * 2 ^ 17 < 176396 * (Real.pi / 4) := by linarith
    calc (1.055 : ℝ) * 2 ^ 81 = ((1.055 : ℝ) * 2 ^ 17) * 2 ^ 64 := by ring
      _ < (176396 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (176396 : ℝ) * (Real.pi / 4) < 1.06 * 2 ^ 17 := by linarith
    calc ((176396 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (176396 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.06 * 2 ^ 17) * 2 ^ 64 := by gcongr
      _ = 1.06 * 2 ^ 81 := by ring
  · have : (1.30 : ℝ) * 2 ^ 17 < 217204 * (Real.pi / 4) := by linarith
    calc (1.30 : ℝ) * 2 ^ 81 = ((1.30 : ℝ) * 2 ^ 17) * 2 ^ 64 := by ring
      _ < (217204 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (217204 : ℝ) * (Real.pi / 4) < 1.305 * 2 ^ 17 := by linarith
    calc ((217204 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (217204 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.305 * 2 ^ 17) * 2 ^ 64 := by gcongr
      _ = 1.305 * 2 ^ 81 := by ring
  · have : (1.46 : ℝ) * 2 ^ 13 < 15277 * (Real.pi / 4) := by linarith
    calc (1.46 : ℝ) * 2 ^ 77 = ((1.46 : ℝ) * 2 ^ 13) * 2 ^ 64 := by ring
      _ < (15277 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (15277 : ℝ) * (Real.pi / 4) < 1.465 * 2 ^ 13 := by linarith
    calc ((15277 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (15277 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.465 * 2 ^ 13) * 2 ^ 64 := by gcongr
      _ = 1.465 * 2 ^ 77 := by ring
  · have : (1.545 : ℝ) * 2 ^ 30 < (176396 * 15277) * (Real.pi / 4) ^ 2 := by nlinarith
    calc (1.545 : ℝ) * 2 ^ 158 = ((1.545 : ℝ) * 2 ^ 30) * 2 ^ 128 := by ring
      _ < ((176396 * 15277) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by gcongr
      _ = _ := by push_cast; ring
  · have : ((176396 : ℝ) * 15277) * (Real.pi / 4) ^ 2 < 1.55 * 2 ^ 30 := by nlinarith
    calc (((176396 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15277 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((176396 * 15277) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (1.55 * 2 ^ 30) * 2 ^ 128 := by gcongr
      _ = 1.55 * 2 ^ 158 := by ring
  · have : (1.905 : ℝ) * 2 ^ 30 < (217204 * 15277) * (Real.pi / 4) ^ 2 := by nlinarith
    calc (1.905 : ℝ) * 2 ^ 158 = ((1.905 : ℝ) * 2 ^ 30) * 2 ^ 128 := by ring
      _ < ((217204 * 15277) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by gcongr
      _ = _ := by push_cast; ring
  · have : ((217204 : ℝ) * 15277) * (Real.pi / 4) ^ 2 < 1.91 * 2 ^ 30 := by nlinarith
    calc (((217204 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15277 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((217204 * 15277) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (1.91 * 2 ^ 30) * 2 ^ 128 := by gcongr
      _ = 1.91 * 2 ^ 158 := by ring
  · have : (1.635 : ℝ) * 2 ^ 16 < 136764 * (Real.pi / 4) := by linarith
    calc (1.635 : ℝ) * 2 ^ 80 = ((1.635 : ℝ) * 2 ^ 16) * 2 ^ 64 := by ring
      _ < (136764 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (136764 : ℝ) * (Real.pi / 4) < 1.64 * 2 ^ 16 := by linarith
    calc ((136764 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (136764 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.64 * 2 ^ 16) * 2 ^ 64 := by gcongr
      _ = 1.64 * 2 ^ 80 := by ring
  · have : (1.525 : ℝ) * 2 ^ 17 < 254520 * (Real.pi / 4) := by linarith
    calc (1.525 : ℝ) * 2 ^ 81 = ((1.525 : ℝ) * 2 ^ 17) * 2 ^ 64 := by ring
      _ < (254520 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (254520 : ℝ) * (Real.pi / 4) < 1.53 * 2 ^ 17 := by linarith
    calc ((254520 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (254520 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.53 * 2 ^ 17) * 2 ^ 64 := by gcongr
      _ = 1.53 * 2 ^ 81 := by ring
  · have : (1.765 : ℝ) * 2 ^ 17 < 295328 * (Real.pi / 4) := by linarith
    calc (1.765 : ℝ) * 2 ^ 81 = ((1.765 : ℝ) * 2 ^ 17) * 2 ^ 64 := by ring
      _ < (295328 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (295328 : ℝ) * (Real.pi / 4) < 1.77 * 2 ^ 17 := by linarith
    calc ((295328 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (295328 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.77 * 2 ^ 17) * 2 ^ 64 := by gcongr
      _ = 1.77 * 2 ^ 81 := by ring
  · have : (1.46 : ℝ) * 2 ^ 13 < 15279 * (Real.pi / 4) := by linarith
    calc (1.46 : ℝ) * 2 ^ 77 = ((1.46 : ℝ) * 2 ^ 13) * 2 ^ 64 := by ring
      _ < (15279 * (Real.pi / 4)) * 2 ^ 64 := by gcongr
      _ = _ := by push_cast; ring
  · have : (15279 : ℝ) * (Real.pi / 4) < 1.465 * 2 ^ 13 := by linarith
    calc ((15279 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)
        = (15279 * (Real.pi / 4)) * 2 ^ 64 := by push_cast; ring
      _ < (1.465 * 2 ^ 13) * 2 ^ 64 := by gcongr
      _ = 1.465 * 2 ^ 77 := by ring
  · have : (1.115 : ℝ) * 2 ^ 31 < (254520 * 15279) * (Real.pi / 4) ^ 2 := by nlinarith
    calc (1.115 : ℝ) * 2 ^ 159 = ((1.115 : ℝ) * 2 ^ 31) * 2 ^ 128 := by ring
      _ < ((254520 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by gcongr
      _ = _ := by push_cast; ring
  · have : ((254520 : ℝ) * 15279) * (Real.pi / 4) ^ 2 < 1.12 * 2 ^ 31 := by nlinarith
    calc (((254520 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15279 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((254520 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (1.12 * 2 ^ 31) * 2 ^ 128 := by gcongr
      _ = 1.12 * 2 ^ 159 := by ring
  · have : (1.295 : ℝ) * 2 ^ 31 < (295328 * 15279) * (Real.pi / 4) ^ 2 := by nlinarith
    calc (1.295 : ℝ) * 2 ^ 159 = ((1.295 : ℝ) * 2 ^ 31) * 2 ^ 128 := by ring
      _ < ((295328 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by gcongr
      _ = _ := by push_cast; ring
  · have : ((295328 : ℝ) * 15279) * (Real.pi / 4) ^ 2 < 1.30 * 2 ^ 31 := by nlinarith
    calc (((295328 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15279 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((295328 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (1.30 * 2 ^ 31) * 2 ^ 128 := by gcongr
      _ = 1.30 * 2 ^ 159 := by ring

/-- Exact verification of the `r = 2 → r = 3` total-cost scaling factor `≈ 1.44` (`main.tex:527`)
and the `r = 3` SWAP overhead `≈ 16%` (`main.tex:529`). -/
theorem r3_cost_ratio_and_swap_overhead :
    (1.44 : ℝ) <
      ((table5RowR3.oracleCliffordGatesBase : ℝ) * table5RowR3.depth) /
        ((table5RowR2.oracleCliffordGatesBase : ℝ) * table5RowR2.depth) ∧
    ((table5RowR3.oracleCliffordGatesBase : ℝ) * table5RowR3.depth) /
      ((table5RowR2.oracleCliffordGatesBase : ℝ) * table5RowR2.depth) < (1.445 : ℝ) ∧
    (0.16 : ℝ) <
      ((table5RowR3.oracleCliffordGatesSwap : ℝ) - table5RowR3.oracleCliffordGatesBase) /
        (table5RowR3.oracleCliffordGatesBase : ℝ) ∧
    ((table5RowR3.oracleCliffordGatesSwap : ℝ) - table5RowR3.oracleCliffordGatesBase) /
      (table5RowR3.oracleCliffordGatesBase : ℝ) < (0.161 : ℝ) := by
  have hG2b : table5RowR2.oracleCliffordGatesBase = 176396 := by decide
  have hG3b : table5RowR3.oracleCliffordGatesBase = 254520 := by decide
  have hG3s : table5RowR3.oracleCliffordGatesSwap = 295328 := by decide
  have hD2 : table5RowR2.depth = 15277 := rfl
  have hD3 : table5RowR3.depth = 15279 := rfl
  simp only [hG2b, hG3b, hG3s, hD2, hD3]
  norm_num

/-- **Main post-quantum security conclusion (`main.tex:503, 529, 532`)**: GFSPX falls strictly below
the NIST PQC Level 1 (`AES-128`) attack-cost threshold `2¹⁷⁰` (by a factor exceeding `2¹⁰`) under
every `r ∈ {2, 3}` configuration—both for the Table 5/6 figures and after correcting the `r = 3`
SWAP count to `6 × 5,097 = 30,582`. -/
theorem gfspx_below_nist_level1 :
    ((table5RowR2.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
      ((table5RowR2.depth : ℝ) * groverIterApprox) < (2 : ℝ) ^ 170 ∧
    ((table5RowR3.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
      ((table5RowR3.depth : ℝ) * groverIterApprox) < (2 : ℝ) ^ 170 ∧
    ((table5RowR3CorrectedSwaps.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
      ((table5RowR3CorrectedSwaps.depth : ℝ) * groverIterApprox) < (2 : ℝ) ^ 170 := by
  have h6 := table6_and_scaling_verification
  have ⟨_, hhi⟩ := pi_div_four_bounds
  have hpi2_hi : (Real.pi / 4) ^ 2 < (0.616851 : ℝ) := by nlinarith
  have hG3c : table5RowR3CorrectedSwaps.oracleCliffordGatesSwap = 325862 := by decide
  have hD3c : table5RowR3CorrectedSwaps.depth = 15279 := rfl
  refine ⟨?_, ?_, ?_⟩
  · calc _ < (1.91 : ℝ) * 2 ^ 158 := h6.2.2.2.2.2.1.2
      _ < (2 : ℝ) ^ 170 := by norm_num
  · calc _ < (1.30 : ℝ) * 2 ^ 159 := h6.2.2.2.2.2.2.2.2.2.2.2.2
      _ < (2 : ℝ) ^ 170 := by norm_num
  · simp only [hG3c, hD3c, groverIterApprox]
    have hcoeff : ((325862 : ℝ) * 15279) * (Real.pi / 4) ^ 2 < 2 ^ 42 := by nlinarith
    calc (((325862 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15279 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((325862 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (2 : ℝ) ^ 42 * 2 ^ 128 := by gcongr
      _ = (2 : ℝ) ^ 170 := by ring

/-- Exact verification of Table 7 (`tab5`, `main.tex:505-516`) NIST `MAXDEPTH` exponents
(`2¹⁵⁸ / MAXDEPTH` and `2¹⁵⁹ / MAXDEPTH` for `MAXDEPTH ∈ {2⁴⁰, 2⁶⁴, 2⁹⁶}`). -/
theorem table7_maxdepth_verification :
    158 - 40 = 118 ∧ 158 - 64 = 94 ∧ 158 - 96 = 62 ∧
    159 - 40 = 119 ∧ 159 - 64 = 95 ∧ 159 - 96 = 63 := by
  decide

/-! ### 5. Section 5 Formalization-Note Witnesses (`README.md ## Formalization Notes`) -/

/-- **Formalization Note 1 (`main.tex:497`)**: for `r = 3`, Table 5's `18,672` Toffoli gates
already equal `2r · 3,112 = 6 · 3,112` across all six parallel cipher instances. Multiplying by
`2r = 6` again yields `784,224` (`6,060 / 784,224 ≈ 0.77% < 1%`), whereas the actual `r = 3`
cipher Toffoli T-count is `18,672 · 7 = 130,704` (used on `main.tex:500` to obtain
`1.64 × 2⁸⁰`), giving an MCX share of `6,060 / 130,704 ≈ 4.64%` (`6,060 / 136,764 ≈ 4.43% < 5%`
of total oracle T-gates). -/
theorem formalization_note_mcx_tgate_double_count :
    table5RowR3.ccnotCount = 2 * 3 * paperGFSPXCounts.ccnotCount ∧
    table5RowR3.ccnotCount * 7 = 130704 ∧
    2 * 3 * table5RowR3.ccnotCount * 7 = 784224 ∧
    (0.044 : ℝ) < (mcxTGates 192 : ℝ) / (table5RowR3.oracleTGates : ℝ) ∧
    (mcxTGates 192 : ℝ) / (table5RowR3.oracleTGates : ℝ) < (0.045 : ℝ) ∧
    (0.046 : ℝ) < (mcxTGates 192 : ℝ) / ((table5RowR3.ccnotCount * 7 : ℕ) : ℝ) ∧
    (mcxTGates 192 : ℝ) / ((table5RowR3.ccnotCount * 7 : ℕ) : ℝ) < (0.047 : ℝ) := by
  have hcc : table5RowR3.ccnotCount = 2 * 3 * paperGFSPXCounts.ccnotCount := by
    rw [paperGFSPXCounts_eq]; decide
  have h1 : table5RowR3.ccnotCount * 7 = 130704 := by decide
  have h2 : 2 * 3 * table5RowR3.ccnotCount * 7 = 784224 := by decide
  have hm : mcxTGates 192 = 6060 := by decide
  have ht : table5RowR3.oracleTGates = 136764 := by decide
  refine ⟨hcc, h1, h2, ?_, ?_, ?_, ?_⟩ <;> (simp only [hm, ht, h1]; norm_num)

/-- **Formalization Note 2 (`main.tex:500` vs. Table 6 `main.tex:488` and Conclusion
`main.tex:527`)**: the `r = 3` execution critical depth `15,279 · (π/4) · 2⁶⁴` lies strictly inside
`(1.46 × 2⁷⁷, 1.465 × 2⁷⁷)` (matching Table 6 and the Conclusion) and is strictly less than
`1.46 × 2⁷⁸` (`main.tex:500` contains a power-of-two exponent typo `2⁷⁸` for `2⁷⁷`). -/
theorem formalization_note_r3_depth_exponent :
    (1.46 : ℝ) * 2 ^ 77 < (table5RowR3.depth : ℝ) * groverIterApprox ∧
    (table5RowR3.depth : ℝ) * groverIterApprox < (1.465 : ℝ) * 2 ^ 77 ∧
    (table5RowR3.depth : ℝ) * groverIterApprox < (1.46 : ℝ) * 2 ^ 78 := by
  have h := table6_and_scaling_verification.2.2.2.2.2.2.2.2.2.1
  refine ⟨h.1, h.2, ?_⟩
  linarith [h.2, show (1.465 : ℝ) * 2 ^ 77 < 1.46 * 2 ^ 78 by norm_num]

/-- **Formalization Note 3 (`main.tex:450-451`)**: in Table 5, the `r = 3` row carries over the
`r = 2` SWAP count (`20,404` SWAPs, adding `61,212 = 3 × 20,404` to `COST` to get `COST* = 257,984`)
even though `2r = 6` parallel GFSPX instances contain `6 × 5,097 = 30,582` cipher SWAP gates
(`3 × 30,582 = 91,746`, yielding `COST* ≥ 288,518`). As proved in `gfspx_below_nist_level1`,
even with all `30,582` SWAPs included (`TOTAL COST ≈ 1.43 × 2¹⁵⁹`), GFSPX remains strictly below
the NIST Level 1 threshold `2¹⁷⁰`. -/
theorem formalization_note_r3_swap_carryover :
    table5RowR3.swapInclusiveCost - table5RowR3.baselineCost = 61212 ∧
    table5RowR2.swapInclusiveCost - table5RowR2.baselineCost = 61212 ∧
    table5RowR3.swapCount < 6 * paperGFSPXCounts.swapCount ∧
    table5RowR3CorrectedSwaps.swapInclusiveCost = 288518 ∧
    ((1.425 : ℝ) * 2 ^ 159 <
      ((table5RowR3CorrectedSwaps.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR3CorrectedSwaps.depth : ℝ) * groverIterApprox) ∧
     ((table5RowR3CorrectedSwaps.oracleCliffordGatesSwap : ℝ) * groverIterApprox) *
        ((table5RowR3CorrectedSwaps.depth : ℝ) * groverIterApprox) < (1.435 : ℝ) * 2 ^ 159) := by
  have ⟨hlo, hhi⟩ := pi_div_four_bounds
  have hpi2_lo : (0.616850 : ℝ) < (Real.pi / 4) ^ 2 := by nlinarith
  have hpi2_hi : (Real.pi / 4) ^ 2 < (0.616851 : ℝ) := by nlinarith
  have hsw : table5RowR3.swapCount < 6 * paperGFSPXCounts.swapCount := by
    rw [paperGFSPXCounts_eq]; decide
  have hG3c : table5RowR3CorrectedSwaps.oracleCliffordGatesSwap = 325862 := by decide
  have hD3c : table5RowR3CorrectedSwaps.depth = 15279 := rfl
  refine ⟨by decide, by decide, hsw, by decide, ?_, ?_⟩
  · simp only [hG3c, hD3c, groverIterApprox]
    have : (1.425 : ℝ) * 2 ^ 31 < (325862 * 15279) * (Real.pi / 4) ^ 2 := by linarith
    calc (1.425 : ℝ) * 2 ^ 159 = ((1.425 : ℝ) * 2 ^ 31) * 2 ^ 128 := by ring
      _ < ((325862 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by gcongr
      _ = _ := by push_cast; ring
  · simp only [hG3c, hD3c, groverIterApprox]
    have : ((325862 : ℝ) * 15279) * (Real.pi / 4) ^ 2 < 1.435 * 2 ^ 31 := by linarith
    calc (((325862 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64)) *
            (((15279 : ℕ) : ℝ) * (Real.pi / 4 * 2 ^ 64))
        = ((325862 * 15279) * (Real.pi / 4) ^ 2) * 2 ^ 128 := by push_cast; ring
      _ < (1.435 * 2 ^ 31) * 2 ^ 128 := by gcongr
      _ = 1.435 * 2 ^ 159 := by ring

end Papers.arxiv_2605_27443
