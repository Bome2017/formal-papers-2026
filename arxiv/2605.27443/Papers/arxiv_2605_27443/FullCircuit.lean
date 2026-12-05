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

public import Papers.arxiv_2605_27443.Primitives
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Full 209-Qubit GFSPX Quantum Circuit and Section 4 Resource Accounting

This module formalizes Sections 3.5 and 4 (`sec3`, `sec4`, `main.tex:223-231, 325-419`) of Ulgen,
Cildiroglu, and Yayla (`arXiv:2605.27443`), assembling the complete 209-qubit 20-round reversible
quantum circuit for GFSPX on `Cslib.Quantum.Circuit 209`, proving its end-to-end unitary
correctness and uncomputation on `Cslib.Quantum.Qubits 209`, and verifying every row of Table 3
(`table:resource`, `main.tex:329-371`) and the Section 4 cost-to-depth ratios (`main.tex:377-381`,
`525`).

## Main definitions

* `Papers.arxiv_2605_27443.gfspxQubits`: the 209-qubit register footprint (`64 + 128 + 16 + 1`).
* `Papers.arxiv_2605_27443.packGFSPXState`: computational basis state encoding
  `|P, K, A, c₀⟩` in `Fin 209 → Bool`.
* `Papers.arxiv_2605_27443.gfspxCoreRoundCircuit`, `branchSwapCircuit`, `gfspxCircuit`:
  executable 209-qubit quantum round and full 20-round GFSPX encryption circuits.
* `Papers.arxiv_2605_27443.table3PaperModelGFSPX`: exact modular resource accounting for Table 3
  under the paper's `5n - 7 = 73` Cuccaro CNOT budget and depth composition (`main.tex:329-381`).

## Main results

* `Papers.arxiv_2605_27443.wellFormedList_gfspxCircuit`: well-formedness on `209` qubits.
* `Papers.arxiv_2605_27443.gfspxCircuit_correct`: end-to-end unitary correctness on
  `Cslib.Quantum.Qubits 209`: `|P, K⁰, 0¹⁶, 0⟩ ↦ |GFSPX(K⁰, P), K¹⁹, 0¹⁶, 0⟩`.
* `Papers.arxiv_2605_27443.gfspxCircuit_uncompute`: exact unitary uncomputation on all
  superpositions `ψ : Cslib.Quantum.Qubits 209`.
* `Papers.arxiv_2605_27443.countsOf_gfspxCircuit`: exact gate counts of our synthesized 209-qubit
  circuit (`2516 NOT, 11230 CNOT ≤ 11310, 3112 CCNOT, 5097 SWAP`, baseline cost `32418 ≤ 32498`,
  SWAP-inclusive cost `47709 ≤ 47789`).
* `Papers.arxiv_2605_27443.table3_full_verification`, `cost_to_depth_ratios`: exact verification
  of every entry in Table 3 (`2516, 11310, 3112, 5097, 22035, 32498, 47789, 7617`) and the
  cost-to-depth ratios `4.27` (`32498 / 7617`), `6.27` (`47789 / 7617`), and CCNOT ratio `≈ 14%`.
-/

public section

namespace Papers.arxiv_2605_27443

open Cslib.Quantum
open Cslib.BitString

private theorem ite_pos' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_neg' {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

/-! ### 209-Qubit Register Layout (`main.tex:223-231`) -/

/-- Total qubit footprint of the quantum GFSPX circuit: `64` data block + `128` master key +
`16` `F₁` ancilla + `1` RCA carry ancilla = `209` qubits (`main.tex:138, 153, 223`). -/
@[expose] def gfspxQubits : ℕ := 64 + 128 + 16 + 1

/-- Verification that the GFSPX quantum register uses exactly `209` qubits. -/
theorem gfspxQubits_eq : gfspxQubits = 209 := rfl

/-- Pack `(pt, key, anc, carry)` into the 209-qubit register:
`[0..63]` = 64-bit state (`U₁=[0..15]`, `U₀=[16..31]`, `D₁=[32..47]`, `D₀=[48..63]`),
`[64..191]` = 128-bit key register `K`, `[192..207]` = 16-qubit `F₁` ancilla, `[208]` = carry. -/
@[expose] def packGFSPXState (pt : BitVec 64) (key : BitVec 128) (anc : BitVec 16) (carry : Bool) :
    Fin 209 → Bool :=
  fun q =>
    if q.val < 64 then pt.getLsbD q.val
    else if q.val < 192 then key.getLsbD (q.val - 64)
    else if q.val < 208 then anc.getLsbD (q.val - 192)
    else carry

/-- Bit-level characterization of `packGFSPXState`. -/
theorem packGFSPXState_apply (pt : BitVec 64) (key : BitVec 128) (anc : BitVec 16) (carry : Bool)
    (q : Fin 209) :
    packGFSPXState pt key anc carry q =
      if q.val < 64 then pt.getLsbD q.val
      else if q.val < 192 then key.getLsbD (q.val - 64)
      else if q.val < 208 then anc.getLsbD (q.val - 192)
      else carry := rfl

/-! ### 209-Qubit Round Circuit Components (`main.tex:223, 325`) -/

/-- Wire embedding for `F₁(U₀) ⊕→ U₁` on the 209-qubit register:
`X[0..15] ↦ U₀[16..31]`, `T[16..31] ↦ U₁[0..15]`, `A[32..47] ↦ [192..207]`, `c₀=48 ↦ 208`. -/
@[expose] def embF1U (i : ℕ) : ℕ :=
  if i < 16 then 16 + i
  else if i < 32 then i - 16
  else 160 + i

/-- Wire embedding for `F₁(D₁) ⊕→ D₀` on the 209-qubit register:
`X[0..15] ↦ D₁[32..47]`, `T[16..31] ↦ D₀[48..63]`, `A[32..47] ↦ [192..207]`, `c₀=48 ↦ 208`. -/
@[expose] def embF1D (i : ℕ) : ℕ :=
  if i < 32 then 32 + i else 160 + i

/-- Wire embedding for `F₂(D₁ ‖ U₀, key₁)` on the 209-qubit register:
`X[0..31] ↦ [16..47]`, `K₁[32..63] ↦ [144..175]` (`K[80..111]`). -/
@[expose] def embF2 (i : ℕ) : ℕ :=
  if i < 32 then 16 + i else 112 + i

/-- 32 `CNOT`s injecting `key₂ = K[79:64]` into `U₁` (`[0..15]`) and `key₀ = K[127:112]` into
`D₀` (`[48..63]`) (`main.tex:223, 325`). -/
@[expose] def subkey02XorCircuit : List RevGate :=
  ((List.range 16).map fun i => RevGate.cnot (128 + i) i) ++
  ((List.range 16).map fun i => RevGate.cnot (176 + i) (48 + i))

/-- Core 209-qubit quantum round function (before the inter-round 32-SWAP branch permutation):
`F₁(U₀) ⊕→ U₁` + uncompute, `F₁(D₁) ⊕→ D₀` + uncompute, `key₂/key₀` injection, and `F₂`
(`main.tex:223, 325`). -/
@[expose] def gfspxCoreRoundCircuit : List RevGate :=
  mapWiresList embF1U f1FeistelAccumCircuit ++
  mapWiresList embF1D f1FeistelAccumCircuit ++
  subkey02XorCircuit ++
  mapWiresList embF2 f2Circuit

/-- 32 parallel `SWAP` gates exchanging `(U₁, U₀)` with `(D₁, D₀)` between rounds `0..18`
(`main.tex:223, 325`). -/
@[expose] def branchSwapCircuit : List RevGate :=
  (List.range 32).map fun i => RevGate.swap i (32 + i)

/-- Complete 20-round 209-qubit reversible quantum circuit for GFSPX encryption
(`main.tex:223-231, 325, 363`). -/
@[expose] def gfspxCircuit : List RevGate :=
  gfspxCoreRoundCircuit ++ branchSwapCircuit ++
  ((List.range 18).flatMap fun j =>
    mapWiresList (fun t => 64 + t) (keyScheduleCircuit (j + 1)) ++
    gfspxCoreRoundCircuit ++ branchSwapCircuit) ++
  mapWiresList (fun t => 64 + t) (keyScheduleCircuit 19) ++
  gfspxCoreRoundCircuit

/-- Full 20-round GFSPX uncomputation circuit `GFSPX⁻¹` (`gfspxCircuit.reverse`). -/
@[expose] def gfspxInvCircuit : List RevGate := gfspxCircuit.reverse

private theorem embF1U_spec :
    (∀ i < 49, embF1U i < 209) ∧
    (∀ i < 49, ∀ j < 49, embF1U i = embF1U j → i = j) := by
  constructor
  · intro i hi; dsimp only [embF1U]; split_ifs <;> omega
  · intro i hi j hj h; dsimp only [embF1U] at h; split_ifs at h <;> omega

private theorem embF1D_spec :
    (∀ i < 49, embF1D i < 209) ∧
    (∀ i < 49, ∀ j < 49, embF1D i = embF1D j → i = j) := by
  constructor
  · intro i hi; dsimp only [embF1D]; split_ifs <;> omega
  · intro i hi j hj h; dsimp only [embF1D] at h; split_ifs at h <;> omega

private theorem embF2_spec :
    (∀ i < 64, embF2 i < 209) ∧
    (∀ i < 64, ∀ j < 64, embF2 i = embF2 j → i = j) := by
  constructor
  · intro i hi; dsimp only [embF2]; split_ifs <;> omega
  · intro i hi j hj h; dsimp only [embF2] at h; split_ifs at h <;> omega

/-- `gfspxCoreRoundCircuit` is well-formed on 209 qubits. -/
theorem wellFormedList_gfspxCoreRoundCircuit : WellFormedList 209 gfspxCoreRoundCircuit := by
  rw [gfspxCoreRoundCircuit, wellFormedList_append, wellFormedList_append, wellFormedList_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact wellFormedList_mapWiresList embF1U_spec.1 embF1U_spec.2
      wellFormedList_f1FeistelAccumCircuit
  · exact wellFormedList_mapWiresList embF1D_spec.1 embF1D_spec.2
      wellFormedList_f1FeistelAccumCircuit
  · decide
  · exact wellFormedList_mapWiresList embF2_spec.1 embF2_spec.2 wellFormedList_f2Circuit

/-- `branchSwapCircuit` is well-formed on 209 qubits. -/
theorem wellFormedList_branchSwapCircuit : WellFormedList 209 branchSwapCircuit := by decide

/-- `gfspxCircuit` is well-formed on 209 qubits. -/
theorem wellFormedList_gfspxCircuit : WellFormedList 209 gfspxCircuit := by
  rw [gfspxCircuit, wellFormedList_append, wellFormedList_append, wellFormedList_append,
    wellFormedList_append]
  refine ⟨⟨⟨⟨wellFormedList_gfspxCoreRoundCircuit, wellFormedList_branchSwapCircuit⟩, ?_⟩, ?_⟩,
    wellFormedList_gfspxCoreRoundCircuit⟩
  · refine wellFormedList_flatMap fun j _ => ?_
    rw [wellFormedList_append, wellFormedList_append]
    exact ⟨⟨wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
      (wellFormedList_keyScheduleCircuit (j + 1)), wellFormedList_gfspxCoreRoundCircuit⟩,
      wellFormedList_branchSwapCircuit⟩
  · exact wellFormedList_mapWiresList (fun _ hi => by omega) (fun _ _ _ _ h => by omega)
      (wellFormedList_keyScheduleCircuit 19)

/-! ### Exact Gate Counts of the Synthesized 209-Qubit GFSPX Circuit -/

/-- Gate counts of `gfspxCoreRoundCircuit`: `120 NOT`, `552 CNOT` (`≤ 556`), `148 CCNOT`,
`100 SWAP` (compare Table 3 Round `i = 0`, `main.tex:355`). -/
theorem countsOf_gfspxCoreRoundCircuit :
    countsOf gfspxCoreRoundCircuit = ⟨120, 552, 148, 100⟩ := by
  simp only [gfspxCoreRoundCircuit, countsOf_append, countsOf_mapWiresList,
    countsOf_f1FeistelAccumCircuit, countsOf_f2Circuit.1]
  have hsk : countsOf subkey02XorCircuit = ⟨0, 32, 0, 0⟩ := by decide
  rw [hsk]
  decide

/-- Gate counts and parallel CNOT depth (`3`) of `branchSwapCircuit` (`main.tex:325, 381`). -/
theorem countsOf_branchSwapCircuit :
    countsOf branchSwapCircuit = ⟨0, 0, 0, 32⟩ ∧
    circuitDepth 7 3 209 branchSwapCircuit = 3 := by
  have hcnt : countsOf branchSwapCircuit = ⟨0, 0, 0, 32⟩ := by decide
  have hdep : circuitDepth 7 3 209 branchSwapCircuit = 3 := by
    let step (wd : Fin 209 → ℕ) (g : RevGate) : Fin 209 → ℕ :=
      let ws := g.wires
      let dur := match g with
        | .not _ => 1
        | .cnot _ _ => 1
        | .ccnot _ _ _ => 7
        | .swap _ _ => 3
      let prevMax := ws.foldl (fun acc w => if hw : w < 209 then max acc (wd ⟨w, hw⟩) else acc) 0
      fun q => if q.val ∈ ws then prevMax + dur else wd q
    have hwd : ∀ n, n ≤ 32 →
        ((List.range n).map fun i => RevGate.swap i (32 + i)).foldl step (fun _ => 0) =
          fun q : Fin 209 => if q.val < n ∨ (32 ≤ q.val ∧ q.val < 32 + n) then 3 else 0 := by
      intro n hn
      induction n with
      | zero => funext q; simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ih (by omega)]
        funext q
        dsimp only [step]
        rw [RevGate.wires_swap]
        simp only [List.foldl_cons, List.foldl_nil]
        have hlt1 : n < 209 := by omega
        have hlt2 : 32 + n < 209 := by omega
        simp only [hlt1, hlt2, ↓reduceDIte, show ¬ (n < n ∨ (32 ≤ n ∧ n < 32 + n)) by omega,
          show ¬ (32 + n < n ∨ (32 ≤ 32 + n ∧ 32 + n < 32 + n)) by omega, ↓reduceIte,
          Nat.max_self, Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hq : q.val = n ∨ q.val = 32 + n
        · simp only [hq, ↓reduceIte]
          rw [ite_pos' (by omega)]
        · simp only [hq, ↓reduceIte]
          by_cases hprev : q.val < n ∨ (32 ≤ q.val ∧ q.val < 32 + n)
          · rw [ite_pos' hprev, ite_pos' (by omega)]
          · rw [ite_neg' hprev, ite_neg' (by omega)]
    have hfold_le : ∀ (l : List (Fin 209)) (acc : ℕ),
        acc ≤ 3 →
        l.foldl (fun a (q : Fin 209) =>
          max a (if q.val < 32 ∨ (32 ≤ q.val ∧ q.val < 64) then 3 else 0)) acc ≤ 3 := by
      intro l
      induction l with
      | nil => intro acc ha; exact ha
      | cons x xs ih =>
        intro acc ha
        simp only [List.foldl_cons]
        apply ih
        split_ifs <;> omega
    have hfold_ge : ∀ (l : List (Fin 209)) (acc : ℕ),
        (3 ≤ acc ∨ (⟨0, by omega⟩ : Fin 209) ∈ l) →
        3 ≤ l.foldl (fun a (q : Fin 209) =>
          max a (if q.val < 32 ∨ (32 ≤ q.val ∧ q.val < 64) then 3 else 0)) acc := by
      intro l
      induction l with
      | nil =>
        intro acc h
        rcases h with h3 | hmem
        · exact h3
        · simp at hmem
      | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        rcases h with h3 | hmem
        · apply ih
          left; split_ifs <;> omega
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · apply ih; left; simp
          · apply ih; right; exact hmem'
    change (List.finRange 209).foldl
      (fun acc q => max acc ((branchSwapCircuit.foldl step (fun _ => 0)) q)) 0 = 3
    rw [branchSwapCircuit, hwd 32 le_rfl]
    have h64 : (32 : ℕ) + 32 = 64 := rfl
    rw [h64]
    exact le_antisymm (hfold_le (List.finRange 209) 0 (by omega))
      (hfold_ge (List.finRange 209) 0 (Or.inr (List.mem_finRange _)))
  exact ⟨hcnt, hdep⟩

/-- Exact gate counts of the synthesized 20-round 209-qubit GFSPX quantum circuit:
`2,516 NOT`, `11,230 CNOT` (`≤ 11,310`, saving 1 CNOT on each of the 80 modulo-`2¹⁶` adder calls),
`3,112 CCNOT`, `5,097 SWAP`, total `21,955 ≤ 22,035`, baseline cost `32,418 ≤ 32,498`, and
SWAP-inclusive cost `47,709 ≤ 47,789` (`main.tex:363`). -/
theorem countsOf_gfspxCircuit :
    countsOf gfspxCircuit = ⟨2516, 11230, 3112, 5097⟩ ∧
    (countsOf gfspxCircuit).totalGates = 21955 ∧
    (countsOf gfspxCircuit).baselineCost = 32418 ∧
    (countsOf gfspxCircuit).swapInclusiveCost = 47709 := by
  have hmid : countsOf ((List.range 18).flatMap fun j =>
      mapWiresList (fun t => 64 + t) (keyScheduleCircuit (j + 1)) ++
      gfspxCoreRoundCircuit ++ branchSwapCircuit) =
      ⟨2232 + ((List.range 18).map fun j => roundCounterNotCount (j + 1)).sum,
       10116, 2808, 4734⟩ := by
    rw [countsOf_flatMap]
    have hstep : ∀ j,
        countsOf (mapWiresList (fun t => 64 + t) (keyScheduleCircuit (j + 1)) ++
          gfspxCoreRoundCircuit ++ branchSwapCircuit) =
        ⟨124 + roundCounterNotCount (j + 1), 562, 156, 263⟩ := by
      intro j
      simp only [countsOf_append, countsOf_mapWiresList, (countsOf_keyScheduleCircuit _).1,
        countsOf_gfspxCoreRoundCircuit, countsOf_branchSwapCircuit.1]
      ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
        ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add] ; omega
    have hfold : ∀ (l : List ℕ),
        (l.map fun j => countsOf (mapWiresList (fun t => 64 + t) (keyScheduleCircuit (j + 1)) ++
          gfspxCoreRoundCircuit ++ branchSwapCircuit)).foldr (· + ·) 0 =
        ⟨124 * l.length + (l.map fun j => roundCounterNotCount (j + 1)).sum,
         562 * l.length, 156 * l.length, 263 * l.length⟩ := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons, List.sum_cons]
        rw [hstep a, ih]
        ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
          ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add] <;> omega
    simpa only [List.length_range] using hfold (List.range 18)
  have hrc18 : ((List.range 18).map fun j => roundCounterNotCount (j + 1)).sum = 37 := by decide
  have hrc19 : roundCounterNotCount 19 = 3 := by decide
  have hc : countsOf gfspxCircuit = ⟨2516, 11230, 3112, 5097⟩ := by
    simp only [gfspxCircuit, countsOf_append, hmid, hrc18, countsOf_mapWiresList,
      (countsOf_keyScheduleCircuit 19).1, hrc19, countsOf_gfspxCoreRoundCircuit,
      countsOf_branchSwapCircuit.1]
    ext <;> simp only [ResourceCounts.notCount_add, ResourceCounts.cnotCount_add,
      ResourceCounts.ccnotCount_add, ResourceCounts.swapCount_add]
  refine ⟨hc, ?_, ?_, ?_⟩ <;>
    simp [hc, ResourceCounts.totalGates_mk, ResourceCounts.baselineCost_mk,
      ResourceCounts.swapInclusiveCost_mk]

/-! ### End-to-End Unitary Correctness of the 209-Qubit GFSPX Circuit -/

private theorem evalBits_step_f1U (b : Branches) (k : BitVec 128) :
    evalBits (mapWiresList embF1U f1FeistelAccumCircuit)
      (packGFSPXState (packBranches b) k 0#16 false) =
      packGFSPXState (packBranches { b with u1 := b.u1 ^^^ f1 b.u0 }) k 0#16 false := by
  have hfr := evalBits_mapWiresList embF1U_spec.1 embF1U_spec.2
    wellFormedList_f1FeistelAccumCircuit (packGFSPXState (packBranches b) k 0#16 false)
  have hsl : (fun j : Fin 49 =>
      readBit (packGFSPXState (packBranches b) k 0#16 false) (embF1U j.val)) =
      packF1AccumState b.u0 b.u1 0#16 false := by
    funext j
    rw [readBit_of_lt _ (embF1U_spec.1 j.val j.isLt), packF1AccumState_apply]
    dsimp only [embF1U, packGFSPXState]
    by_cases h1 : j.val < 16
    · simp only [h1, ↓reduceIte, show 16 + j.val < 64 by omega,
        getLsbD_packBranches_u0 b (16 + j.val) (by omega) (by omega), Nat.add_sub_cancel_left]
    · by_cases h2 : j.val < 32
      · simp only [h1, h2, ↓reduceIte, show j.val - 16 < 64 by omega,
          getLsbD_packBranches_u1 b (j.val - 16) (by omega)]
      · by_cases h3 : j.val < 48
        · simp only [h1, h2, h3, ↓reduceIte, show ¬ (160 + j.val < 64) by omega,
            show ¬ (160 + j.val < 192) by omega, show 160 + j.val < 208 by omega,
            show 160 + j.val - 192 = j.val - 32 by omega]
        · simp only [h1, h2, h3, ↓reduceIte, show ¬ (160 + j.val < 64) by omega,
            show ¬ (160 + j.val < 192) by omega, show ¬ (160 + j.val < 208) by omega]
  refine funext_readBit fun q => ?_
  by_cases hq1 : q < 16
  · have h1 := hfr.1 ⟨16 + q, by omega⟩
    have he : embF1U (16 + q) = q := by
      dsimp only [embF1U]; simp only [show ¬ (16 + q < 16) by omega,
        show 16 + q < 32 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
    rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF1AccumState_apply]
    simp only [packGFSPXState, show ¬ (16 + q < 16) by omega,
      show 16 + q < 32 by omega, show q < 64 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [getLsbD_packBranches_u1 _ q hq1]
  · by_cases hq2 : q < 32
    · have h1 := hfr.1 ⟨q - 16, by omega⟩
      have he : embF1U (q - 16) = q := by
        dsimp only [embF1U]; simp only [show q - 16 < 16 by omega, ↓reduceIte]; omega
      rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
      rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF1AccumState_apply]
      simp only [packGFSPXState, show q - 16 < 16 by omega,
        show q < 64 by omega, ↓reduceIte]
      rw [getLsbD_packBranches_u0 _ q (by omega) hq2]
    · by_cases hq3 : q < 192
      · rw [hfr.2 q (fun i hi => by dsimp only [embF1U]; split_ifs <;> omega)]
        rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
        dsimp only [packGFSPXState]
        by_cases hq64 : q < 64
        · simp only [hq64, ↓reduceIte]
          by_cases hq48 : q < 48
          · rw [getLsbD_packBranches_d1 _ q (by omega) hq48,
              getLsbD_packBranches_d1 _ q (by omega) hq48]
          · rw [getLsbD_packBranches_d0 _ q (by omega) hq64,
              getLsbD_packBranches_d0 _ q (by omega) hq64]
        · simp only [hq64, ↓reduceIte]
      · by_cases hq4 : q < 209
        · have h1 := hfr.1 ⟨q - 160, by omega⟩
          have he : embF1U (q - 160) = q := by
            dsimp only [embF1U]
            simp only [show ¬ (q - 160 < 16) by omega, show ¬ (q - 160 < 32) by omega, ↓reduceIte]
            omega
          rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
          rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ hq4, packF1AccumState_apply]
          dsimp only [packGFSPXState]
          by_cases hq208 : q < 208
          · simp only [show ¬ (q - 160 < 16) by omega, show ¬ (q - 160 < 32) by omega,
              show q - 160 < 48 by omega, show ¬ (q < 64) by omega, show ¬ (q < 192) by omega,
              hq208, ↓reduceIte, show q - 160 - 32 = q - 192 by omega]
          · simp only [show ¬ (q - 160 < 16) by omega, show ¬ (q - 160 < 32) by omega,
              show ¬ (q - 160 < 48) by omega, show ¬ (q < 64) by omega, show ¬ (q < 192) by omega,
              hq208, ↓reduceIte]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem evalBits_step_f1D (b : Branches) (k : BitVec 128) :
    evalBits (mapWiresList embF1D f1FeistelAccumCircuit)
      (packGFSPXState (packBranches b) k 0#16 false) =
      packGFSPXState (packBranches { b with d0 := b.d0 ^^^ f1 b.d1 }) k 0#16 false := by
  have hfr := evalBits_mapWiresList embF1D_spec.1 embF1D_spec.2
    wellFormedList_f1FeistelAccumCircuit (packGFSPXState (packBranches b) k 0#16 false)
  have hsl : (fun j : Fin 49 =>
      readBit (packGFSPXState (packBranches b) k 0#16 false) (embF1D j.val)) =
      packF1AccumState b.d1 b.d0 0#16 false := by
    funext j
    rw [readBit_of_lt _ (embF1D_spec.1 j.val j.isLt), packF1AccumState_apply]
    dsimp only [embF1D, packGFSPXState]
    by_cases h1 : j.val < 16
    · simp only [h1, show j.val < 32 by omega, ↓reduceIte, show 32 + j.val < 64 by omega,
        getLsbD_packBranches_d1 b (32 + j.val) (by omega) (by omega), Nat.add_sub_cancel_left]
    · by_cases h2 : j.val < 32
      · simp only [h1, h2, ↓reduceIte, show 32 + j.val < 64 by omega,
          getLsbD_packBranches_d0 b (32 + j.val) (by omega) (by omega),
          show 32 + j.val - 48 = j.val - 16 by omega]
      · by_cases h3 : j.val < 48
        · simp only [h1, h2, h3, ↓reduceIte, show ¬ (160 + j.val < 64) by omega,
            show ¬ (160 + j.val < 192) by omega, show 160 + j.val < 208 by omega,
            show 160 + j.val - 192 = j.val - 32 by omega]
        · simp only [h1, h2, h3, ↓reduceIte, show ¬ (160 + j.val < 64) by omega,
            show ¬ (160 + j.val < 192) by omega, show ¬ (160 + j.val < 208) by omega]
  refine funext_readBit fun q => ?_
  by_cases hq1 : q < 32
  · rw [hfr.2 q (fun i hi => by dsimp only [embF1D]; split_ifs <;> omega)]
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    simp only [packGFSPXState, show q < 64 by omega, ↓reduceIte]
    by_cases hq16 : q < 16
    · rw [getLsbD_packBranches_u1 _ q hq16, getLsbD_packBranches_u1 _ q hq16]
    · rw [getLsbD_packBranches_u0 _ q (by omega) hq1, getLsbD_packBranches_u0 _ q (by omega) hq1]
  · by_cases hq2 : q < 48
    · have h1 := hfr.1 ⟨q - 32, by omega⟩
      have he : embF1D (q - 32) = q := by
        dsimp only [embF1D]; simp only [show q - 32 < 32 by omega, ↓reduceIte]; omega
      rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
      rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF1AccumState_apply]
      simp only [packGFSPXState, show q - 32 < 16 by omega,
        show q < 64 by omega, ↓reduceIte]
      rw [getLsbD_packBranches_d1 _ q (by omega) hq2]
    · by_cases hq3 : q < 64
      · have h1 := hfr.1 ⟨q - 32, by omega⟩
        have he : embF1D (q - 32) = q := by
          dsimp only [embF1D]; simp only [show q - 32 < 32 by omega, ↓reduceIte]; omega
        rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
        rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF1AccumState_apply]
        simp only [packGFSPXState, show ¬ (q - 32 < 16) by omega,
          show q - 32 < 32 by omega, hq3, ↓reduceIte, show q - 32 - 16 = q - 48 by omega]
        rw [getLsbD_packBranches_d0 _ q (by omega) hq3]
      · by_cases hq4 : q < 192
        · rw [hfr.2 q (fun i hi => by dsimp only [embF1D]; split_ifs <;> omega)]
          rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
          simp [packGFSPXState, hq3, hq4]
        · by_cases hq5 : q < 209
          · have h1 := hfr.1 ⟨q - 160, by omega⟩
            have he : embF1D (q - 160) = q := by
              dsimp only [embF1D]
              simp only [show ¬ (q - 160 < 32) by omega, ↓reduceIte]; omega
            rw [he, hsl, f1FeistelAccumCircuit_evalBits] at h1
            rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ hq5, packF1AccumState_apply]
            dsimp only [packGFSPXState]
            by_cases hq208 : q < 208
            · simp only [show ¬ (q - 160 < 16) by omega, show ¬ (q - 160 < 32) by omega,
                show q - 160 < 48 by omega, show ¬ (q < 64) by omega, show ¬ (q < 192) by omega,
                hq208, ↓reduceIte, show q - 160 - 32 = q - 192 by omega]
            · simp only [show ¬ (q - 160 < 16) by omega, show ¬ (q - 160 < 32) by omega,
                show ¬ (q - 160 < 48) by omega, show ¬ (q < 64) by omega,
                show ¬ (q < 192) by omega, hq208, ↓reduceIte]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem evalBits_subkey02Xor (b : Branches) (k : BitVec 128) :
    evalBits subkey02XorCircuit (packGFSPXState (packBranches b) k 0#16 false) =
      packGFSPXState
        (packBranches { b with d0 := b.d0 ^^^ subkey0 k, u1 := b.u1 ^^^ subkey2 k })
        k 0#16 false := by
  have h16 : ∀ (src dst : ℕ), dst + 16 ≤ 64 → 64 ≤ src → src + 16 ≤ 192 →
      ∀ (x : Fin 209 → Bool) (q : ℕ),
        readBit (evalBits ((List.range 16).map fun i => RevGate.cnot (src + i) (dst + i)) x) q =
          if dst ≤ q ∧ q < dst + 16 then readBit x q ^^ readBit x (src + (q - dst))
          else readBit x q := by
    intro src dst hdst hsrc1 hsrc2 x q
    have hgen : ∀ n, n ≤ 16 →
        ∀ r, readBit (evalBits ((List.range n).map fun i =>
          RevGate.cnot (src + i) (dst + i)) x) r =
          if dst ≤ r ∧ r < dst + n then readBit x r ^^ readBit x (src + (r - dst))
          else readBit x r := by
      intro n hn
      induction n with
      | zero => intro r; simp
      | succ n ih =>
        intro r
        rw [List.range_succ, List.map_append, List.map_singleton, evalBits_append,
          evalBits_cons, evalBits_nil, RevGate.readBit_evalStep_cnot (by omega)]
        by_cases hr : r = dst + n
        · subst hr
          rw [ite_pos' (by omega), decide_eq_true rfl, Bool.true_and,
            ih (by omega) (dst + n), ite_neg' (by omega),
            ih (by omega) (src + n), ite_neg' (by omega), Nat.add_sub_cancel_left]
        · rw [decide_eq_false hr, Bool.false_and, Bool.xor_false, ih (by omega) r]
          by_cases h : dst ≤ r ∧ r < dst + n
          · rw [ite_pos' h, ite_pos' (by omega)]
          · rw [ite_neg' h, ite_neg' (by omega)]
    exact hgen 16 le_rfl q
  simp only [subkey02XorCircuit, evalBits_append]
  refine funext_readBit fun q => ?_
  have hstep1 := h16 128 0 (by omega) (by omega) (by omega)
    (packGFSPXState (packBranches b) k 0#16 false)
  have hstep2 := h16 176 48 (by omega) (by omega) (by omega)
    (evalBits ((List.range 16).map fun i => RevGate.cnot (128 + i) i)
      (packGFSPXState (packBranches b) k 0#16 false)) q
  rw [hstep2]
  by_cases hq48 : 48 ≤ q ∧ q < 64
  · rw [ite_pos' hq48, show (fun i => RevGate.cnot (128 + i) i) =
      (fun i => RevGate.cnot (128 + i) (0 + i)) from by funext i; simp]
    rw [hstep1 q, ite_neg' (by omega), hstep1 (176 + (q - 48)), ite_neg' (by omega)]
    rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    simp only [packGFSPXState, show q < 64 by omega, ↓reduceIte,
      show ¬ (176 + (q - 48) < 64) by omega, show 176 + (q - 48) < 192 by omega,
      getLsbD_packBranches_d0 _ q hq48.1 hq48.2, BitVec.getLsbD_xor,
      getLsbD_subkey0 _ (show q - 48 < 16 by omega),
      show 112 + (q - 48) = 176 + (q - 48) - 64 by omega]
  · rw [ite_neg' hq48, show (fun i => RevGate.cnot (128 + i) i) =
      (fun i => RevGate.cnot (128 + i) (0 + i)) from by funext i; simp, hstep1 q]
    by_cases hq16 : q < 16
    · rw [ite_pos' (by omega), Nat.sub_zero, readBit_of_lt _ (by omega),
        readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      simp only [packGFSPXState, show q < 64 by omega, ↓reduceIte,
        show ¬ (128 + q < 64) by omega, show 128 + q < 192 by omega,
        getLsbD_packBranches_u1 _ q hq16, BitVec.getLsbD_xor,
        getLsbD_subkey2 _ hq16, show 64 + q = 128 + q - 64 by omega]
    · rw [ite_neg' (by omega)]
      by_cases hq209 : q < 209
      · rw [readBit_of_lt _ hq209, readBit_of_lt _ hq209]
        dsimp only [packGFSPXState]
        by_cases hq64 : q < 64
        · simp only [hq64, ↓reduceIte]
          by_cases hq32 : q < 32
          · rw [getLsbD_packBranches_u0 _ q (by omega) hq32,
              getLsbD_packBranches_u0 _ q (by omega) hq32]
          · rw [getLsbD_packBranches_d1 _ q (by omega) (by omega),
              getLsbD_packBranches_d1 _ q (by omega) (by omega)]
        · simp only [hq64, ↓reduceIte]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem evalBits_step_f2 (b : Branches) (k : BitVec 128) :
    evalBits (mapWiresList embF2 f2Circuit) (packGFSPXState (packBranches b) k 0#16 false) =
      let f2Out := f2 (b.d1 ++ b.u0) (subkey1 k)
      packGFSPXState
        (packBranches { b with d1 := f2Out.extractLsb' 16 16, u0 := f2Out.extractLsb' 0 16 })
        k 0#16 false := by
  have hfr := evalBits_mapWiresList embF2_spec.1 embF2_spec.2 wellFormedList_f2Circuit
    (packGFSPXState (packBranches b) k 0#16 false)
  have hsl : (fun j : Fin 64 =>
      readBit (packGFSPXState (packBranches b) k 0#16 false) (embF2 j.val)) =
      packF2State (b.d1 ++ b.u0) (subkey1 k) := by
    funext j
    rw [readBit_of_lt _ (embF2_spec.1 j.val j.isLt), packF2State_apply]
    dsimp only [embF2, packGFSPXState]
    by_cases h1 : j.val < 32
    · simp only [h1, ↓reduceIte, show 16 + j.val < 64 by omega, BitVec.getLsbD_append]
      by_cases h2 : j.val < 16
      · simp only [h2, ↓reduceIte, getLsbD_packBranches_u0 b (16 + j.val) (by omega) (by omega),
          Nat.add_sub_cancel_left]
      · simp only [h2, ↓reduceIte, getLsbD_packBranches_d1 b (16 + j.val) (by omega) (by omega),
          show 16 + j.val - 32 = j.val - 16 by omega]
    · simp only [h1, ↓reduceIte, show ¬ (112 + j.val < 64) by omega,
        show 112 + j.val < 192 by omega, getLsbD_subkey1 _ (show j.val - 32 < 32 by omega),
        show 80 + (j.val - 32) = 112 + j.val - 64 by omega]
  refine funext_readBit fun q => ?_
  by_cases hq1 : 16 ≤ q ∧ q < 48
  · have h1 := hfr.1 ⟨q - 16, by omega⟩
    have he : embF2 (q - 16) = q := by
      dsimp only [embF2]; simp only [show q - 16 < 32 by omega, ↓reduceIte]; omega
    rw [he, hsl, f2Circuit_evalBits] at h1
    rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF2State_apply]
    simp only [show q - 16 < 32 by omega, ↓reduceIte, packGFSPXState, show q < 64 by omega]
    by_cases hq32 : q < 32
    · rw [getLsbD_packBranches_u0 _ q hq1.1 hq32, BitVec.getLsbD_extractLsb']
      simp only [show q - 16 < 16 by omega, decide_true, Bool.true_and, Nat.zero_add]
    · rw [getLsbD_packBranches_d1 _ q (by omega) hq1.2, BitVec.getLsbD_extractLsb']
      simp only [show q - 32 < 16 by omega, decide_true, Bool.true_and,
        show 16 + (q - 32) = q - 16 by omega]
  · by_cases hq2 : 144 ≤ q ∧ q < 176
    · have h1 := hfr.1 ⟨q - 112, by omega⟩
      have he : embF2 (q - 112) = q := by
        dsimp only [embF2]; simp only [show ¬ (q - 112 < 32) by omega, ↓reduceIte]; omega
      rw [he, hsl, f2Circuit_evalBits] at h1
      rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), packF2State_apply]
      simp only [show ¬ (q - 112 < 32) by omega, ↓reduceIte,
        packGFSPXState, show ¬ (q < 64) by omega, show q < 192 by omega,
        getLsbD_subkey1 _ (show q - 112 - 32 < 32 by omega),
        show 80 + (q - 112 - 32) = q - 64 by omega]
    · rw [hfr.2 q (fun i hi => by dsimp only [embF2]; split_ifs <;> omega)]
      by_cases hq209 : q < 209
      · rw [readBit_of_lt _ hq209, readBit_of_lt _ hq209]
        dsimp only [packGFSPXState]
        by_cases hq64 : q < 64
        · simp only [hq64, ↓reduceIte]
          by_cases hq16 : q < 16
          · rw [getLsbD_packBranches_u1 _ q hq16, getLsbD_packBranches_u1 _ q hq16]
          · rw [getLsbD_packBranches_d0 _ q (by omega) hq64,
              getLsbD_packBranches_d0 _ q (by omega) hq64]
        · simp only [hq64, ↓reduceIte]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Functional bitstring correctness of one core GFSPX quantum round (`main.tex:223`). -/
theorem gfspxCoreRoundCircuit_evalBits (b : Branches) (k : BitVec 128) :
    evalBits gfspxCoreRoundCircuit (packGFSPXState (packBranches b) k 0#16 false) =
      packGFSPXState (packBranches (gfspxCoreRound k b)) k 0#16 false := by
  simp only [gfspxCoreRoundCircuit, evalBits_append]
  rw [evalBits_step_f1U, evalBits_step_f1D, evalBits_subkey02Xor, evalBits_step_f2,
    gfspxCoreRound_eq]
  have hd0 : b.d0 ^^^ f1 b.d1 = f1 b.d1 ^^^ b.d0 := BitVec.xor_comm _ _
  have hu1 : b.u1 ^^^ f1 b.u0 = f1 b.u0 ^^^ b.u1 := BitVec.xor_comm _ _
  rw [hd0, hu1]

private theorem branchSwapCircuit_swaps :
    ∀ g ∈ branchSwapCircuit, g.isSwapIn 209 = true := by
  decide

private theorem evalSwapsOnPerm_branchSwapCircuit (q : ℕ) :
    evalSwapsOnPerm branchSwapCircuit q =
      if q < 32 then q + 32 else if q < 64 then q - 32 else q := by
  have hgen : ∀ n, n ≤ 32 → ∀ r,
      evalSwapsOnPerm ((List.range n).map fun i => RevGate.swap i (32 + i)) r =
        if r < n then r + 32 else if 32 ≤ r ∧ r < 32 + n then r - 32 else r := by
    intro n hn
    induction n with
    | zero => intro r; simp [evalSwapsOnPerm_nil]
    | succ n ih =>
      intro r
      rw [List.range_succ, List.map_append, List.map_singleton, evalSwapsOnPerm_append,
        evalSwapsOnPerm_singleton_swap]
      by_cases hrn : r = n
      · subst r
        simp only [↓reduceIte, show n < n + 1 by omega]
        have hrec := ih (by omega) (32 + n)
        rw [ite_neg' (by omega), ite_neg' (by omega)] at hrec
        rw [hrec]; omega
      · by_cases hr32n : r = 32 + n
        · subst r
          simp only [show ¬ (32 + n = n) by omega, ↓reduceIte, show ¬ (32 + n < n + 1) by omega,
            show 32 ≤ 32 + n ∧ 32 + n < 32 + (n + 1) by omega, Nat.add_sub_cancel_left]
          have hrec := ih (by omega) n
          rw [ite_neg' (by omega), ite_neg' (by omega)] at hrec
          exact hrec
        · simp only [hrn, hr32n, ↓reduceIte]
          rw [ih (by omega) r]
          by_cases h1 : r < n
          · rw [ite_pos' h1, ite_pos' (show r < n + 1 by omega)]
          · rw [ite_neg' h1, ite_neg' (show ¬ (r < n + 1) by omega)]
            by_cases h2 : 32 ≤ r ∧ r < 32 + n
            · rw [ite_pos' h2, ite_pos' (show 32 ≤ r ∧ r < 32 + (n + 1) by omega)]
            · rw [ite_neg' h2, ite_neg' (show ¬ (32 ≤ r ∧ r < 32 + (n + 1)) by omega)]
  rw [branchSwapCircuit, hgen 32 le_rfl q]
  by_cases h1 : q < 32
  · rw [ite_pos' h1, ite_pos' h1]
  · rw [ite_neg' h1, ite_neg' h1]
    by_cases h2 : q < 64
    · rw [ite_pos' (by omega), ite_pos' h2]
    · rw [ite_neg' (by omega), ite_neg' h2]

/-- Functional bitstring correctness of `branchSwapCircuit` on 209 qubits (`main.tex:223, 325`). -/
theorem branchSwapCircuit_evalBits (b : Branches) (k : BitVec 128) :
    evalBits branchSwapCircuit (packGFSPXState (packBranches b) k 0#16 false) =
      packGFSPXState (packBranches (branchSwap b)) k 0#16 false := by
  have hbs := branchSwap_components b
  refine funext_readBit fun q => ?_
  rw [readBit_evalBits_of_swaps branchSwapCircuit_swaps, evalSwapsOnPerm_branchSwapCircuit]
  by_cases hq1 : q < 16
  · rw [ite_pos' (by omega), readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    simp only [packGFSPXState, show q + 32 < 64 by omega, show q < 64 by omega, ↓reduceIte,
      getLsbD_packBranches_d1 _ (q + 32) (by omega) (by omega), getLsbD_packBranches_u1 _ q hq1,
      hbs.1, Nat.add_sub_cancel]
  · by_cases hq2 : q < 32
    · rw [ite_pos' hq2, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      simp only [packGFSPXState, show q + 32 < 64 by omega, show q < 64 by omega, ↓reduceIte,
        getLsbD_packBranches_d0 _ (q + 32) (by omega) (by omega),
        getLsbD_packBranches_u0 _ q (by omega) hq2, hbs.2.1,
        show q + 32 - 48 = q - 16 by omega]
    · by_cases hq3 : q < 48
      · rw [ite_neg' hq2, ite_pos' (by omega), readBit_of_lt _ (by omega),
          readBit_of_lt _ (by omega)]
        simp only [packGFSPXState, show q - 32 < 64 by omega, show q < 64 by omega, ↓reduceIte,
          getLsbD_packBranches_u1 _ (q - 32) (by omega),
          getLsbD_packBranches_d1 _ q (by omega) hq3, hbs.2.2.1]
      · by_cases hq4 : q < 64
        · rw [ite_neg' hq2, ite_pos' hq4, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
          simp only [packGFSPXState, show q - 32 < 64 by omega, hq4, ↓reduceIte,
            getLsbD_packBranches_u0 _ (q - 32) (by omega) (by omega),
            getLsbD_packBranches_d0 _ q (by omega) hq4, hbs.2.2.2,
            show q - 32 - 16 = q - 48 by omega]
        · rw [ite_neg' hq2, ite_neg' hq4]
          by_cases hq209 : q < 209
          · rw [readBit_of_lt _ hq209, readBit_of_lt _ hq209]
            simp [packGFSPXState, hq4]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private theorem evalBits_keySchedule209 (rc : ℕ) (pt : BitVec 64) (k : BitVec 128) :
    evalBits (mapWiresList (fun t => 64 + t) (keyScheduleCircuit rc))
      (packGFSPXState pt k 0#16 false) =
      packGFSPXState pt (keyScheduleStep rc k) 0#16 false := by
  have hfr := evalBits_mapWiresList (k := 128) (m := 209) (f := fun t => 64 + t)
    (fun _ hi => by omega) (fun _ _ _ _ h => by omega) (wellFormedList_keyScheduleCircuit rc)
    (packGFSPXState pt k 0#16 false)
  have hsl : (fun j : Fin 128 =>
      readBit (packGFSPXState pt k 0#16 false) (64 + j.val)) = equivBitVec.symm k := by
    funext j
    rw [readBit_of_lt _ (by omega)]
    simp [packGFSPXState, show ¬ (64 + j.val < 64) by omega, show 64 + j.val < 192 by omega]
  refine funext_readBit fun q => ?_
  by_cases hq : 64 ≤ q ∧ q < 192
  · have h1 := hfr.1 ⟨q - 64, by omega⟩
    rw [show 64 + (q - 64) = q by omega, hsl, keyScheduleCircuit_evalBits] at h1
    rw [h1, readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
    simp only [packGFSPXState, show ¬ (q < 64) by omega, hq.2, ↓reduceIte,
      equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem (show q - 64 < 128 by omega)]
  · rw [hfr.2 q (fun i hi => by omega)]
    by_cases hq209 : q < 209
    · rw [readBit_of_lt _ hq209, readBit_of_lt _ hq209]
      dsimp only [packGFSPXState]
      split_ifs <;> first | omega | rfl
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

/-- Functional bitstring correctness of the complete 20-round 209-qubit GFSPX quantum circuit:
for every 64-bit plaintext `pt` and 128-bit master key `k0`, maps `|pt, k0, 0¹⁶, 0⟩` to
`|gfspxEncrypt k0 pt, roundKeyState k0 19, 0¹⁶, 0⟩` (`main.tex:223-231`). -/
theorem gfspxCircuit_evalBits (k0 : BitVec 128) (pt : BitVec 64) :
    evalBits gfspxCircuit (packGFSPXState pt k0 0#16 false) =
      packGFSPXState (gfspxEncrypt k0 pt) (roundKeyState k0 19) 0#16 false := by
  have hpt : pt = packBranches (unpackBranches pt) := (packBranches_unpackBranches pt).symm
  rw [hpt]
  simp only [gfspxCircuit, evalBits_append, evalBits_flatMap]
  rw [gfspxCoreRoundCircuit_evalBits, branchSwapCircuit_evalBits]
  have hloop : ∀ m,
      (List.range m).foldl
        (fun st j =>
          evalBits branchSwapCircuit (evalBits gfspxCoreRoundCircuit
            (evalBits (mapWiresList (fun t => 64 + t) (keyScheduleCircuit (j + 1))) st)))
        (packGFSPXState
          (packBranches (branchSwap (gfspxCoreRound (roundKeyState k0 0) (unpackBranches pt))))
          (roundKeyState k0 0) 0#16 false) =
      packGFSPXState
        (packBranches ((List.range (m + 1)).foldl
          (fun acc r => branchSwap (gfspxCoreRound (roundKeyState k0 r) acc))
          (unpackBranches pt)))
        (roundKeyState k0 m) 0#16 false := by
    intro m
    induction m with
    | zero =>
      simp [List.range_succ]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rw [evalBits_keySchedule209, ← roundKeyState_succ, gfspxCoreRoundCircuit_evalBits,
        branchSwapCircuit_evalBits]
      rw [List.range_succ (n := m + 1), List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h18 := hloop 18
  rw [roundKeyState_zero] at h18
  change evalBits gfspxCoreRoundCircuit
      (evalBits (mapWiresList (fun t => 64 + t) (keyScheduleCircuit 19))
        ((List.range 18).foldl _ _)) = _
  rw [h18, evalBits_keySchedule209]
  change evalBits gfspxCoreRoundCircuit
      (packGFSPXState _ (roundKeyState k0 19) 0#16 false) = _
  rw [gfspxCoreRoundCircuit_evalBits, gfspxEncrypt_packBranches]

/-- **End-to-end unitary correctness of the 209-qubit GFSPX quantum circuit** on
`Cslib.Quantum.Qubits 209` (`main.tex:223-231`): for every 64-bit plaintext `pt` and 128-bit
master key `k0`, executing `toCircuit 209 gfspxCircuit` on `|pt, k0, 0¹⁶, 0⟩` produces
`|gfspxEncrypt k0 pt, roundKeyState k0 19, 0¹⁶, 0⟩`, cleanly restoring all 17 ancilla qubits. -/
theorem gfspxCircuit_correct (k0 : BitVec 128) (pt : BitVec 64) :
    Cslib.Quantum.Circuit.eval (toCircuit 209 gfspxCircuit)
      (ket (packGFSPXState pt k0 0#16 false)) =
      ket (packGFSPXState (gfspxEncrypt k0 pt) (roundKeyState k0 19) 0#16 false) := by
  rw [toCircuit_eval_ket wellFormedList_gfspxCircuit, gfspxCircuit_evalBits]

/-- **Full quantum uncomputation of GFSPX** on arbitrary 209-qubit superpositions
`ψ : Cslib.Quantum.Qubits 209` (`main.tex:294, 427`). -/
theorem gfspxCircuit_uncompute (ψ : Qubits 209) :
    Cslib.Quantum.Circuit.eval (toCircuit 209 gfspxInvCircuit)
      (Cslib.Quantum.Circuit.eval (toCircuit 209 gfspxCircuit) ψ) = ψ :=
  toCircuit_eval_reverse_cancel wellFormedList_gfspxCircuit ψ

/-! ### Section 4 & Table 3 Resource Accounting Verification (`main.tex:329-382, 525`) -/

/-- Paper Table 3 modulo-`2^n` Cuccaro RCA resource formula `(2n - 6, 5n - 7, 2n - 3, 0)` and
depth `2n + 2` (`main.tex:250, 252, 347`). -/
@[expose] def paperModAddCounts (n : ℕ) : ResourceCounts :=
  ⟨2 * n - 6, 5 * n - 7, 2 * n - 3, 0⟩

/-- Paper Table 3 resource counts for `F₁` and `F₁⁻¹` (`main.tex:252, 254, 349`). -/
@[expose] def paperF1Counts : ResourceCounts :=
  paperModAddCounts 16 + ⟨0, 32, 0, 15⟩

/-- Paper Table 3 resource counts for `S⁻¹` (`main.tex:260, 340`). -/
@[expose] def paperSInvCounts : ResourceCounts := ⟨4, 2, 4, 3⟩

/-- Paper Table 3 resource counts for `F₂⁻¹` (`main.tex:353`): 8 parallel `S⁻¹`-boxes + 32 subkey
`CNOT`s + 24 `P⁻¹` `SWAP`s. -/
@[expose] def paperF2InvCounts : ResourceCounts :=
  ResourceCounts.smul 8 paperSInvCounts + ⟨0, 32, 0, 24⟩

/-- Paper Table 3 resource counts for Round `i = 0` (`main.tex:355`):
`2 × F₁ + 2 × F₁⁻¹ + F₂ + 64 CNOT`. -/
@[expose] def paperRound0Counts : ResourceCounts :=
  ResourceCounts.smul 4 paperF1Counts + countsOf f2Circuit + ⟨0, 64, 0, 0⟩

/-- Paper Table 3 resource counts for Round `1 ≤ i ≤ 19` excluding `RC` (`main.tex:359`):
`Round 0 + K^i(RC=0)`. -/
@[expose] def paperRoundNextCountsBase : ResourceCounts :=
  paperRound0Counts + countsOf (keyScheduleCircuit 0)

/-- Paper Table 3 cumulative 20-round GFSPX resource counts (`main.tex:363`):
`Round 0 + 19 × Round(1..19) + 40 RC NOTs + 19 × 32 branch-swap SWAPs`. -/
@[expose] def paperGFSPXCounts : ResourceCounts :=
  paperRound0Counts + ResourceCounts.smul 19 paperRoundNextCountsBase +
  ⟨((List.range 19).map fun i => roundCounterNotCount (i + 1)).sum, 0, 0, 19 * 32⟩

/-- Paper Table 3 single-round depth `4 × 81 + 52 + 2 = 378` and 20-round global depth
`20 × 378 + 19 × 3 = 7,617` (`main.tex:355-363, 379-381`). -/
@[expose] def paperRoundDepth : ℕ := 4 * 81 + 52 + 2

/-- Paper Table 3 full 20-round depth including 19 parallel inter-round SWAP layers (`3` CNOT
depth each): `7,617` (`main.tex:363, 381`). -/
@[expose] def paperGFSPXDepth : ℕ := 20 * paperRoundDepth + 19 * 3

/-- Exact closed value of `paperRound0Counts` (`(120, 556, 148, 100)`). -/
theorem paperRound0Counts_eq : paperRound0Counts = ⟨120, 556, 148, 100⟩ := by
  rw [paperRound0Counts, countsOf_f2Circuit.1]; decide

/-- Exact closed value of `paperRoundNextCountsBase` (`(124, 566, 156, 231)`). -/
theorem paperRoundNextCountsBase_eq : paperRoundNextCountsBase = ⟨124, 566, 156, 231⟩ := by
  rw [paperRoundNextCountsBase, paperRound0Counts_eq, (countsOf_keyScheduleCircuit 0).1]
  have hrc0 : roundCounterNotCount 0 = 0 := by decide
  rw [hrc0]; decide

/-- Exact closed value of `paperGFSPXCounts` (`(2516, 11310, 3112, 5097)`). -/
theorem paperGFSPXCounts_eq : paperGFSPXCounts = ⟨2516, 11310, 3112, 5097⟩ := by
  rw [paperGFSPXCounts, paperRound0Counts_eq, paperRoundNextCountsBase_eq,
    totalRoundCounterNotCount_eq_40]
  decide

/-- Exact verification of every row of Table 3 (`table:resource`, `main.tex:329-371`):
- `⊞ & ⊞⁻¹`: `(26, 73, 29, 0)`, `TOTAL = 128`, `COST = 273 (273)`, depth `2·16 + 2 = 34`;
- `F₁ & F₁⁻¹`: `(26, 105, 29, 15)`, `TOTAL = 175`, `COST = 305 (350)`;
- `F₂⁻¹`: `(32, 48, 32, 48)`, `TOTAL = 160`, `COST = 272 (416)`;
- Round `i = 0`: `(120, 556, 148, 100)`, `TOTAL = 924`, `COST = 1564 (1864)`, depth `378`;
- Round `1 ≤ i ≤ 19` (base): `(124, 566, 156, 231)`, `TOTAL = 1077`, `COST = 1626 (2319)`;
- Full 20-round `GFSPX`: `(2516, 11310, 3112, 5097)`, `TOTAL = 22035`, `COST = 32498 (47789)`,
  depth `7617`. -/
theorem table3_full_verification :
    paperModAddCounts 16 = ⟨26, 73, 29, 0⟩ ∧
    (paperModAddCounts 16).totalGates = 128 ∧
    (paperModAddCounts 16).baselineCost = 273 ∧
    2 * 16 + 2 = 34 ∧
    paperF1Counts = ⟨26, 105, 29, 15⟩ ∧
    paperF1Counts.totalGates = 175 ∧
    paperF1Counts.baselineCost = 305 ∧
    paperF1Counts.swapInclusiveCost = 350 ∧
    paperF2InvCounts = ⟨32, 48, 32, 48⟩ ∧
    paperF2InvCounts.totalGates = 160 ∧
    paperF2InvCounts.baselineCost = 272 ∧
    paperF2InvCounts.swapInclusiveCost = 416 ∧
    paperRound0Counts = ⟨120, 556, 148, 100⟩ ∧
    paperRound0Counts.totalGates = 924 ∧
    paperRound0Counts.baselineCost = 1564 ∧
    paperRound0Counts.swapInclusiveCost = 1864 ∧
    paperRoundNextCountsBase = ⟨124, 566, 156, 231⟩ ∧
    paperRoundNextCountsBase.totalGates = 1077 ∧
    paperRoundNextCountsBase.baselineCost = 1626 ∧
    paperRoundNextCountsBase.swapInclusiveCost = 2319 ∧
    paperGFSPXCounts = ⟨2516, 11310, 3112, 5097⟩ ∧
    paperGFSPXCounts.totalGates = 22035 ∧
    paperGFSPXCounts.baselineCost = 32498 ∧
    paperGFSPXCounts.swapInclusiveCost = 47789 ∧
    paperRoundDepth = 378 ∧
    paperGFSPXDepth = 7617 := by
  rw [paperRound0Counts_eq, paperRoundNextCountsBase_eq, paperGFSPXCounts_eq]
  decide

/-- Comparison showing our concrete 209-qubit circuit `gfspxCircuit` meets or strictly improves
every Table 3 gate-count and cost metric (exact equality on NOT, CCNOT, SWAP; 80 fewer CNOTs). -/
theorem synthesized_le_table3 :
    (countsOf gfspxCircuit).notCount = paperGFSPXCounts.notCount ∧
    (countsOf gfspxCircuit).cnotCount ≤ paperGFSPXCounts.cnotCount ∧
    (countsOf gfspxCircuit).ccnotCount = paperGFSPXCounts.ccnotCount ∧
    (countsOf gfspxCircuit).swapCount = paperGFSPXCounts.swapCount ∧
    (countsOf gfspxCircuit).baselineCost ≤ paperGFSPXCounts.baselineCost ∧
    (countsOf gfspxCircuit).swapInclusiveCost ≤ paperGFSPXCounts.swapInclusiveCost := by
  rw [countsOf_gfspxCircuit.1, paperGFSPXCounts_eq]
  decide

/-- Exact bounds for the Section 4 and Table 4 cost-to-depth ratios (`main.tex:153, 381, 413-414`)
and Conclusion CCNOT-to-total-gate ratio (`main.tex:525`):
`32498 / 7617 ≈ 4.27`, `47789 / 7617 ≈ 6.27`, and `3112 / 22035 ≈ 14.12%`. -/
theorem cost_to_depth_ratios :
    (4.265 : ℝ) < (paperGFSPXCounts.baselineCost : ℝ) / (paperGFSPXDepth : ℝ) ∧
    (paperGFSPXCounts.baselineCost : ℝ) / (paperGFSPXDepth : ℝ) < (4.275 : ℝ) ∧
    (6.265 : ℝ) < (paperGFSPXCounts.swapInclusiveCost : ℝ) / (paperGFSPXDepth : ℝ) ∧
    (paperGFSPXCounts.swapInclusiveCost : ℝ) / (paperGFSPXDepth : ℝ) < (6.275 : ℝ) ∧
    (0.14 : ℝ) < (paperGFSPXCounts.ccnotCount : ℝ) / (paperGFSPXCounts.totalGates : ℝ) ∧
    (paperGFSPXCounts.ccnotCount : ℝ) / (paperGFSPXCounts.totalGates : ℝ) < (0.142 : ℝ) := by
  have h1 : paperGFSPXCounts.baselineCost = 32498 := by rw [paperGFSPXCounts_eq]; decide
  have h2 : paperGFSPXCounts.swapInclusiveCost = 47789 := by rw [paperGFSPXCounts_eq]; decide
  have h3 : paperGFSPXDepth = 7617 := by decide
  have h4 : paperGFSPXCounts.ccnotCount = 3112 := by rw [paperGFSPXCounts_eq]
  have h5 : paperGFSPXCounts.totalGates = 22035 := by rw [paperGFSPXCounts_eq]; decide
  rw [h1, h2, h3, h4, h5]
  norm_num

end Papers.arxiv_2605_27443
