module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20334.BitPacketQrom

/-!
# SelectCopy QROM and Measurement-Based Uncomputation (Section 2.2)

This module formalizes all constructions of Section II.B (`sec:select_copy`) of `arXiv:2605.20334`:
- Equation (3) (`main.tex:233-236`): the full-range multiplexed `\textsc{Copy}` operator over
  `r = 0, ..., λ - 1` and the unoptimized SelectCopy QROM (`main.tex:237`) achieving Toffoli cost
  `2 ⌈N / λ⌉ + 2 b λ + 2 λ - 6` with `b λ` dirty ancillas.
- Optimized SelectCopy QROM (`main.tex:239`, Fig. 2b; `μ = b`, `r = 1, ..., λ - 1`) achieving
  Toffoli cost `2 ⌈N / λ⌉ + 2 b (λ - 1) + 2 λ - 6` with `b (λ - 1)` dirty ancillas.
- Measurement-based uncomputation / phase lookup (`main.tex:241`): replacing `Copy` with
  multiplexed Pauli `Z` (`CZ`) gates to implement `|x⟩ ↦ (-1)^{g(x)} |x⟩` with
  `2 ⌈N / λ'⌉ + 2 λ' - 6` Toffolis and `λ' - 1` dirty qubits.

## Main definitions

- `Papers.arxiv_2605_20334.fullRangeCopyStep`,
  `Papers.arxiv_2605_20334.unoptimizedSelectCopyCircuit`: full-range `\textsc{Copy}` (Eq. (3))
  and unoptimized SelectCopy QROM on `b λ` dirty ancillas.
- `Papers.arxiv_2605_20334.phaseLookupCircuit`: measurement-based uncomputation phase lookup.

## Main results

- `Papers.arxiv_2605_20334.realizesOn_fullRangeCopyStep`,
  `Papers.arxiv_2605_20334.unoptimized_selectCopy_toffoliCount`: Equation (3) unitary
  realization and unoptimized SelectCopy QROM Toffoli count (`main.tex:233-237`).
- `Papers.arxiv_2605_20334.selectCopy_qrom`,
  `Papers.arxiv_2605_20334.selectCopy_qrom_controlled`: optimized SelectCopy QROM
  (`main.tex:239`).
- `Papers.arxiv_2605_20334.phase_lookup_uncomputation`: measurement-based uncomputation
  (`main.tex:241`).
-/

public section

namespace Papers.arxiv_2605_20334

open Cslib.Quantum

/-! ### Exact ceiling division for exact divisors -/

/-- Exact `ceilDiv` when `d ∣ a` and `0 < d`: `ceilDiv a d = a / d`. -/
theorem ceilDiv_eq_div_of_dvd {a d : ℕ} (hd : 0 < d) (hdvd : d ∣ a) : ceilDiv a d = a / d := by
  rw [ceilDiv_of_pos hd]
  obtain ⟨k, rfl⟩ := hdvd
  have h1 : d * k + d - 1 = d * k + (d - 1) := by omega
  rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_div_cancel_left _ hd]

/-! ### Section 2.2: Optimized SelectCopy QROM (`α = 1`, `μ = b`, `main.tex:239`) -/

/-- **Section 2.2 (`sec:select_copy`, `main.tex:239`, Fig. 2b)**: Optimized SelectCopy QROM
(`μ = b`, `r = 1, ..., λ - 1`) performs Equation (1) using `b * (λ - 1)` dirty ancillas,
`max ⌈log₂(N / λ)⌉ (log₂ λ)` clean ancillas, and at most `2 ⌈N / λ⌉ + 2 b (λ - 1) + 2 λ - 6`
Toffoli gates. -/
theorem selectCopy_qrom {N b k_r : ℕ} (f : Fin N → (Fin b → Bool))
    (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := bitPacketQromCircuit f b k_r false hkr
    (toffoliCount C : ℤ) ≤
      2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (b : ℤ) * ((2 ^ k_r : ℕ) - 1) +
        2 * (2 ^ k_r : ℕ) - 6 ∧
    dirtyAncillaCount b k_r = b * (2 ^ k_r - 1) ∧
    RealizesOn C (ValidQromInput N b b k_r false) (fun _ ↦ 1) (qromTargetState f b k_r false) := by
  have h1 := thm_mu_bit_qrom f hb hkr hN
  refine ⟨?_, rfl, h1.2.2⟩
  have hceil : ceilDiv b b = 1 := by
    rw [ceilDiv_eq_div_of_dvd hb (dvd_refl b), Nat.div_self hb]
  have hdiv : b / b = 1 := Nat.div_self hb
  have hle := h1.1
  rw [qromToffoliFormula_eq_sum, hceil, hdiv, Int.emod_self] at hle
  push_cast at hle ⊢
  linarith

/-- Controlled-`\textsc{Sel}` SelectCopy QROM achieves **exact equality**
`2 ⌈N / λ⌉ + 2 b (λ - 1) + 2 λ - 6` (`2 (N / λ) + 2 b (λ - 1) + 2 λ - 6` when `λ ∣ N`). -/
theorem selectCopy_qrom_controlled {N b k_r : ℕ} (f : Fin N → (Fin b → Bool))
    (hb : 0 < b) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := bitPacketQromCircuit f b k_r true hkr
    (toffoliCount C : ℤ) =
      2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (b : ℤ) * ((2 ^ k_r : ℕ) - 1) +
        2 * (2 ^ k_r : ℕ) - 6 ∧
    RealizesOn C (ValidQromInput N b b k_r true) (fun _ ↦ 1) (qromTargetState f b k_r true) := by
  have h1 := thm_mu_bit_qrom_controlled f hb (le_refl b) hkr hN
  refine ⟨?_, h1.2⟩
  have hceil : ceilDiv b b = 1 := by
    rw [ceilDiv_eq_div_of_dvd hb (dvd_refl b), Nat.div_self hb]
  have hdiv : b / b = 1 := Nat.div_self hb
  have heq := h1.1
  rw [qromToffoliFormula_eq_sum, hceil, hdiv, Int.emod_self] at heq
  push_cast at heq ⊢
  linarith

/-! ### Section II.B: Full-range `\textsc{Copy}` (Equation (3)) and unoptimized SelectCopy -/

/-- Register layout width for the unoptimized SelectCopy QROM of `main.tex:233-237` with `b * λ`
dirty ancillas (`λ = 2 ^ k_r`). -/
@[expose] def unoptAncStart (N b k_r : ℕ) : ℕ :=
  quotientBits N k_r + k_r + b + b * 2 ^ k_r

/-- Total register width without external control for unoptimized SelectCopy. -/
@[expose] def unoptBaseWidth (N b k_r : ℕ) : ℕ :=
  unoptAncStart N b k_r + cleanAncillaCount N k_r

/-- Total register width for unoptimized SelectCopy (adding `1` external control iff `hasCtrl`). -/
@[expose] def unoptWidth (N b k_r : ℕ) (hasCtrl : Bool) : ℕ :=
  unoptBaseWidth N b k_r + if hasCtrl then 1 else 0

/-- Quotient address wire in the unoptimized SelectCopy layout. -/
@[expose] def unoptQWire (N b k_r : ℕ) (hasCtrl : Bool) (i : Fin (quotientBits N k_r)) :
    Fin (unoptWidth N b k_r hasCtrl) :=
  ⟨i.val, by unfold unoptWidth unoptBaseWidth unoptAncStart; omega⟩

/-- Remainder address wire in the unoptimized SelectCopy layout. -/
@[expose] def unoptRWire (N b k_r : ℕ) (hasCtrl : Bool) (i : Fin k_r) :
    Fin (unoptWidth N b k_r hasCtrl) :=
  ⟨QromLayout.rStart N k_r + i.val, by
    unfold unoptWidth unoptBaseWidth unoptAncStart
    rw [QromLayout.rStart_eq_quotientBits]; omega⟩

/-- Output wire `t < b` in the unoptimized SelectCopy layout. -/
@[expose] def unoptOutWire (N b k_r : ℕ) (hasCtrl : Bool) (t : Fin b) :
    Fin (unoptWidth N b k_r hasCtrl) :=
  ⟨QromLayout.outStart N k_r + t.val, by
    unfold unoptWidth unoptBaseWidth unoptAncStart
    rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits]; omega⟩

/-- Dirty ancilla wire `(l, j)` for full range `0 ≤ l < 2 ^ k_r` and `0 ≤ j < b` (`b * λ` dirty
qubits total). -/
@[expose] def unoptDirtyWire (N b k_r : ℕ) (hasCtrl : Bool) (l : ℕ) (hl : l < 2 ^ k_r)
    (j : ℕ) (hj : j < b) : Fin (unoptWidth N b k_r hasCtrl) :=
  ⟨QromLayout.dirtyStart N b k_r + l * b + j, by
    have hlt : l * b + j < b * 2 ^ k_r := by
      have h1 : (l + 1) * b ≤ 2 ^ k_r * b := Nat.mul_le_mul_right b hl
      have h2 : l * b + b = (l + 1) * b := by ring
      rw [mul_comm b (2 ^ k_r)]
      omega
    unfold unoptWidth unoptBaseWidth unoptAncStart
    rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits]
    omega⟩

/-- Clean ancilla wire in the unoptimized SelectCopy layout. -/
@[expose] def unoptAncWire (N b k_r : ℕ) (hasCtrl : Bool) (i : Fin (cleanAncillaCount N k_r)) :
    Fin (unoptWidth N b k_r hasCtrl) :=
  ⟨unoptAncStart N b k_r + i.val, by unfold unoptWidth unoptBaseWidth; omega⟩

/-- External control wire when `hasCtrl = true` in the unoptimized SelectCopy layout. -/
@[expose] def unoptCtrlWire (N b k_r : ℕ) : Fin (unoptWidth N b k_r true) :=
  ⟨unoptBaseWidth N b k_r, by unfold unoptWidth; simp⟩

/-- Dirty targets for full-range `\textsc{Sel}` loading `f(q · λ + l)_j` into dirty qubit `(l, j)`
for all `0 ≤ l < λ, 0 ≤ j < b`. -/
@[expose] def unoptSelTargets {N b : ℕ} (f : Fin N → (Fin b → Bool)) (k_r : ℕ) (hasCtrl : Bool)
    (q : ℕ) : List (Fin (unoptWidth N b k_r hasCtrl)) :=
  (List.finRange (2 ^ k_r)).flatMap fun l ↦
    (List.finRange b).filterMap fun j ↦
      if fBit f (q * 2 ^ k_r + l.val) j.val then
        some (unoptDirtyWire N b k_r hasCtrl l.val l.isLt j.val j.isLt)
      else none

/-- Full-range `\textsc{Sel}` loading all `b * λ` data bits into the `λ` dirty `b`-bit blocks. -/
@[expose] def unoptRunSel {N b : ℕ} (f : Fin N → (Fin b → Bool)) (k_r : ℕ) :
    (hasCtrl : Bool) → AdaptiveCircuit (unoptWidth N b k_r hasCtrl)
  | true =>
    controlledUnaryIter 0 (numBlocks N k_r) (unoptCtrlWire N b k_r)
      (List.ofFn (unoptQWire N b k_r true)) (List.ofFn (unoptAncWire N b k_r true))
      (fun q w ↦ cnotList w (unoptSelTargets f k_r true q))
  | false =>
    uncontrolledUnaryIter 0 (numBlocks N k_r)
      (List.ofFn (unoptQWire N b k_r false)) (List.ofFn (unoptAncWire N b k_r false))
      (fun q w ↦ cnotList w (unoptSelTargets f k_r false q))

/-- `(dirty, output)` wire pairs for full-range `\textsc{Copy}` at `0 ≤ r < 2 ^ k_r`. -/
@[expose] def fullRangeCopyPairs (N b k_r : ℕ) (hasCtrl : Bool) (r : ℕ) :
    List (Fin (unoptWidth N b k_r hasCtrl) × Fin (unoptWidth N b k_r hasCtrl)) :=
  if hr : r < 2 ^ k_r then
    (List.finRange b).map fun j ↦
      (unoptDirtyWire N b k_r hasCtrl r hr j.val j.isLt, unoptOutWire N b k_r hasCtrl j)
  else []

/-- Full-range multiplexed `\textsc{Copy}` operator of Section II.B, Equation (3)
(`main.tex:233-236`): copies the `r`-th `b`-bit dirty block into the clean `b`-bit output register
over all `r = 0, ..., λ - 1`, using `λ - 2 + b * λ` Toffolis and `log₂ λ - 1` clean ancillas. -/
@[expose] def fullRangeCopyStep (N b k_r : ℕ) (hasCtrl : Bool) :
    AdaptiveCircuit (unoptWidth N b k_r hasCtrl) :=
  uncontrolledUnaryIter 0 (2 ^ k_r)
    (List.ofFn (unoptRWire N b k_r hasCtrl))
    ((List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1))
    (fun r w ↦ toffoliList w (fullRangeCopyPairs N b k_r hasCtrl r))

/-- Unoptimized SelectCopy QROM circuit of Section 2.2 (`main.tex:237`):
`\textsc{Sel} → \textsc{Copy} → \textsc{Sel} → \textsc{Copy}` on `b * λ` dirty ancillas. -/
@[expose] def unoptimizedSelectCopyCircuit {N b : ℕ} (f : Fin N → (Fin b → Bool)) (k_r : ℕ)
    (hasCtrl : Bool) : AdaptiveCircuit (unoptWidth N b k_r hasCtrl) :=
  unoptRunSel f k_r hasCtrl ++ fullRangeCopyStep N b k_r hasCtrl ++
    unoptRunSel f k_r hasCtrl ++ fullRangeCopyStep N b k_r hasCtrl

/-- Exact Toffoli cost of `fullRangeCopyStep` (`λ - 2 + b * λ`). -/
theorem toffoliCount_fullRangeCopyStep (N b k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    toffoliCount (fullRangeCopyStep N b k_r hasCtrl) = (2 ^ k_r - 2) + b * 2 ^ k_r := by
  set R : Finset (Fin (unoptWidth N b k_r hasCtrl)) :=
    Finset.univ.filter fun w ↦
      (QromLayout.rStart N k_r ≤ w.val ∧ w.val < QromLayout.outStart N k_r) ∨
      (unoptAncStart N b k_r ≤ w.val ∧ w.val < unoptAncStart N b k_r + (k_r - 1))
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  have hanc : Nat.clog 2 (2 ^ k_r) - 1 ≤
      ((List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1)).length := by
    rw [Nat.clog_pow _ _ (by omega), List.length_take, List.length_ofFn]
    have := le_cleanAncillaCount N k_r; omega
  have hnd : (List.ofFn (unoptRWire N b k_r hasCtrl) ++
      (List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Fin.val hij
      simp only [unoptRWire] at hval
      exact Fin.ext (by omega)
    · exact (List.nodup_ofFn (f := unoptAncWire N b k_r hasCtrl) |>.mpr fun i j hij ↦ by
        have hval := congrArg Fin.val hij
        simp only [unoptAncWire] at hval
        exact Fin.ext (by omega)).take
    · intro u hu v hv heq
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      have hv' := List.mem_of_mem_take hv
      rw [List.mem_ofFn] at hv'
      obtain ⟨j, rfl⟩ := hv'
      have hval := congrArg Fin.val heq
      simp only [unoptRWire, unoptAncWire, QromLayout.rStart_eq_quotientBits, unoptAncStart] at hval
      omega
  have hR : ∀ u ∈ List.ofFn (unoptRWire N b k_r hasCtrl) ++
      (List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1), u ∈ R := by
    intro u hu
    rw [List.mem_append] at hu
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with hr | ha
    · rw [List.mem_ofFn] at hr
      obtain ⟨i, rfl⟩ := hr
      left; simp only [unoptRWire, QromLayout.outStart_eq_rStart_add]; omega
    · rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at hi
      right; simp only [List.getElem_take, List.getElem_ofFn, unoptAncWire]; omega
  have hc := toffoliCount_uncontrolledUnaryIter (R := R) 0 (2 ^ k_r)
    (List.ofFn (unoptRWire N b k_r hasCtrl))
    ((List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1))
    (fun r w ↦ toffoliList w (fullRangeCopyPairs N b k_r hasCtrl r)) (fun _ ↦ b)
    hpow2 (by simp) hanc hnd hR
    (fun r _ hr2 w hw ↦ by
      simp only [zero_add] at hr2
      have hvalid : ∀ p ∈ fullRangeCopyPairs N b k_r hasCtrl r, w ≠ p.1 ∧ w ≠ p.2 ∧ p.1 ≠ p.2 := by
        intro p hp
        simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map] at hp
        obtain ⟨j, _, rfl⟩ := hp
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have hval := congrArg Fin.val heq
          simp only [unoptDirtyWire] at hval
          have hlt : r * b + j.val < b * 2 ^ k_r := by
            have h1 : (r + 1) * b ≤ 2 ^ k_r * b := Nat.mul_le_mul_right b hr2
            have h2 : r * b + b = (r + 1) * b := by ring
            have := j.isLt
            rw [mul_comm b (2 ^ k_r)]; omega
          unfold unoptAncStart at hw
          rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits] at hw
          rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
            QromLayout.rStart_eq_quotientBits] at hval
          omega
        · have hval := congrArg Fin.val heq
          simp only [unoptOutWire, QromLayout.outStart_eq_rStart_add,
            QromLayout.rStart_eq_quotientBits] at hval
          unfold unoptAncStart at hw
          rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits] at hw
          omega
        · have hval := congrArg Fin.val heq
          simp only [unoptDirtyWire, unoptOutWire, QromLayout.dirtyStart_eq_outStart_add] at hval
          omega
      rw [toffoliCount_toffoliList w _ hvalid]
      simp [fullRangeCopyPairs, hr2])
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc
  unfold fullRangeCopyStep
  rw [hc, mul_comm (2 ^ k_r) b]

/-- **Section II.B, Equation (3) (`main.tex:233-236`)**:
The full-range multiplexed `\textsc{Copy}` operator (`fullRangeCopyStep`) realizes the exact
unitary action `|q⟩|r⟩|y⟩ ⊗_{j=0}^{λ-1} |φ_j⟩ ↦ |q⟩|r⟩|y ⊕ φ_r⟩ ⊗_{j=0}^{λ-1} |φ_j⟩` across all
`r = 0, ..., λ - 1` (`λ = 2 ^ k_r`), restoring all `k_r - 1` clean ancillas. -/
theorem realizesOn_fullRangeCopyStep (N b k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    RealizesOn (fullRangeCopyStep N b k_r hasCtrl)
      (fun x ↦ ∀ a ∈ (List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1), x a = false)
      (fun _ ↦ 1)
      (fun x w ↦
        let r := natOfMSB x (List.ofFn (unoptRWire N b k_r hasCtrl))
        if hO : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
          x w ^^ x (unoptDirtyWire N b k_r hasCtrl r
            (by simpa [r] using natOfMSB_lt x (List.ofFn (unoptRWire N b k_r hasCtrl)))
            (w.val - QromLayout.outStart N k_r) (by
              rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega))
        else x w) := by
  set R : Finset (Fin (unoptWidth N b k_r hasCtrl)) :=
    Finset.univ.filter fun w ↦
      (QromLayout.rStart N k_r ≤ w.val ∧ w.val < QromLayout.outStart N k_r) ∨
      (unoptAncStart N b k_r ≤ w.val ∧ w.val < unoptAncStart N b k_r + (k_r - 1))
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  have hanc : Nat.clog 2 (2 ^ k_r) - 1 ≤
      ((List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1)).length := by
    rw [Nat.clog_pow _ _ (by omega), List.length_take, List.length_ofFn]
    have := le_cleanAncillaCount N k_r; omega
  have hnd : (List.ofFn (unoptRWire N b k_r hasCtrl) ++
      (List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro i j hij
      have hval := congrArg Fin.val hij
      simp only [unoptRWire] at hval
      exact Fin.ext (by omega)
    · exact (List.nodup_ofFn (f := unoptAncWire N b k_r hasCtrl) |>.mpr fun i j hij ↦ by
        have hval := congrArg Fin.val hij
        simp only [unoptAncWire] at hval
        exact Fin.ext (by omega)).take
    · intro u hu v hv heq
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      have hv' := List.mem_of_mem_take hv
      rw [List.mem_ofFn] at hv'
      obtain ⟨j, rfl⟩ := hv'
      have hval := congrArg Fin.val heq
      simp only [unoptRWire, unoptAncWire, QromLayout.rStart_eq_quotientBits, unoptAncStart] at hval
      omega
  have hR : ∀ u ∈ List.ofFn (unoptRWire N b k_r hasCtrl) ++
      (List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1), u ∈ R := by
    intro u hu
    rw [List.mem_append] at hu
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with hr | ha
    · rw [List.mem_ofFn] at hr
      obtain ⟨i, rfl⟩ := hr
      left; simp only [unoptRWire, QromLayout.outStart_eq_rStart_add]; omega
    · rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at hi
      right; simp only [List.getElem_take, List.getElem_ofFn, unoptAncWire]; omega
  have hR_disj : ∀ {w}, w ∈ R →
      (¬ (QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r)) ∧
      ∀ r (hr : r < 2 ^ k_r) j (hj : j < b), w ≠ unoptDirtyWire N b k_r hasCtrl r hr j hj := by
    intro w hw
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨fun hO ↦ ?_, fun r hr j hj heq ↦ ?_⟩
    · unfold unoptAncStart at hw
      rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits] at hw
      rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
        QromLayout.rStart_eq_quotientBits] at hO
      omega
    · have hval := congrArg Fin.val heq
      simp only [unoptDirtyWire] at hval
      have hlt : r * b + j < b * 2 ^ k_r := by
        have h1 : (r + 1) * b ≤ 2 ^ k_r * b := Nat.mul_le_mul_right b hr
        have h2 : r * b + b = (r + 1) * b := by ring
        rw [mul_comm b (2 ^ k_r)]; omega
      unfold unoptAncStart at hw
      rw [QromLayout.outStart_eq_rStart_add, QromLayout.rStart_eq_quotientBits] at hw
      rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
        QromLayout.rStart_eq_quotientBits] at hval
      omega
  let act : ℕ → (Fin (unoptWidth N b k_r hasCtrl) → Bool) →
      (Fin (unoptWidth N b k_r hasCtrl) → Bool) := fun r x w ↦
    if hr : r < 2 ^ k_r then
      if hO : QromLayout.outStart N k_r ≤ w.val ∧ w.val < QromLayout.dirtyStart N b k_r then
        x w ^^ x (unoptDirtyWire N b k_r hasCtrl r hr (w.val - QromLayout.outStart N k_r) (by
          rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega))
      else x w
    else x w
  have hSpec : UnaryBodySpec R (fun r w ↦ toffoliList w (fullRangeCopyPairs N b k_r hasCtrl r))
      (fun _ ↦ True) (fun _ _ ↦ 1) act 0 (2 ^ k_r) := {
    inv_congr := fun _ _ _ _ ↦ trivial
    phase_congr := fun _ _ _ _ _ _ ↦ rfl
    act_mem := fun r _ hr2 x _ i hi ↦ by
      simp only [act, hr2, ↓reduceDIte]
      split_ifs with hO
      · exact ((hR_disj hi).1 hO).elim
      · rfl
    act_congr := fun r _ hr2 x y hxy i hi ↦ by
      simp only [act, hr2, ↓reduceDIte]
      split_ifs with hO
      · have hd : unoptDirtyWire N b k_r hasCtrl r hr2 (i.val - QromLayout.outStart N k_r) (by
            rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega) ∉ R := fun h ↦
          (hR_disj h).2 r hr2 _ _ rfl
        rw [hxy i hi, hxy _ hd]
      · exact hxy i hi
    act_inv := fun _ _ _ _ _ ↦ trivial
    realizes := fun r _ hr2 w hw ↦ by
      have hvalid : ∀ p ∈ fullRangeCopyPairs N b k_r hasCtrl r, w ≠ p.1 ∧ w ≠ p.2 ∧ p.1 ≠ p.2 := by
        intro p hp
        simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map] at hp
        obtain ⟨j, _, rfl⟩ := hp
        obtain ⟨hwo, hwd⟩ := hR_disj hw
        refine ⟨hwd r hr2 j.val j.isLt, fun heq ↦ hwo ?_, fun heq ↦ ?_⟩
        · rw [heq]
          simp only [unoptOutWire, QromLayout.dirtyStart_eq_outStart_add]
          have := j.isLt; omega
        · have hval := congrArg Fin.val heq
          simp only [unoptDirtyWire, unoptOutWire, QromLayout.dirtyStart_eq_outStart_add] at hval
          have := j.isLt; omega
      have hnd_snd : ((fullRangeCopyPairs N b k_r hasCtrl r).map Prod.snd).Nodup := by
        simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.map_map]
        refine List.Nodup.map (fun j₁ j₂ heq ↦ ?_) (List.nodup_finRange _)
        have hval := congrArg Fin.val heq
        simp only [Function.comp_apply, unoptOutWire] at hval
        exact Fin.ext (by omega)
      have hdisj_p : ∀ p ∈ fullRangeCopyPairs N b k_r hasCtrl r,
          ∀ q ∈ fullRangeCopyPairs N b k_r hasCtrl r, p.2 ≠ q.1 := by
        intro p hp q hq heq
        simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map] at hp hq
        obtain ⟨j₁, _, rfl⟩ := hp
        obtain ⟨j₂, _, rfl⟩ := hq
        have hval := congrArg Fin.val heq
        simp only [unoptOutWire, unoptDirtyWire, QromLayout.dirtyStart_eq_outStart_add] at hval
        have := j₁.isLt; omega
      refine (realizesOn_toffoliList w _ hvalid hnd_snd hdisj_p (fun _ ↦ True)).congr
        (fun _ _ ↦ by simp) (fun x _ ↦ ?_)
      funext i
      by_cases hxw : x w = true
      · simp only [hxw, ite_true, Bool.true_and, act, hr2, ↓reduceDIte]
        by_cases hO : QromLayout.outStart N k_r ≤ i.val ∧ i.val < QromLayout.dirtyStart N b k_r
        · simp only [hO, and_self, ↓reduceDIte]
          set jv := i.val - QromLayout.outStart N k_r
          have hjv : jv < b := by
            dsimp only [jv]
            rw [QromLayout.dirtyStart_eq_outStart_add] at hO; omega
          have hfind : (fullRangeCopyPairs N b k_r hasCtrl r).find? (fun p ↦ decide (p.2 = i)) =
              some (unoptDirtyWire N b k_r hasCtrl r hr2 jv hjv, i) := by
            have hmem : (unoptDirtyWire N b k_r hasCtrl r hr2 jv hjv, i) ∈
                fullRangeCopyPairs N b k_r hasCtrl r := by
              simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map]
              refine ⟨⟨jv, hjv⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
              apply Fin.ext; simp only [unoptOutWire]; omega
            cases hf : (fullRangeCopyPairs N b k_r hasCtrl r).find? (fun p ↦ decide (p.2 = i)) with
            | none =>
              rw [List.find?_eq_none] at hf
              exact absurd (decide_eq_true rfl) (hf _ hmem)
            | some q =>
              have hq_mem := List.mem_of_find?_eq_some hf
              have hq2 : q.2 = i := by
                have hdec := List.find?_some hf
                exact of_decide_eq_true hdec
              simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map] at hq_mem
              obtain ⟨j', _, rfl⟩ := hq_mem
              have hval := congrArg Fin.val hq2
              simp only [unoptOutWire] at hval
              have hjeq : j'.val = jv := by omega
              congr 1
              refine Prod.ext ?_ hq2
              apply Fin.ext; simp only [unoptDirtyWire, hjeq]
          rw [hfind]
        · simp only [hO, ↓reduceDIte]
          have hnone : (fullRangeCopyPairs N b k_r hasCtrl r).find? (fun p ↦ decide (p.2 = i)) =
              none := by
            rw [List.find?_eq_none]
            intro p hp hdec
            simp only [fullRangeCopyPairs, hr2, ↓reduceDIte, List.mem_map] at hp
            obtain ⟨j, _, rfl⟩ := hp
            have hval := congrArg Fin.val (of_decide_eq_true hdec)
            simp only [unoptOutWire] at hval
            rw [QromLayout.dirtyStart_eq_outStart_add] at hO
            have := j.isLt; omega
          rw [hnone]
      · have hxf : x w = false := by cases h : x w <;> simp [h] at hxw ⊢
        simp only [hxf, Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
        cases (fullRangeCopyPairs N b k_r hasCtrl r).find? (fun p ↦ decide (p.2 = i)) <;> rfl
  }
  have hrun := realizesOn_uncontrolledUnaryIter 0 (2 ^ k_r)
    (List.ofFn (unoptRWire N b k_r hasCtrl))
    ((List.ofFn (unoptAncWire N b k_r hasCtrl)).take (k_r - 1))
    (fun r w ↦ toffoliList w (fullRangeCopyPairs N b k_r hasCtrl r))
    (fun _ ↦ True) (fun _ _ ↦ 1) act (by simpa using hSpec) hpow2 (by simp) hanc hnd hR
  refine (hrun.mono fun x hx ↦ ⟨trivial, hx, by
    simpa using natOfMSB_lt x (List.ofFn (unoptRWire N b k_r hasCtrl))⟩).congr
    (fun _ _ ↦ rfl) (fun x _ ↦ ?_)
  funext w
  have hrlt : natOfMSB x (List.ofFn (unoptRWire N b k_r hasCtrl)) < 2 ^ k_r := by
    simpa using natOfMSB_lt x (List.ofFn (unoptRWire N b k_r hasCtrl))
  simp only [zero_add, act, hrlt, ↓reduceDIte]

/-- **Section 2.2, unoptimized SelectCopy (`main.tex:233-237`)**:
Combining `unoptRunSel` and `fullRangeCopyStep` (`realizesOn_fullRangeCopyStep`),
`unoptimizedSelectCopyCircuit` uses `b * λ` dirty ancillas and at most
`2 ⌈N / λ⌉ + 2 b λ + 2 λ - 6` Toffoli gates (exact equality when `hasCtrl = true`). -/
theorem unoptimized_selectCopy_toffoliCount {N b k_r : ℕ} (f : Fin N → (Fin b → Bool))
    (hasCtrl : Bool) (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := unoptimizedSelectCopyCircuit f k_r hasCtrl
    (toffoliCount C : ℤ) ≤
      2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (b : ℤ) * (2 ^ k_r : ℕ) + 2 * (2 ^ k_r : ℕ) - 6 ∧
    (hasCtrl = true →
      (toffoliCount C : ℤ) =
        2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (b : ℤ) * (2 ^ k_r : ℕ) + 2 * (2 ^ k_r : ℕ) - 6) := by
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hQpow : numBlocks N k_r ≤ 2 ^ quotientBits N k_r := numBlocks_le_two_pow_quotientBits N k_r
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  have hSel : toffoliCount (unoptRunSel f k_r hasCtrl) =
      if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2 := by
    set R : Finset (Fin (unoptWidth N b k_r hasCtrl)) :=
      Finset.univ.filter fun w ↦ w.val < quotientBits N k_r ∨ unoptAncStart N b k_r ≤ w.val
    have hnd_qa : (List.ofFn (unoptQWire N b k_r hasCtrl) ++
        List.ofFn (unoptAncWire N b k_r hasCtrl)).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_ofFn]
        intro i j hij; exact Fin.ext (by simpa [unoptQWire] using congrArg Fin.val hij)
      · rw [List.nodup_ofFn]
        intro i j hij
        have hval := congrArg Fin.val hij; simp only [unoptAncWire] at hval
        exact Fin.ext (by omega)
      · intro u hu v hv heq
        rw [List.mem_ofFn] at hu hv
        obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
        have hval := congrArg Fin.val heq
        simp only [unoptQWire, unoptAncWire, unoptAncStart] at hval; omega
    cases hasCtrl
    · simp only [unoptRunSel, Bool.false_eq_true, ite_false]
      have hanc : Nat.clog 2 (numBlocks N k_r) - 1 ≤
          (List.ofFn (unoptAncWire N b k_r false)).length := by
        rw [List.length_ofFn, ← quotientBits_eq_clog]
        have := quotientBits_le_cleanAncillaCount N k_r; omega
      have hR : ∀ u ∈ List.ofFn (unoptQWire N b k_r false) ++
          List.ofFn (unoptAncWire N b k_r false), u ∈ R := by
        intro u hu
        rw [List.mem_append] at hu
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with hq | ha
        · rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact Or.inl i.isLt
        · rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha
          exact Or.inr (by simp [unoptAncWire])
      have hc := toffoliCount_uncontrolledUnaryIter (R := R) 0 (numBlocks N k_r)
        (List.ofFn (unoptQWire N b k_r false)) (List.ofFn (unoptAncWire N b k_r false))
        (fun q w ↦ cnotList w (unoptSelTargets f k_r false q)) (fun _ ↦ 0)
        hQ2 (by simpa using hQpow) hanc hnd_qa hR (fun q _ _ w _ ↦ toffoliCount_cnotList w _)
      simpa using hc
    · simp only [unoptRunSel, ite_true]
      have hanc : Nat.clog 2 (numBlocks N k_r) ≤
          (List.ofFn (unoptAncWire N b k_r true)).length := by
        rw [List.length_ofFn, ← quotientBits_eq_clog]
        exact quotientBits_le_cleanAncillaCount N k_r
      have hnd_c : (unoptCtrlWire N b k_r :: List.ofFn (unoptQWire N b k_r true) ++
          List.ofFn (unoptAncWire N b k_r true)).Nodup := by
        rw [List.cons_append, List.nodup_cons]
        refine ⟨?_, hnd_qa⟩
        intro hmem; rw [List.mem_append] at hmem
        rcases hmem with hq | ha
        · rw [List.mem_ofFn] at hq; obtain ⟨i, hi⟩ := hq
          have hval := congrArg Fin.val hi
          simp only [unoptQWire, unoptCtrlWire, unoptBaseWidth, unoptAncStart] at hval; omega
        · rw [List.mem_ofFn] at ha; obtain ⟨i, hi⟩ := ha
          have hval := congrArg Fin.val hi
          simp only [unoptAncWire, unoptCtrlWire, unoptBaseWidth] at hval; omega
      have hR : ∀ u ∈ unoptCtrlWire N b k_r :: List.ofFn (unoptQWire N b k_r true) ++
          List.ofFn (unoptAncWire N b k_r true), u ∈ R := by
        intro u hu
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hu with rfl | hq | ha
        · exact Or.inr (by simp [unoptCtrlWire, unoptBaseWidth])
        · rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact Or.inl i.isLt
        · rw [List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha
          exact Or.inr (by simp [unoptAncWire])
      have hc := toffoliCount_controlledUnaryIter (R := R) 0 (numBlocks N k_r)
        (unoptCtrlWire N b k_r) (List.ofFn (unoptQWire N b k_r true))
        (List.ofFn (unoptAncWire N b k_r true))
        (fun q w ↦ cnotList w (unoptSelTargets f k_r true q)) (fun _ ↦ 0)
        (by omega) (by simpa using hQpow) hanc hnd_c hR (fun q _ _ w _ ↦ toffoliCount_cnotList w _)
      simpa using hc
  have htot : toffoliCount (unoptimizedSelectCopyCircuit f k_r hasCtrl) =
      2 * (if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2) +
        2 * ((2 ^ k_r - 2) + b * 2 ^ k_r) := by
    unfold unoptimizedSelectCopyCircuit
    rw [toffoliCount_append, toffoliCount_append, toffoliCount_append, hSel,
      toffoliCount_fullRangeCopyStep N b k_r hasCtrl hkr]
    ring
  have hsub2 : ((2 ^ k_r - 2 : ℕ) : ℤ) = (2 : ℤ) ^ k_r - 2 := by
    rw [Nat.cast_sub hpow2]; push_cast; rfl
  rw [numBlocks_eq_ceilDiv] at hQ2 htot
  refine ⟨?_, ?_⟩
  · rw [htot]
    cases hasCtrl
    · simp only [Bool.false_eq_true, ite_false]
      have hsub1 : ((ceilDiv N (2 ^ k_r) - 2 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 2 := by omega
      push_cast; rw [hsub1, hsub2]; linarith
    · simp only [ite_true]
      have hsub1 : ((ceilDiv N (2 ^ k_r) - 1 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 1 := by omega
      push_cast; rw [hsub1, hsub2]; linarith
  · rintro rfl
    rw [htot]
    simp only [ite_true]
    have hsub1 : ((ceilDiv N (2 ^ k_r) - 1 : ℕ) : ℤ) = (ceilDiv N (2 ^ k_r) : ℤ) - 1 := by omega
    push_cast; rw [hsub1, hsub2]; ring

/-! ### Section 2.2: Measurement-based uncomputation (phase lookup, `main.tex:241`) -/

/-- Extended 1-bit phase indicator `g(x)`, padded by `false` for `x ≥ N`. -/
@[expose] def gBit {N : ℕ} (g : Fin N → Bool) (x : ℕ) : Bool :=
  if hx : x < N then g ⟨x, hx⟩ else false

/-- Differential phase mask `g(q · λ' + l) ⊕ g(q · λ')` for dirty qubit `l ∈ {1, ..., λ' - 1}`. -/
@[expose] def gDiff {N : ℕ} (g : Fin N → Bool) (k_r q l : ℕ) : Bool :=
  gBit g (q * 2 ^ k_r + l) ^^ gBit g (q * 2 ^ k_r)

/-- Target dirty wires for phase lookup (`b = 0, μ = 1`). -/
@[expose] def phaseDirtyTargets {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool) (q : ℕ) :
    List (Fin (QromLayout.width N 0 1 k_r hasCtrl)) :=
  selDirtyTargets N 0 1 k_r hasCtrl (fun _ _ ↦ false) (fun l _ ↦ gDiff g k_r q l)

/-- Body of `\textsc{Sel}_1` for measurement-based uncomputation: applies Pauli `Z` on the
unary-iteration leaf wire `w` when `g(q · λ') = true`, plus CNOTs to dirty qubits (`0` Toffolis). -/
@[expose] def phaseSel1Body {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool) (q : ℕ)
    (w : Fin (QromLayout.width N 0 1 k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N 0 1 k_r hasCtrl) :=
  (if gBit g (q * 2 ^ k_r) then [.z w] else []) ++
    cnotList w (phaseDirtyTargets g k_r hasCtrl q)

/-- Body of `\textsc{Sel}_2` unloading dirty qubits for measurement-based uncomputation
(`0` Toffolis). -/
@[expose] def phaseSel2Body {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool) (q : ℕ)
    (w : Fin (QromLayout.width N 0 1 k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N 0 1 k_r hasCtrl) :=
  cnotList w (phaseDirtyTargets g k_r hasCtrl q)

/-- Body of phase-copy (`CZ` from remainder leaf wire `w` to dirty qubit `r`): `0` Toffolis! -/
@[expose] def phaseCopyBody (N k_r : ℕ) (hasCtrl : Bool) (r : ℕ)
    (w : Fin (QromLayout.width N 0 1 k_r hasCtrl)) :
    AdaptiveCircuit (QromLayout.width N 0 1 k_r hasCtrl) :=
  if hr : 1 ≤ r ∧ r < 2 ^ k_r then
    let d := QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr.1 hr.2 0 (by omega)
    if h : w ≠ d then [.cz w d h] else []
  else []

/-- Phase-copy stage applying Pauli `Z` to dirty qubit `r` controlled on `|r⟩` via `CZ` gates
(`λ' - 2` Toffolis from unary iteration over `|r⟩`, `0` copying Toffolis). -/
@[expose] def phaseCopyStep (N k_r : ℕ) (hasCtrl : Bool) :
    AdaptiveCircuit (QromLayout.width N 0 1 k_r hasCtrl) :=
  uncontrolledUnaryIterPos (QromLayout.rAddr N 0 1 k_r hasCtrl)
    ((QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1))
    (phaseCopyBody N k_r hasCtrl)

/-- Complete measurement-based uncomputation (phase lookup) circuit of Section 2.2 (`main.tex:241`),
using `λ' - 1` dirty qubits and `2 ⌈N / λ'⌉ + 2 λ' - 6` Toffoli gates. -/
@[expose] def phaseLookupCircuit {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool) :
    AdaptiveCircuit (QromLayout.width N 0 1 k_r hasCtrl) :=
  runSel N 0 1 k_r hasCtrl (phaseSel1Body g k_r hasCtrl) ++
  phaseCopyStep N k_r hasCtrl ++
  runSel N 0 1 k_r hasCtrl (phaseSel2Body g k_r hasCtrl) ++
  phaseCopyStep N k_r hasCtrl

private theorem toffoliCount_phaseCopyStep (N k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    toffoliCount (phaseCopyStep N k_r hasCtrl) = 2 ^ k_r - 2 := by
  have hanc : (QromLayout.rAddr N 0 1 k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    have := le_cleanAncillaCount N k_r; omega
  have hR : ∀ u ∈ QromLayout.rAddr N 0 1 k_r hasCtrl ++
      (QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1),
      u ∈ QromLayout.copyReserved N 0 1 k_r hasCtrl := by
    intro u hu
    rw [List.mem_append] at hu
    rw [QromLayout.mem_copyReserved_iff]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  have hc := toffoliCount_uncontrolledUnaryIterPos (R := QromLayout.copyReserved N 0 1 k_r hasCtrl)
    (QromLayout.rAddr N 0 1 k_r hasCtrl)
    ((QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1))
    (phaseCopyBody N k_r hasCtrl) (fun _ ↦ 0) (by simp [hkr]) hanc
    (QromLayout.nodup_rAddr_copyAncs N 0 1 k_r hasCtrl) hR
    (fun r _ _ w _ ↦ by
      unfold phaseCopyBody
      by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
      · simp only [hr, and_self, ↓reduceDIte]
        split_ifs <;> simp
      · simp [hr])
  unfold phaseCopyStep
  simpa using hc

/-- Exact Toffoli gate count of `phaseLookupCircuit`. -/
theorem toffoliCount_phaseLookupCircuit {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool)
    (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    toffoliCount (phaseLookupCircuit g k_r hasCtrl) =
      2 * (if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2) + 2 * (2 ^ k_r - 2) := by
  unfold phaseLookupCircuit
  have h1 : toffoliCount (runSel N 0 1 k_r hasCtrl (phaseSel1Body g k_r hasCtrl)) =
      if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2 :=
    toffoliCount_runSel_zero _ hN fun q w ↦ by
      unfold phaseSel1Body; split_ifs <;> simp
  have h2 : toffoliCount (runSel N 0 1 k_r hasCtrl (phaseSel2Body g k_r hasCtrl)) =
      if hasCtrl then numBlocks N k_r - 1 else numBlocks N k_r - 2 :=
    toffoliCount_runSel_zero _ hN fun q w ↦ toffoliCount_cnotList w _
  simp only [toffoliCount_append, h1, h2, toffoliCount_phaseCopyStep N k_r hasCtrl hkr]
  omega

private theorem realizesOn_phaseSel1 {N : ℕ} (g : Fin N → Bool) (k_r : ℕ) (hasCtrl : Bool)
    (hN : 2 ^ k_r < N) :
    RealizesOn (runSel N 0 1 k_r hasCtrl (phaseSel1Body g k_r hasCtrl))
      (fun x ↦ (∀ a ∈ QromLayout.cleanAncs N 0 1 k_r hasCtrl, x a = false) ∧
        (effCtrl N 0 1 k_r hasCtrl x = true →
          natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl) < numBlocks N k_r))
      (fun x ↦
        if effCtrl N 0 1 k_r hasCtrl x = true ∧
            gBit g (natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl) * 2 ^ k_r) = true
        then (-1 : ℂ) else 1)
      (fun x i ↦
        if effCtrl N 0 1 k_r hasCtrl x = true ∧
            i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl))
        then !x i else x i) := by
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hQpow : numBlocks N k_r ≤ 2 ^ quotientBits N k_r := numBlocks_le_two_pow_quotientBits N k_r
  set R := QromLayout.selReserved N 0 1 k_r hasCtrl
  have hdisj : ∀ q, ∀ t ∈ phaseDirtyTargets g k_r hasCtrl q, t ∉ R := by
    intro q t ht hR
    obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ (by omega) t).mp ht
    rw [QromLayout.mem_selReserved_iff] at hR
    rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
      QromLayout.rStart_eq_quotientBits] at h1
    omega
  have hSpec : UnaryBodySpec R (phaseSel1Body g k_r hasCtrl) (fun _ ↦ True)
      (fun q _ ↦ if gBit g (q * 2 ^ k_r) then (-1 : ℂ) else 1)
      (fun q x i ↦ if i ∈ phaseDirtyTargets g k_r hasCtrl q then !x i else x i)
      0 (numBlocks N k_r) := {
    inv_congr := fun _ _ _ _ ↦ trivial
    phase_congr := fun _ _ _ _ _ _ ↦ rfl
    act_mem := fun q _ _ x _ i hi ↦ by
      have hni : i ∉ phaseDirtyTargets g k_r hasCtrl q := fun h ↦ hdisj q i h hi
      simp [hni]
    act_congr := fun q _ _ x y hxy i hi ↦ by
      by_cases ht : i ∈ phaseDirtyTargets g k_r hasCtrl q <;> simp [ht, hxy i hi]
    act_inv := fun _ _ _ _ _ ↦ trivial
    realizes := fun q _ _ w hw ↦ by
      unfold phaseSel1Body
      have hnw : w ∉ phaseDirtyTargets g k_r hasCtrl q := fun h ↦ hdisj q w h hw
      have hZ : RealizesOn (if gBit g (q * 2 ^ k_r) then [.z w] else []) (fun _ ↦ True)
          (fun x ↦ if x w then (if gBit g (q * 2 ^ k_r) then (-1 : ℂ) else 1) else 1) id := by
        cases hg : gBit g (q * 2 ^ k_r)
        · refine (realizesOn_nil _).congr (fun x _ ↦ by simp) (fun _ _ ↦ rfl)
        · refine (realizesOn_z w _).congr (fun x _ ↦ by simp) (fun _ _ ↦ rfl)
      have hC := realizesOn_cnotList w (phaseDirtyTargets g k_r hasCtrl q) hnw
        (nodup_selDirtyTargets hasCtrl _ _ (by omega)) (fun _ ↦ True)
      refine (hZ.append hC (fun _ _ ↦ trivial)).congr (fun x _ ↦ by simp) (fun x _ ↦ ?_)
      funext i
      cases hxw : x w <;> by_cases hit : i ∈ phaseDirtyTargets g k_r hasCtrl q <;> simp [hxw, hit]
  }
  cases hasCtrl
  · rw [runSel_false]
    have hanc : Nat.clog 2 (numBlocks N k_r) - 1 ≤
        (QromLayout.cleanAncs N 0 1 k_r false).length := by
      rw [QromLayout.length_cleanAncs, ← quotientBits_eq_clog]
      have := quotientBits_le_cleanAncillaCount N k_r; omega
    have hR : ∀ u ∈ QromLayout.qAddr N 0 1 k_r false ++ QromLayout.cleanAncs N 0 1 k_r false,
        u ∈ R := by
      intro u hu
      rw [List.mem_append] at hu
      rw [QromLayout.mem_selReserved_iff]
      rcases hu with hq | ha
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hrun := realizesOn_uncontrolledUnaryIter 0 (numBlocks N k_r)
      (QromLayout.qAddr N 0 1 k_r false) (QromLayout.cleanAncs N 0 1 k_r false)
      (phaseSel1Body g k_r false) (fun _ ↦ True)
      (fun q _ ↦ if gBit g (q * 2 ^ k_r) then (-1 : ℂ) else 1)
      (fun q x i ↦ if i ∈ phaseDirtyTargets g k_r false q then !x i else x i)
      (by simpa using hSpec) hQ2 (by simpa using hQpow) hanc
      (QromLayout.nodup_qAddr_cleanAncs N 0 1 k_r false) hR
    refine (hrun.mono fun x hx ↦ ⟨trivial, hx.1, hx.2 rfl⟩).congr ?_ ?_
    · intro x _; simp [effCtrl_false]
    · intro x _; funext i; simp [effCtrl_false]
  · rw [runSel_true]
    have hanc : Nat.clog 2 (numBlocks N k_r) ≤ (QromLayout.cleanAncs N 0 1 k_r true).length := by
      rw [QromLayout.length_cleanAncs, ← quotientBits_eq_clog]
      exact quotientBits_le_cleanAncillaCount N k_r
    have hR : ∀ u ∈ QromLayout.ctrlWire N 0 1 k_r :: QromLayout.qAddr N 0 1 k_r true ++
        QromLayout.cleanAncs N 0 1 k_r true, u ∈ R := by
      intro u hu
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
      rw [QromLayout.mem_selReserved_iff]
      rcases hu with rfl | hq | ha
      · exact Or.inr (by simp [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add])
      · exact Or.inl (QromLayout.mem_qAddr_val hq)
      · exact Or.inr (QromLayout.mem_cleanAncs_val ha).1
    have hrun := realizesOn_controlledUnaryIter 0 (numBlocks N k_r)
      (QromLayout.ctrlWire N 0 1 k_r) (QromLayout.qAddr N 0 1 k_r true)
      (QromLayout.cleanAncs N 0 1 k_r true) (phaseSel1Body g k_r true) (fun _ ↦ True)
      (fun q _ ↦ if gBit g (q * 2 ^ k_r) then (-1 : ℂ) else 1)
      (fun q x i ↦ if i ∈ phaseDirtyTargets g k_r true q then !x i else x i)
      (by simpa using hSpec) (by omega) (by simpa using hQpow) hanc
      (QromLayout.nodup_ctrl_qAddr_cleanAncs N 0 1 k_r) hR
    refine (hrun.mono fun x hx ↦ ⟨trivial, hx.1, hx.2⟩).congr ?_ ?_
    · intro x _
      simp only [effCtrl_true, zero_add]
      by_cases hctrl : x (QromLayout.ctrlWire N 0 1 k_r) = true <;> simp [hctrl]
    · intro x _
      funext i
      simp only [effCtrl_true, zero_add]
      by_cases hctrl : x (QromLayout.ctrlWire N 0 1 k_r) = true <;> simp [hctrl]

private theorem realizesOn_phaseCopyStep (N k_r : ℕ) (hasCtrl : Bool) (hkr : 1 ≤ k_r) :
    RealizesOn (phaseCopyStep N k_r hasCtrl)
      (fun x ↦ ∀ a ∈ (QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1), x a = false)
      (fun x ↦
        let r := natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl)
        if hr : 1 ≤ r ∧ r < 2 ^ k_r then
          if x (QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr.1 hr.2 0 (by omega))
          then (-1 : ℂ) else 1
        else 1) id := by
  set R := QromLayout.copyReserved N 0 1 k_r hasCtrl
  have hanc : (QromLayout.rAddr N 0 1 k_r hasCtrl).length - 1 ≤
      ((QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1)).length := by
    simp only [QromLayout.length_rAddr, List.length_take, QromLayout.length_cleanAncs]
    have := le_cleanAncillaCount N k_r; omega
  have hR : ∀ u ∈ QromLayout.rAddr N 0 1 k_r hasCtrl ++
      (QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1), u ∈ R := by
    intro u hu
    rw [List.mem_append] at hu
    rw [QromLayout.mem_copyReserved_iff]
    rcases hu with hr | ha
    · exact Or.inl (QromLayout.mem_rAddr_val hr)
    · exact Or.inr (QromLayout.mem_cleanAncs_take_val ha)
  let ph : ℕ → (Fin (QromLayout.width N 0 1 k_r hasCtrl) → Bool) → ℂ := fun r x ↦
    if hr : 1 ≤ r ∧ r < 2 ^ k_r then
      if x (QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr.1 hr.2 0 (by omega)) then (-1 : ℂ) else 1
    else 1
  have hSpec : UnaryBodySpec R (phaseCopyBody N k_r hasCtrl) (fun _ ↦ True) ph (fun _ ↦ id)
      1 (2 ^ (QromLayout.rAddr N 0 1 k_r hasCtrl).length) := {
    inv_congr := fun _ _ _ _ ↦ trivial
    phase_congr := fun r _ _ x y hxy ↦ by
      simp only [ph]
      by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
      · simp only [hr, and_self, ↓reduceDIte]
        have hd_notR : QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr.1 hr.2 0 (by omega) ∉ R :=
          fun h ↦ (copyReserved_disjoint_out_dirty h).2 r hr.1 hr.2 0 (by omega) rfl
        rw [hxy _ hd_notR]
      · simp only [hr, ↓reduceDIte]
    act_mem := fun _ _ _ _ _ _ _ ↦ rfl
    act_congr := fun _ _ _ _ _ hxy i hi ↦ hxy i hi
    act_inv := fun _ _ _ _ _ ↦ trivial
    realizes := fun r hr1 hr2 w hw ↦ by
      simp only [QromLayout.length_rAddr] at hr2
      unfold phaseCopyBody
      have hwd : w ≠ QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr1 hr2 0 (by omega) :=
        (copyReserved_disjoint_out_dirty hw).2 r hr1 hr2 0 (by omega)
      simp only [hr1, hr2, and_self, ↓reduceDIte]
      have hite : (if h : w ≠ QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr1 hr2 0 (by omega) then
            [AdaptiveOp.cz w (QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr1 hr2 0 (by omega)) h]
          else []) =
          [.cz w (QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr1 hr2 0 (by omega)) hwd] := by
        split_ifs; rfl
      rw [hite]
      refine (realizesOn_cz w _ hwd (fun _ ↦ True)).congr (fun x _ ↦ ?_) (fun x _ ↦ by simp)
      simp only [ph, hr1, hr2, and_self, ↓reduceDIte]
      cases x w <;> cases x (QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr1 hr2 0 (by omega)) <;> simp
  }
  have hrun := realizesOn_uncontrolledUnaryIterPos (QromLayout.rAddr N 0 1 k_r hasCtrl)
    ((QromLayout.cleanAncs N 0 1 k_r hasCtrl).take (k_r - 1)) (phaseCopyBody N k_r hasCtrl)
    (fun _ ↦ True) ph (fun _ ↦ id) hSpec (by simp [hkr]) hanc
    (QromLayout.nodup_rAddr_copyAncs N 0 1 k_r hasCtrl) hR
  refine (hrun.mono fun x hx ↦ ⟨trivial, hx⟩).congr ?_ (fun x _ ↦ by simp)
  intro x _
  have hrlt : natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) < 2 ^ k_r := by
    simpa using natOfMSB_lt x (QromLayout.rAddr N 0 1 k_r hasCtrl)
  by_cases hpos : 0 < natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl)
  · have hr1 : 1 ≤ natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) := by omega
    simp [hpos, ph, hrlt, hr1]
  · have hr0 : ¬ (1 ≤ natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) ∧
        natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) < 2 ^ k_r) := by omega
    simp [hpos, hr0]

/-- **Section 2.2 measurement-based uncomputation (`main.tex:241`)**:
For any 1-bit phase function `g : Fin N → Bool` and power-of-two `λ' = 2 ^ k_r` with `1 < λ' < N`,
`phaseLookupCircuit g k_r hasCtrl` implements the diagonal phase oracle
`|x⟩|φ⟩|0⟩ ↦ (-1)^{g(x)} |x⟩|φ⟩|0⟩` (controlled on `ctrlWire` if `hasCtrl = true`), restoring
all address, dirty (`λ' - 1` qubits), and clean ancilla qubits identically, with Toffoli cost
`≤ 2 ⌈N / λ'⌉ + 2 λ' - 6` (exact `=` when `hasCtrl = true`). -/
theorem phase_lookup_uncomputation {N k_r : ℕ} (g : Fin N → Bool) (hasCtrl : Bool)
    (hkr : 1 ≤ k_r) (hN : 2 ^ k_r < N) :
    let C := phaseLookupCircuit g k_r hasCtrl
    (toffoliCount C : ℤ) ≤ 2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (2 ^ k_r : ℕ) - 6 ∧
    (hasCtrl = true →
      (toffoliCount C : ℤ) = 2 * (ceilDiv N (2 ^ k_r) : ℤ) + 2 * (2 ^ k_r : ℕ) - 6) ∧
    dirtyAncillaCount 1 k_r = 2 ^ k_r - 1 ∧
    RealizesOn C (ValidQromInput N 0 1 k_r hasCtrl)
      (fun x ↦ if effCtrl N 0 1 k_r hasCtrl x = true ∧
          gBit g (natOfMSB x (QromLayout.fullAddr N 0 1 k_r hasCtrl)) = true
        then (-1 : ℂ) else 1) id := by
  have hQ2 : 2 ≤ numBlocks N k_r := two_le_numBlocks hN
  have hpow2 : 2 ≤ 2 ^ k_r := Nat.le_self_pow (by omega) 2
  refine ⟨?_, ?_, by simp [dirtyAncillaCount_eq_mul], ?_⟩
  · rw [toffoliCount_phaseLookupCircuit g k_r hasCtrl hkr hN]
    rw [numBlocks_eq_ceilDiv] at hQ2 ⊢
    cases hasCtrl <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · rintro rfl
    rw [toffoliCount_phaseLookupCircuit g k_r true hkr hN]
    rw [numBlocks_eq_ceilDiv] at hQ2 ⊢
    simp only [ite_true]
    omega
  · unfold phaseLookupCircuit
    have hdisj : ∀ q, ∀ t ∈ phaseDirtyTargets g k_r hasCtrl q,
        t ∉ QromLayout.selReserved N 0 1 k_r hasCtrl := by
      intro q t ht hR
      obtain ⟨⟨h1, h2⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ (by omega) t).mp ht
      rw [QromLayout.mem_selReserved_iff] at hR
      rw [QromLayout.dirtyStart_eq_outStart_add, QromLayout.outStart_eq_rStart_add,
        QromLayout.rStart_eq_quotientBits] at h1
      omega
    have hS1 := realizesOn_phaseSel1 g k_r hasCtrl hN
    have hP1 := realizesOn_phaseCopyStep N k_r hasCtrl hkr
    have hS2 := realizesOn_runSel_targets (N := N) (b := 0) (μ := 1) (k_r := k_r) hasCtrl hN
      (phaseDirtyTargets g k_r hasCtrl)
      (fun q ↦ nodup_selDirtyTargets hasCtrl _ _ (by omega)) hdisj
    have hP2 := realizesOn_phaseCopyStep N k_r hasCtrl hkr
    have h12 := hS1.append hP1 (fun x hx a ha ↦ by
      have ha_mem := List.mem_of_mem_take ha
      have h1 := QromLayout.mem_cleanAncs_val ha_mem
      have hnotT : ∀ q, a ∉ phaseDirtyTargets g k_r hasCtrl q := fun q h ↦
        hdisj q a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
      simp only [hnotT, and_false, ite_false]
      exact hx.1 a ha_mem)
    have h123 := h12.append hS2 (fun x hx ↦ by
      refine ⟨fun a ha ↦ ?_, fun hen ↦ ?_⟩
      · have h1 := QromLayout.mem_cleanAncs_val ha
        have hnotT : ∀ q, a ∉ phaseDirtyTargets g k_r hasCtrl q := fun q h ↦
          hdisj q a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
        simp only [Function.comp_apply, id_eq, hnotT, and_false, ite_false]
        exact hx.1 a ha
      · have hq_eq : natOfMSB (fun i ↦ if effCtrl N 0 1 k_r hasCtrl x = true ∧
            i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl))
            then !x i else x i) (QromLayout.qAddr N 0 1 k_r hasCtrl) =
            natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl) :=
          natOfMSB_congr fun u hu ↦ by
            have hnotT : ∀ q, u ∉ phaseDirtyTargets g k_r hasCtrl q := fun q h ↦
              hdisj q u h
                ((QromLayout.mem_selReserved_iff ..).mpr (Or.inl (QromLayout.mem_qAddr_val hu)))
            simp [hnotT]
        have hen_eq : effCtrl N 0 1 k_r hasCtrl (fun i ↦ if effCtrl N 0 1 k_r hasCtrl x = true ∧
            i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl))
            then !x i else x i) = effCtrl N 0 1 k_r hasCtrl x := by
          cases hasCtrl
          · rfl
          · have hnotT : ∀ q, QromLayout.ctrlWire N 0 1 k_r ∉ phaseDirtyTargets g k_r true q :=
              fun q h ↦ hdisj q _ h ((QromLayout.mem_selReserved_iff ..).mpr
                (Or.inr (by simp [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add])))
            simp [effCtrl_true, hnotT]
        simp only [Function.comp_apply, id_eq, hq_eq]
        exact hx.2 (by simpa [Function.comp_apply, id_eq, hen_eq] using hen))
    have h1234 := h123.append hP2 (fun x hx a ha ↦ by
      have ha_mem := List.mem_of_mem_take ha
      have h1 := QromLayout.mem_cleanAncs_val ha_mem
      have hnotT : ∀ q, a ∉ phaseDirtyTargets g k_r hasCtrl q := fun q h ↦
        hdisj q a h ((QromLayout.mem_selReserved_iff ..).mpr (Or.inr h1.1))
      simp only [Function.comp_apply, id_eq, hnotT, and_false, ite_false]
      exact hx.1 a ha_mem)
    refine (h1234.mono fun x hx ↦ ⟨fun a ha ↦ by
      rw [QromLayout.cleanAncs_eq_ofFn, List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hx.2.2 i, fun _ ↦ by
      have hfull := hx.1
      rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr] at hfull
      have hdiv : natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl) =
          (natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl) * 2 ^ k_r +
            natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl)) / 2 ^ k_r := by
        have hrlt : natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) < 2 ^ k_r := by
          simpa using natOfMSB_lt x (QromLayout.rAddr N 0 1 k_r hasCtrl)
        rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrlt, add_zero]
      rw [hdiv]
      exact div_lt_numBlocks hfull⟩).congr ?_ ?_
    · intro x _
      set q := natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl)
      set r := natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl)
      set en := effCtrl N 0 1 k_r hasCtrl x
      set y₁ : Fin (QromLayout.width N 0 1 k_r hasCtrl) → Bool := fun i ↦
        if en = true ∧ i ∈ phaseDirtyTargets g k_r hasCtrl q then !x i else x i
      have hq1 : natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl) = q :=
        natOfMSB_congr fun u hu ↦ by
          have hnotT : u ∉ phaseDirtyTargets g k_r hasCtrl q := fun h ↦
            hdisj q u h ((QromLayout.mem_selReserved_iff ..).mpr
              (Or.inl (QromLayout.mem_qAddr_val hu)))
          simp [y₁, hnotT]
      have hr1 : natOfMSB y₁ (QromLayout.rAddr N 0 1 k_r hasCtrl) = r :=
        natOfMSB_congr fun u hu ↦ by
          have hru := QromLayout.mem_rAddr_val hu
          have hnotT : u ∉ phaseDirtyTargets g k_r hasCtrl q := fun h ↦ by
            obtain ⟨⟨h1, _⟩, _⟩ := (mem_selDirtyTargets_iff hasCtrl _ _ (by omega) u).mp h
            rw [QromLayout.dirtyStart_eq_outStart_add] at h1
            omega
          simp [y₁, hnotT]
      have hen1 : effCtrl N 0 1 k_r hasCtrl y₁ = en := by
        cases hasCtrl
        · rfl
        · have hnotT : QromLayout.ctrlWire N 0 1 k_r ∉ phaseDirtyTargets g k_r true q := fun h ↦
            hdisj q _ h ((QromLayout.mem_selReserved_iff ..).mpr
              (Or.inr (by simp [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add])))
          simp [effCtrl_true, y₁, hnotT, en]
      have hy2_eq : (fun i ↦ if effCtrl N 0 1 k_r hasCtrl y₁ = true ∧
          i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl))
          then !y₁ i else y₁ i) = x := by
        funext i
        simp only [hen1, hq1, y₁]
        by_cases h : en = true ∧ i ∈ phaseDirtyTargets g k_r hasCtrl q <;> simp [h]
      have hy2_apply : ∀ i, (if effCtrl N 0 1 k_r hasCtrl y₁ = true ∧
          i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl))
          then !y₁ i else y₁ i) = x i := fun i ↦ congrFun hy2_eq i
      have haddr : natOfMSB x (QromLayout.fullAddr N 0 1 k_r hasCtrl) = q * 2 ^ k_r + r := by
        rw [QromLayout.fullAddr_eq_append, natOfMSB_append, QromLayout.length_rAddr]
      change (if en = true ∧ gBit g (q * 2 ^ k_r) = true then (-1 : ℂ) else 1) *
        (let r' := natOfMSB y₁ (QromLayout.rAddr N 0 1 k_r hasCtrl)
         if hr : 1 ≤ r' ∧ r' < 2 ^ k_r then
           if y₁ (QromLayout.dirtyWire N 0 1 k_r hasCtrl r' hr.1 hr.2 0 (by omega)) then -1 else 1
         else 1) * 1 *
        (let r'' := natOfMSB (fun i ↦ if effCtrl N 0 1 k_r hasCtrl y₁ = true ∧
            i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl))
            then !y₁ i else y₁ i) (QromLayout.rAddr N 0 1 k_r hasCtrl)
         if hr : 1 ≤ r'' ∧ r'' < 2 ^ k_r then
           if (fun i ↦ if effCtrl N 0 1 k_r hasCtrl y₁ = true ∧
              i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl))
              then !y₁ i else y₁ i)
              (QromLayout.dirtyWire N 0 1 k_r hasCtrl r'' hr.1 hr.2 0 (by omega)) then -1 else 1
         else 1) =
        if en = true ∧ gBit g (natOfMSB x (QromLayout.fullAddr N 0 1 k_r hasCtrl)) = true
        then -1 else 1
      simp only [mul_one, hr1, hy2_apply, haddr]
      by_cases hr : 1 ≤ r ∧ r < 2 ^ k_r
      · simp only [hr, and_self, ↓reduceDIte]
        set dw := QromLayout.dirtyWire N 0 1 k_r hasCtrl r hr.1 hr.2 0 (by omega)
        have hdw_mem : dw ∈ phaseDirtyTargets g k_r hasCtrl q ↔ gDiff g k_r q r = true := by
          unfold phaseDirtyTargets
          rw [mem_selDirtyTargets_iff hasCtrl _ _ (by omega)]
          have hrange : QromLayout.dirtyStart N 0 k_r ≤ dw.val ∧
              dw.val < QromLayout.ancStart N 0 1 k_r := by
            simp only [dw, QromLayout.val_dirtyWire, QromLayout.ancStart_eq_dirtyStart_add,
              dirtyAncillaCount_eq_mul]; omega
          have hoff : dw.val - QromLayout.dirtyStart N 0 k_r = r - 1 := by
            simp only [dw, QromLayout.val_dirtyWire]; omega
          simp [hrange, hoff, Nat.sub_add_cancel hr.1]
        have hy1_dw : y₁ dw = (x dw ^^ (en && gDiff g k_r q r)) := by
          simp only [y₁, hdw_mem]
          cases hen : en <;> cases hd : gDiff g k_r q r <;> cases hxd : x dw <;> rfl
        rw [hy1_dw]
        have hr' : 1 ≤ natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) ∧
            natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) < 2 ^ k_r := hr
        simp only [hr', and_self, ↓reduceDIte]
        change (if en = true ∧ gBit g (q * 2 ^ k_r) = true then (-1 : ℂ) else 1) *
            (if (x dw ^^ (en && gDiff g k_r q r)) = true then -1 else 1) *
            (if x dw = true then -1 else 1) =
          if en = true ∧ gBit g (q * 2 ^ k_r + r) = true then -1 else 1
        cases hen : en <;> cases hg0 : gBit g (q * 2 ^ k_r) <;>
          cases hgr : gBit g (q * 2 ^ k_r + r) <;> cases hxd : x dw <;>
          simp [gDiff, hg0, hgr]
      · have hr0 : r = 0 := by
          have hrlt : r < 2 ^ k_r := by
            simpa [r] using natOfMSB_lt x (QromLayout.rAddr N 0 1 k_r hasCtrl)
          omega
        simp only [↓reduceDIte, mul_one, hr0, add_zero,
          show natOfMSB x (QromLayout.rAddr N 0 1 k_r hasCtrl) = 0 from hr0,
          show ¬ (1 ≤ 0 ∧ 0 < 2 ^ k_r) by omega]
    · intro x _
      set q := natOfMSB x (QromLayout.qAddr N 0 1 k_r hasCtrl)
      set en := effCtrl N 0 1 k_r hasCtrl x
      set y₁ : Fin (QromLayout.width N 0 1 k_r hasCtrl) → Bool := fun i ↦
        if en = true ∧ i ∈ phaseDirtyTargets g k_r hasCtrl q then !x i else x i
      have hq1 : natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl) = q :=
        natOfMSB_congr fun u hu ↦ by
          have hnotT : u ∉ phaseDirtyTargets g k_r hasCtrl q := fun h ↦
            hdisj q u h ((QromLayout.mem_selReserved_iff ..).mpr
              (Or.inl (QromLayout.mem_qAddr_val hu)))
          simp [y₁, hnotT]
      have hen1 : effCtrl N 0 1 k_r hasCtrl y₁ = en := by
        cases hasCtrl
        · rfl
        · have hnotT : QromLayout.ctrlWire N 0 1 k_r ∉ phaseDirtyTargets g k_r true q := fun h ↦
            hdisj q _ h ((QromLayout.mem_selReserved_iff ..).mpr
              (Or.inr (by simp [QromLayout.val_ctrlWire, QromLayout.baseWidth_eq_ancStart_add])))
          simp [effCtrl_true, y₁, hnotT, en]
      funext i
      change (if effCtrl N 0 1 k_r hasCtrl y₁ = true ∧
          i ∈ phaseDirtyTargets g k_r hasCtrl (natOfMSB y₁ (QromLayout.qAddr N 0 1 k_r hasCtrl))
          then !y₁ i else y₁ i) = x i
      simp only [hen1, hq1, y₁]
      by_cases h : en = true ∧ i ∈ phaseDirtyTargets g k_r hasCtrl q <;> simp [h]

end Papers.arxiv_2605_20334
