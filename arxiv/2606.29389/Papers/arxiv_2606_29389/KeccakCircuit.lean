module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Domunco, Andis Draguns, Philip Torr,
   Isaac Robinson, Christian Schroeder de Witt, "Exploring the Cryptographic Limits of
   Transformer Networks", arXiv:2606.29389, https://arxiv.org/abs/2606.29389. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29389.Keccak
import Mathlib.Tactic.Ring

/-!
# Keccak Layered Threshold Circuits and Scaling Laws

This module formalizes Section 4.1 (`subsec:keccak`) and Appendix B (`app:keccak_experiments`)
of Domunco, Draguns, Torr, Robinson, and Schroeder de Witt, *Exploring the Cryptographic Limits
of Transformer Networks* (`arXiv:2606.29389`).

## Main definitions

* `Papers.arxiv_2606_29389.thetaCircuit`, `chiCircuit`, `iotaCircuit`, `iotaCircuitOpt`,
  `keccakRoundCircuit`, `keccakRoundCircuitOpt`, `keccakFCircuit`, `keccakFCircuitOpt`:
  constructive strictly layered threshold circuits implementing Keccak-`f[25 · 2^l]`.
* `Papers.arxiv_2606_29389.keccakSingleBlockCircuit`, `keccakSingleBlockCircuitOpt`:
  single-block Keccak circuits (Section 4.1.2).
* `Papers.arxiv_2606_29389.keccakAbsorbCircuit`:
  arbitrary-length input Keccak circuit (Section 4.1.3).
* `Papers.arxiv_2606_29389.keccakSpongeCircuit`:
  full arbitrary-input, arbitrary-output Keccak sponge circuit (Section 4.1.4).

## Main results

* `Papers.arxiv_2606_29389.depth_keccakSingleBlockCircuit`, `width_keccakSingleBlockCircuit`,
  `keccak_table1_verified`:
  exact single-block scaling laws `6 * nRounds + 2` and `11 * 25 * 2^l` (Eqs. 3–4) and all four
  zero-round-constant deviations in Table 1 (`tab:keccak-pred-vs-obs`).
* `Papers.arxiv_2606_29389.depth_keccakAbsorbCircuit`, `width_keccakAbsorbCircuit`,
  `keccak_table2_verified`:
  exact arbitrary-input scaling laws `2 + nBlocks * (2 + 6 * nRounds)` and
  `11 * 25 * 2^l + p - r` (Eqs. 5–6) and all 12 rows of Table 2.
* `Papers.arxiv_2606_29389.depth_keccakSpongeCircuit`, `width_keccakSpongeCircuit`,
  `keccakSpongeCircuit_width_bound`, `keccakSpongeCircuit_depth_bound_fixed_rounds`,
  `keccakSpongeCircuit_depth_bound_joint`:
  exact and asymptotic full-sponge scaling laws (Eqs. 7–10), together with compiling witnesses
  `keccakSponge_eq7_width_discrepancy` and `keccakSponge_eq10_joint_counterexample`.
-/

public section

namespace Papers.arxiv_2606_29389

open Cslib LayeredThresholdCircuit

/-! ### 1. Helper Transport Lemmas for Dependent Index Rewriting -/

private theorem eval_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (c : LayeredThresholdCircuit n₁ m) (x : BitString n₂) :
    (h ▸ c).eval x = c.eval (x ∘ Fin.cast h) := by
  subst h; rfl

private theorem eval_eqRec_out {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (c : LayeredThresholdCircuit n m₁) (x : BitString n) (j : Fin m₂) :
    (h ▸ c).eval x j = c.eval x (Fin.cast h.symm j) := by
  subst h; rfl

private theorem depth_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂) (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem depth_eqRec_out {n m₁ m₂ : ℕ} (h : m₁ = m₂) (c : LayeredThresholdCircuit n m₁) :
    (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem width_eqRec_in {n₁ n₂ m : ℕ} (h : n₁ = n₂) (c : LayeredThresholdCircuit n₁ m) :
    (h ▸ c).width = c.width := by
  subst h; rfl

private theorem width_eqRec_out {n m₁ m₂ : ℕ} (h : m₁ = m₂) (c : LayeredThresholdCircuit n m₁) :
    (h ▸ c).width = c.width := by
  subst h; rfl

/-! ### 2. Keccak Round Circuits (Section 4.1.2 & Appendix B) -/

/-- The 2-layer `θ` circuit (Appendix B, lines 726–730):
- Layer 1 (width `11 * 25 * 2^l`): 11 count-threshold gates per state bit.
- Layer 2 (width `25 * 2^l`): 1 alternating-sign combining gate per state bit. -/
@[expose]
def thetaCircuit (l : ℕ) : LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  .cons
    ⟨fun idx : Fin (11 * keccakStateBits l) ↦
      let i : Fin (keccakStateBits l) := ⟨idx.val / 11, by omega⟩
      let j : Fin 11 := ⟨idx.val % 11, Nat.mod_lt _ (by decide)⟩
      (IntThresholdGate.ofCountThreshold 11 (j.val + 1)).rewire
        (thetaInputs l (keccakFlatX l i) (keccakFlatY l i) (keccakFlatZ l i))⟩
    (.single ⟨fun i : Fin (keccakStateBits l) ↦
      (⟨fun j : Fin 11 ↦ if j.val % 2 = 0 then 1 else -1, 1⟩ : IntThresholdGate 11).rewire
        (fun j : Fin 11 ↦ ⟨11 * i.val + j.val, by omega⟩)⟩)

/-- `thetaCircuit l` computes `keccakTheta l` identically. -/
@[simp]
theorem eval_thetaCircuit (l : ℕ) (s : BitString (keccakStateBits l)) :
    (thetaCircuit l).eval s = keccakTheta l s := by
  funext i
  let L1 : ThresholdLayer (keccakStateBits l) (11 * keccakStateBits l) :=
    ⟨fun idx : Fin (11 * keccakStateBits l) ↦
      let i' : Fin (keccakStateBits l) := ⟨idx.val / 11, by omega⟩
      let j' : Fin 11 := ⟨idx.val % 11, Nat.mod_lt _ (by decide)⟩
      (IntThresholdGate.ofCountThreshold 11 (j'.val + 1)).rewire
        (thetaInputs l (keccakFlatX l i') (keccakFlatY l i') (keccakFlatZ l i'))⟩
  have hcomp :
      (L1.eval s ∘ fun j : Fin 11 ↦ ⟨11 * i.val + j.val, by omega⟩) =
      fun j : Fin 11 ↦ (IntThresholdGate.ofCountThreshold 11 (j.val + 1)).eval
        (s ∘ thetaInputs l (keccakFlatX l i) (keccakFlatY l i) (keccakFlatZ l i)) := by
    funext j
    simp only [Function.comp_apply, L1, ThresholdLayer.eval_gate, IntThresholdGate.eval_rewire]
    have hdiv : (11 * i.val + j.val) / 11 = i.val := by omega
    have hmod : (11 * i.val + j.val) % 11 = j.val := by omega
    have hi' : (⟨(11 * i.val + j.val) / 11, by omega⟩ : Fin (keccakStateBits l)) = i :=
      Fin.ext hdiv
    simp only [hi', hmod]
  simp only [thetaCircuit, eval_cons, eval_single, ThresholdLayer.eval_gate,
    IntThresholdGate.eval_rewire]
  change (⟨fun j : Fin 11 ↦ if j.val % 2 = 0 then 1 else -1, 1⟩ : IntThresholdGate 11).eval
    (L1.eval s ∘ fun j : Fin 11 ↦ ⟨11 * i.val + j.val, by omega⟩) = _
  rw [hcomp]
  exact eval_xorCircuit 11
    (s ∘ thetaInputs l (keccakFlatX l i) (keccakFlatY l i) (keccakFlatZ l i))

/-- `thetaCircuit l` has exact depth `2`. -/
@[simp]
theorem depth_thetaCircuit (l : ℕ) : (thetaCircuit l).depth = 2 := rfl

/-- `thetaCircuit l` has exact width `11 * (25 * 2^l)`. -/
@[simp]
theorem width_thetaCircuit (l : ℕ) : (thetaCircuit l).width = 11 * keccakStateBits l := by
  simp only [thetaCircuit, width_cons, width_single]
  omega

/-- The 3-layer `χ` circuit (Appendix B, lines 734–739):
- Layer 1 (width `2 * 25 * 2^l`): copy `a[x]` alongside `inhib(a[x+1], a[x+2])`.
- Layers 2–3 (`vecXorCircuit`): 2-layer XOR of the two halves. -/
@[expose]
def chiCircuit (l : ℕ) : LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  .cons
    ⟨Fin.addCases
      (fun i ↦ IntThresholdGate.copy i)
      (fun i ↦
        let x := keccakFlatX l i
        let y := keccakFlatY l i
        let z := keccakFlatZ l i
        let i1 := keccakFlatIdx l ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ y z
        let i2 := keccakFlatIdx l ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ y z
        IntThresholdGate.inhib i1 i2)⟩
    (vecXorCircuit (keccakStateBits l))

/-- `chiCircuit l` computes `keccakChi l` identically. -/
@[simp]
theorem eval_chiCircuit (l : ℕ) (s : BitString (keccakStateBits l)) :
    (chiCircuit l).eval s = keccakChi l s := by
  have hlayer1 :
      (⟨Fin.addCases
        (fun i ↦ IntThresholdGate.copy i)
        (fun i ↦
          let x := keccakFlatX l i
          let y := keccakFlatY l i
          let z := keccakFlatZ l i
          let i1 := keccakFlatIdx l ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ y z
          let i2 := keccakFlatIdx l ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ y z
          IntThresholdGate.inhib i1 i2)⟩ :
        ThresholdLayer (keccakStateBits l) (keccakStateBits l + keccakStateBits l)).eval s =
      Fin.append s (fun i ↦
        let x := keccakFlatX l i
        let y := keccakFlatY l i
        let z := keccakFlatZ l i
        let i1 := keccakFlatIdx l ⟨(x.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ y z
        let i2 := keccakFlatIdx l ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩ y z
        !(s i1) && s i2) := by
    funext j
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simp only [ThresholdLayer.eval_gate, Fin.addCases_left, Fin.append_left,
        IntThresholdGate.eval_copy]
    · simp only [ThresholdLayer.eval_gate, Fin.addCases_right, Fin.append_right,
        IntThresholdGate.eval_inhib]
  unfold chiCircuit
  rw [eval_cons, hlayer1, eval_vecXorCircuit]
  rfl

/-- `chiCircuit l` has exact depth `3`. -/
@[simp]
theorem depth_chiCircuit (l : ℕ) : (chiCircuit l).depth = 3 := rfl

/-- `chiCircuit l` has exact width `2 * (25 * 2^l)`. -/
@[simp]
theorem width_chiCircuit (l : ℕ) : (chiCircuit l).width = 2 * keccakStateBits l := by
  simp only [chiCircuit, width_cons, width_vecXorCircuit]
  omega

/-- The 1-layer `ι` circuit hardwiring round constant `RC[ir]` into each gate
(Appendix B, lines 741–742). -/
@[expose]
def iotaCircuit (l ir : ℕ) : LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  .single ⟨fun i ↦ IntThresholdGate.xorConst i (keccakRCBit l ir i)⟩

/-- `iotaCircuit l ir` computes `keccakIota l ir` identically. -/
@[simp]
theorem eval_iotaCircuit (l ir : ℕ) (s : BitString (keccakStateBits l)) :
    (iotaCircuit l ir).eval s = keccakIota l ir s := by
  funext i
  rw [keccakIota_bit]
  simp only [iotaCircuit, eval_single, ThresholdLayer.eval_gate, IntThresholdGate.eval_xorConst]

/-- `iotaCircuit l ir` has exact depth `1`. -/
@[simp]
theorem depth_iotaCircuit (l ir : ℕ) : (iotaCircuit l ir).depth = 1 := rfl

/-- `iotaCircuit l ir` has exact width `25 * 2^l`. -/
@[simp]
theorem width_iotaCircuit (l ir : ℕ) : (iotaCircuit l ir).width = keccakStateBits l := by
  simp [iotaCircuit]

/-- Compiler-optimized `ι` circuit omitting the layer when `RC[ir] = 0`
(Appendix B, lines 743–744; Table 1). -/
@[expose]
def iotaCircuitOpt (l ir : ℕ) : LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  if keccakIsZeroRC l ir then .nil (keccakStateBits l) else iotaCircuit l ir

/-- Omitting `ι` when `RC[ir] = 0` preserves exact round-constant semantics. -/
@[simp]
theorem eval_iotaCircuitOpt (l ir : ℕ) (s : BitString (keccakStateBits l)) :
    (iotaCircuitOpt l ir).eval s = keccakIota l ir s := by
  unfold iotaCircuitOpt
  split_ifs with h
  · funext i
    have hzero := (keccakIsZeroRC_eq_true_iff l ir).1 h i
    rw [eval_nil, keccakIota_bit, hzero, Bool.xor_false]
  · exact eval_iotaCircuit l ir s

/-- Depth of `iotaCircuitOpt l ir` is `0` when `RC[ir] = 0` and `1` otherwise. -/
@[simp]
theorem depth_iotaCircuitOpt (l ir : ℕ) :
    (iotaCircuitOpt l ir).depth = if keccakIsZeroRC l ir then 0 else 1 := by
  unfold iotaCircuitOpt
  split_ifs <;> rfl

/-- Complete 6-layer Keccak round circuit implementing `ι ∘ χ ∘ π ∘ ρ ∘ θ` with zero-layer
wiring for `ρ` and `π` (Section 4.1.2 & Appendix B). -/
@[expose]
def keccakRoundCircuit (l ir : ℕ) :
    LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  (thetaCircuit l).append
    (((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)).append (iotaCircuit l ir))

/-- Structural decomposition of `keccakRoundCircuit l ir`. -/
theorem keccakRoundCircuit_eq (l ir : ℕ) :
    keccakRoundCircuit l ir =
      (thetaCircuit l).append
        (((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)).append (iotaCircuit l ir)) :=
  rfl

/-- `keccakRoundCircuit l ir` computes `keccakRound l ir` identically. -/
@[simp]
theorem eval_keccakRoundCircuit (l ir : ℕ) (s : BitString (keccakStateBits l)) :
    (keccakRoundCircuit l ir).eval s = keccakRound l ir s := by
  rw [keccakRound_eq_comp]
  simp only [keccakRoundCircuit, eval_append, eval_thetaCircuit, eval_rewireInput, eval_chiCircuit,
    eval_iotaCircuit, keccakPi_keccakRho]

/-- Every Keccak round circuit has exact depth `6` (`θ: 2`, `ρ,π: 0`, `χ: 3`, `ι: 1`). -/
@[simp]
theorem depth_keccakRoundCircuit (l ir : ℕ) : (keccakRoundCircuit l ir).depth = 6 := rfl

/-- Every Keccak round circuit has exact width `11 * 25 * 2^l`. -/
@[simp]
theorem width_keccakRoundCircuit (l ir : ℕ) :
    (keccakRoundCircuit l ir).width = 11 * keccakStateBits l := by
  simp only [keccakRoundCircuit, width_append, width_thetaCircuit, width_rewireInput,
    width_chiCircuit, width_iotaCircuit]
  omega

/-- Compiler-optimized Keccak round circuit omitting `ι` whenever `RC[ir] = 0`. -/
@[expose]
def keccakRoundCircuitOpt (l ir : ℕ) :
    LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l) :=
  (thetaCircuit l).append
    (((chiCircuit l).rewireInput (keccakRhoPiSource l) (by simp)).append (iotaCircuitOpt l ir))

/-- `keccakRoundCircuitOpt l ir` computes `keccakRound l ir` identically. -/
@[simp]
theorem eval_keccakRoundCircuitOpt (l ir : ℕ) (s : BitString (keccakStateBits l)) :
    (keccakRoundCircuitOpt l ir).eval s = keccakRound l ir s := by
  rw [keccakRound_eq_comp]
  simp only [keccakRoundCircuitOpt, eval_append, eval_thetaCircuit, eval_rewireInput,
    eval_chiCircuit, eval_iotaCircuitOpt, keccakPi_keccakRho]

/-- Depth of `keccakRoundCircuitOpt l ir` is `5` if `RC[ir] = 0` and `6` otherwise. -/
theorem depth_keccakRoundCircuitOpt (l ir : ℕ) :
    (keccakRoundCircuitOpt l ir).depth = 6 - (if keccakIsZeroRC l ir then 1 else 0) := by
  simp only [keccakRoundCircuitOpt, depth_append, depth_thetaCircuit, depth_rewireInput,
    depth_chiCircuit, depth_iotaCircuitOpt]
  split_ifs <;> rfl

/-- Full `nRounds`-round Keccak-`f` permutation circuit. -/
@[expose]
def keccakFCircuit (l : ℕ) :
    ℕ → LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l)
  | 0 => .nil (keccakStateBits l)
  | n + 1 => (keccakFCircuit l n).append (keccakRoundCircuit l n)

/-- `keccakFCircuit l nRounds` computes `keccakF l nRounds` identically. -/
@[simp]
theorem eval_keccakFCircuit (l nRounds : ℕ) (s : BitString (keccakStateBits l)) :
    (keccakFCircuit l nRounds).eval s = keccakF l nRounds s := by
  induction nRounds with
  | zero => rfl
  | succ n ih =>
    rw [keccakFCircuit, eval_append, ih, eval_keccakRoundCircuit, keccakF_succ]

/-- Exact depth of `keccakFCircuit l nRounds` is `6 * nRounds`. -/
@[simp]
theorem depth_keccakFCircuit (l nRounds : ℕ) :
    (keccakFCircuit l nRounds).depth = 6 * nRounds := by
  induction nRounds with
  | zero => rfl
  | succ n ih =>
    simp only [keccakFCircuit, depth_append, depth_keccakRoundCircuit, ih]
    ring

/-- Exact width of `keccakFCircuit l nRounds` for `1 ≤ nRounds` is `11 * 25 * 2^l`. -/
theorem width_keccakFCircuit {l nRounds : ℕ} (hn : 1 ≤ nRounds) :
    (keccakFCircuit l nRounds).width = 11 * keccakStateBits l := by
  induction nRounds with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [keccakFCircuit]
    | succ m =>
      rw [keccakFCircuit, width_append, ih (by omega), width_keccakRoundCircuit, max_self]

/-- Upper bound `(keccakFCircuit l nRounds).width ≤ 11 * 25 * 2^l` for all `nRounds`. -/
theorem width_keccakFCircuit_le (l nRounds : ℕ) :
    (keccakFCircuit l nRounds).width ≤ 11 * keccakStateBits l := by
  cases nRounds with
  | zero => exact Nat.zero_le _
  | succ n => exact (width_keccakFCircuit (Nat.succ_pos n)).le

/-- Compiler-optimized `nRounds`-round Keccak-`f` circuit omitting zero-constant `ι` layers. -/
@[expose]
def keccakFCircuitOpt (l : ℕ) :
    ℕ → LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l)
  | 0 => .nil (keccakStateBits l)
  | n + 1 => (keccakFCircuitOpt l n).append (keccakRoundCircuitOpt l n)

/-- `keccakFCircuitOpt l nRounds` computes `keccakF l nRounds` identically. -/
@[simp]
theorem eval_keccakFCircuitOpt (l nRounds : ℕ) (s : BitString (keccakStateBits l)) :
    (keccakFCircuitOpt l nRounds).eval s = keccakF l nRounds s := by
  induction nRounds with
  | zero => rfl
  | succ n ih =>
    rw [keccakFCircuitOpt, eval_append, ih, eval_keccakRoundCircuitOpt, keccakF_succ]

/-- Exact depth of the compiler-optimized `nRounds`-round Keccak-`f` circuit is
`6 * nRounds - zeroRCCount l nRounds`. -/
theorem depth_keccakFCircuitOpt (l nRounds : ℕ) :
    (keccakFCircuitOpt l nRounds).depth = 6 * nRounds - zeroRCCount l nRounds := by
  induction nRounds with
  | zero => rfl
  | succ n ih =>
    have hle := zeroRCCount_le l n
    rw [keccakFCircuitOpt, depth_append, ih, depth_keccakRoundCircuitOpt, zeroRCCount_succ]
    split_ifs <;> omega

/-! ### 3. Single-Block Keccak Circuit and Table 1 (Section 4.1.2, Eqs. 3–4) -/

/-- State-initialization layer embedding an `r`-bit input into the first `r` bits of a
`25 * 2^l`-bit Keccak state and zero-initializing the remaining capacity bits (Appendix B,
line 723). -/
@[expose]
def keccakInitLayer (l r : ℕ) : ThresholdLayer r (keccakStateBits l) where
  gates := fun i ↦
    if h : i.val < r then IntThresholdGate.copy ⟨i.val, h⟩
    else IntThresholdGate.const r false

/-- Gate coordinate of `keccakInitLayer`. -/
theorem gates_keccakInitLayer (l r : ℕ) (i : Fin (keccakStateBits l)) :
    (keccakInitLayer l r).gates i =
      if h : i.val < r then IntThresholdGate.copy ⟨i.val, h⟩
      else IntThresholdGate.const r false := rfl

/-- `keccakInitLayer l r` pads the `r`-bit input with trailing `false` capacity bits. -/
@[simp]
theorem eval_keccakInitLayer (l r : ℕ) (x : BitString r) :
    (keccakInitLayer l r).eval x = fun i ↦ if h : i.val < r then x ⟨i.val, h⟩ else false := by
  funext i
  rw [ThresholdLayer.eval_gate, gates_keccakInitLayer]
  split_ifs with h
  · exact IntThresholdGate.eval_copy ⟨i.val, h⟩ x
  · exact IntThresholdGate.eval_const r false x

/-- Output layer extracting the first `r` rate bits of a `25 * 2^l`-bit Keccak state
(Appendix B, line 746). -/
@[expose]
def keccakOutputLayer (l r : ℕ) (hr : r ≤ keccakStateBits l) :
    ThresholdLayer (keccakStateBits l) r where
  gates := fun i ↦ IntThresholdGate.copy ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩

/-- `keccakOutputLayer` extracts the first `r` bits of the state. -/
@[simp]
theorem eval_keccakOutputLayer (l r : ℕ) (hr : r ≤ keccakStateBits l)
    (s : BitString (keccakStateBits l)) :
    (keccakOutputLayer l r hr).eval s = fun i ↦ s ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ := by
  funext i
  rw [ThresholdLayer.eval_gate]
  exact IntThresholdGate.eval_copy _ s

/-- Single-block Keccak circuit (Section 4.1.2):
1 state-init layer + `nRounds` Keccak rounds + 1 output layer. -/
@[expose]
def keccakSingleBlockCircuit (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    LayeredThresholdCircuit r r :=
  .cons (keccakInitLayer l r)
    ((keccakFCircuit l nRounds).append (.single (keccakOutputLayer l r hr)))

/-- Single-block Keccak circuit computes the `r`-bit rate output of `keccakF` on the zero-padded
input block. -/
theorem eval_keccakSingleBlockCircuit (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (x : BitString r) :
    (keccakSingleBlockCircuit l r nRounds hr).eval x =
      fun i ↦ keccakF l nRounds (fun j ↦ if h : j.val < r then x ⟨j.val, h⟩ else false)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ := by
  simp [keccakSingleBlockCircuit]

/-- **Section 4.1.2, Eq. (3)**: Single-block Keccak circuit depth equals `6 * nRounds + 2`. -/
theorem depth_keccakSingleBlockCircuit (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    (keccakSingleBlockCircuit l r nRounds hr).depth = 6 * nRounds + 2 := by
  simp only [keccakSingleBlockCircuit, depth_cons, depth_append, depth_keccakFCircuit,
    depth_single]
  omega

/-- **Section 4.1.2, Eq. (4)**: Single-block Keccak circuit width equals `11 * 25 * 2^l`
for `1 ≤ nRounds`. -/
theorem width_keccakSingleBlockCircuit (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) :
    (keccakSingleBlockCircuit l r nRounds hr).width = 11 * keccakStateBits l := by
  simp only [keccakSingleBlockCircuit, width_cons, width_append, width_keccakFCircuit hn,
    width_single]
  omega

/-- Compiler-optimized single-block Keccak circuit omitting zero-constant `ι` layers. -/
@[expose]
def keccakSingleBlockCircuitOpt (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    LayeredThresholdCircuit r r :=
  .cons (keccakInitLayer l r)
    ((keccakFCircuitOpt l nRounds).append (.single (keccakOutputLayer l r hr)))

/-- Exact depth of the compiler-optimized single-block Keccak circuit:
`6 * nRounds + 2 - zeroRCCount l nRounds`. -/
theorem depth_keccakSingleBlockCircuitOpt (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    (keccakSingleBlockCircuitOpt l r nRounds hr).depth =
      6 * nRounds + 2 - zeroRCCount l nRounds := by
  have hle := zeroRCCount_le l nRounds
  simp only [keccakSingleBlockCircuitOpt, depth_cons, depth_append, depth_keccakFCircuitOpt,
    depth_single]
  omega

/-- **Table 1 verification (`tab:keccak-pred-vs-obs`, Appendix B lines 756–759)**:
all four reported round-constant deviations match `6 * nRounds + 2 - zeroRCCount l nRounds`
exactly: `(l=2, 13) ↦ 79`, `(l=2, 19) ↦ 114`, `(l=3, 15) ↦ 91`, `(l=4, 24) ↦ 146`. -/
theorem keccak_table1_verified :
    (keccakSingleBlockCircuitOpt 2 17 13 (by decide)).depth = 79 ∧
    (keccakSingleBlockCircuitOpt 2 17 19 (by decide)).depth = 114 ∧
    (keccakSingleBlockCircuitOpt 3 17 15 (by decide)).depth = 91 ∧
    (keccakSingleBlockCircuitOpt 4 17 24 (by decide)).depth = 146 := by
  simp only [depth_keccakSingleBlockCircuitOpt]
  decide

/-! ### 4. Arbitrary-Length Input Keccak Circuit and Table 2 (Section 4.1.3, Eqs. 5–6) -/

/-- Helper wire reindexing for `absorbBlockXorCircuit`. -/
@[expose]
def absorbBlockInMap (l r rem : ℕ) (hr : r ≤ keccakStateBits l)
    (idx : Fin ((r + r) + ((keccakStateBits l - r) + rem))) :
    Fin (keccakStateBits l + (r + rem)) :=
  if h1 : idx.val < r then
    ⟨idx.val, by omega⟩
  else if h2 : idx.val < r + r then
    ⟨keccakStateBits l + (idx.val - r), by omega⟩
  else if h3 : idx.val < r + r + (keccakStateBits l - r) then
    ⟨r + (idx.val - (r + r)), by omega⟩
  else
    ⟨keccakStateBits l + r + (idx.val - (r + r + (keccakStateBits l - r))), by omega⟩

/-- `absorbBlockInMap` is injective. -/
theorem absorbBlockInMap_injective (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    Function.Injective (absorbBlockInMap l r rem hr) := by
  intro a b hab
  unfold absorbBlockInMap at hab
  split_ifs at hab <;> (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))

/-- Helper 2-layer XOR sub-circuit absorbing one `r`-bit block into the rate portion of a
`25 * 2^l`-bit state while carrying the capacity and `rem` remaining input bits. -/
@[expose]
def absorbBlockXorCircuit (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    LayeredThresholdCircuit (keccakStateBits l + (r + rem)) (keccakStateBits l + rem) :=
  let c := (vecXorCircuit r).carry ((keccakStateBits l - r) + rem)
  have hlen : r + ((keccakStateBits l - r) + rem) = keccakStateBits l + rem := by omega
  hlen ▸ (c.rewireInput (absorbBlockInMap l r rem hr) (by simp [c]))

/-- Structural formula for `absorbBlockXorCircuit`. -/
theorem absorbBlockXorCircuit_eq (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    absorbBlockXorCircuit l r rem hr =
      (show r + ((keccakStateBits l - r) + rem) = keccakStateBits l + rem by omega) ▸
        (((vecXorCircuit r).carry ((keccakStateBits l - r) + rem)).rewireInput
          (absorbBlockInMap l r rem hr) (by simp)) := rfl

/-- `absorbBlockXorCircuit` XORs the `r`-bit block into the rate portion of `st` while
preserving the capacity bits and all `rem` remaining input bits. -/
theorem eval_absorbBlockXorCircuit (l r rem : ℕ) (hr : r ≤ keccakStateBits l)
    (st : BitString (keccakStateBits l)) (blk : BitString r) (tail : BitString rem) :
    (absorbBlockXorCircuit l r rem hr).eval (Fin.append st (Fin.append blk tail)) =
      Fin.append (xorRateBlock st blk) tail := by
  have hlen : r + ((keccakStateBits l - r) + rem) = keccakStateBits l + rem := by omega
  unfold absorbBlockXorCircuit
  dsimp only
  funext j
  rw [eval_eqRec_out hlen, eval_rewireInput]
  have hcomp :
      Fin.append st (Fin.append blk tail) ∘ absorbBlockInMap l r rem hr =
      Fin.append (Fin.append (fun i : Fin r ↦ st ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) blk)
        (Fin.append (fun i : Fin (keccakStateBits l - r) ↦ st ⟨r + i.val, by omega⟩) tail) := by
    funext idx
    simp only [Function.comp_apply, absorbBlockInMap]
    by_cases h1 : idx.val < r
    · simp only [h1, ↓reduceDIte]
      have ha : idx =
          Fin.castAdd ((keccakStateBits l - r) + rem) (Fin.castAdd r ⟨idx.val, h1⟩) :=
        Fin.ext rfl
      conv_rhs => rw [ha, Fin.append_left, Fin.append_left]
      have hb : (⟨idx.val, by omega⟩ : Fin (keccakStateBits l + (r + rem))) =
          Fin.castAdd (r + rem) ⟨idx.val, Nat.lt_of_lt_of_le h1 hr⟩ := Fin.ext rfl
      rw [hb, Fin.append_left]
    · by_cases h2 : idx.val < r + r
      · simp only [h1, h2, ↓reduceDIte]
        have ha : idx = Fin.castAdd ((keccakStateBits l - r) + rem)
            (Fin.natAdd r ⟨idx.val - r, by omega⟩) := Fin.ext (by dsimp; omega)
        conv_rhs => rw [ha, Fin.append_left, Fin.append_right]
        have hb : (⟨keccakStateBits l + (idx.val - r), by omega⟩ :
            Fin (keccakStateBits l + (r + rem))) =
            Fin.natAdd (keccakStateBits l) (Fin.castAdd rem ⟨idx.val - r, by omega⟩) :=
          Fin.ext rfl
        rw [hb, Fin.append_right, Fin.append_left]
      · by_cases h3 : idx.val < r + r + (keccakStateBits l - r)
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : idx =
              Fin.natAdd (r + r) (Fin.castAdd rem ⟨idx.val - (r + r), by omega⟩) :=
            Fin.ext (by dsimp; omega)
          conv_rhs => rw [ha, Fin.append_right, Fin.append_left]
          have hb : (⟨r + (idx.val - (r + r)), by omega⟩ :
              Fin (keccakStateBits l + (r + rem))) =
              Fin.castAdd (r + rem) ⟨r + (idx.val - (r + r)), by omega⟩ := Fin.ext rfl
          rw [hb, Fin.append_left]
        · simp only [h1, h2, h3, ↓reduceDIte]
          have ha : idx = Fin.natAdd (r + r)
              (Fin.natAdd (keccakStateBits l - r)
                ⟨idx.val - (r + r + (keccakStateBits l - r)), by omega⟩) :=
            Fin.ext (by dsimp; omega)
          conv_rhs => rw [ha, Fin.append_right, Fin.append_right]
          have hb : (⟨keccakStateBits l + r + (idx.val - (r + r + (keccakStateBits l - r))),
              by omega⟩ : Fin (keccakStateBits l + (r + rem))) =
              Fin.natAdd (keccakStateBits l)
                (Fin.natAdd r ⟨idx.val - (r + r + (keccakStateBits l - r)), by omega⟩) :=
            Fin.ext (by dsimp; omega)
          rw [hb, Fin.append_right, Fin.append_right]
  rw [hcomp, eval_carry, eval_vecXorCircuit]
  by_cases hj1 : j.val < r
  · have hcast1 : Fin.cast hlen.symm j =
        Fin.castAdd ((keccakStateBits l - r) + rem) ⟨j.val, hj1⟩ := Fin.ext rfl
    have hfin1 : j = Fin.castAdd rem ⟨j.val, Nat.lt_of_lt_of_le hj1 hr⟩ := Fin.ext rfl
    rw [hcast1, Fin.append_left]
    conv_rhs => rw [hfin1, Fin.append_left]
    rw [xorRateBlock_of_lt _ _ hj1]
  · by_cases hj2 : j.val < keccakStateBits l
    · have hcast2 : Fin.cast hlen.symm j =
          Fin.natAdd r (Fin.castAdd rem ⟨j.val - r, by omega⟩) := Fin.ext (by dsimp; omega)
      have hfin2 : j = Fin.castAdd rem ⟨j.val, hj2⟩ := Fin.ext rfl
      rw [hcast2, Fin.append_right, Fin.append_left]
      conv_rhs => rw [hfin2, Fin.append_left]
      rw [xorRateBlock_of_ge _ _ hj1]
      congr 1; apply Fin.ext; dsimp; omega
    · have hcast3 : Fin.cast hlen.symm j =
          Fin.natAdd r
            (Fin.natAdd (keccakStateBits l - r) ⟨j.val - keccakStateBits l, by omega⟩) :=
        Fin.ext (by dsimp; omega)
      have hfin3 : j = Fin.natAdd (keccakStateBits l) ⟨j.val - keccakStateBits l, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcast3, Fin.append_right, Fin.append_right]
      conv_rhs => rw [hfin3, Fin.append_right]

/-- `absorbBlockXorCircuit` has exact depth `2`. -/
@[simp]
theorem depth_absorbBlockXorCircuit (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    (absorbBlockXorCircuit l r rem hr).depth = 2 := by
  have hlen : r + ((keccakStateBits l - r) + rem) = keccakStateBits l + rem := by omega
  unfold absorbBlockXorCircuit
  dsimp only
  rw [depth_eqRec_out hlen]
  simp

/-- `absorbBlockXorCircuit` has exact width `keccakStateBits l + r + rem`. -/
theorem width_absorbBlockXorCircuit (l r rem : ℕ) (hr : r ≤ keccakStateBits l) :
    (absorbBlockXorCircuit l r rem hr).width = keccakStateBits l + r + rem := by
  have hlen : r + ((keccakStateBits l - r) + rem) = keccakStateBits l + rem := by omega
  unfold absorbBlockXorCircuit
  dsimp only
  rw [width_eqRec_out hlen, width_rewireInput, width_carry _ _ (by simp), width_vecXorCircuit]
  omega

/-- Iterative absorb sub-circuit absorbing `nBlocks` `r`-bit blocks into an existing Keccak
state. -/
@[expose]
def keccakAbsorbLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    (nBlocks : ℕ) →
      LayeredThresholdCircuit (keccakStateBits l + nBlocks * r) (keccakStateBits l)
  | 0 => (show keccakStateBits l = keccakStateBits l + 0 * r by simp) ▸ .nil (keccakStateBits l)
  | k + 1 =>
    have hsplit : keccakStateBits l + (r + k * r) = keccakStateBits l + (k + 1) * r := by ring
    let step : LayeredThresholdCircuit (keccakStateBits l + (r + k * r))
        (keccakStateBits l + k * r) :=
      (absorbBlockXorCircuit l r (k * r) hr).append ((keccakFCircuit l nRounds).carry (k * r))
    (hsplit ▸ step).append (keccakAbsorbLoop l r nRounds hr k)

/-- Base case of `keccakAbsorbLoop`. -/
theorem keccakAbsorbLoop_zero (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    keccakAbsorbLoop l r nRounds hr 0 =
      (show keccakStateBits l = keccakStateBits l + 0 * r by simp) ▸ .nil (keccakStateBits l) := rfl

/-- Step recurrence of `keccakAbsorbLoop`. -/
theorem keccakAbsorbLoop_succ (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) (k : ℕ) :
    keccakAbsorbLoop l r nRounds hr (k + 1) =
      ((show keccakStateBits l + (r + k * r) = keccakStateBits l + (k + 1) * r by ring) ▸
        ((absorbBlockXorCircuit l r (k * r) hr).append
          ((keccakFCircuit l nRounds).carry (k * r)))).append
        (keccakAbsorbLoop l r nRounds hr k) := rfl

/-- Evaluating `keccakAbsorbLoop` folds `keccakF l nRounds ∘ xorRateBlock` across all `nBlocks`
blocks. -/
theorem eval_keccakAbsorbLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    ∀ (nBlocks : ℕ) (st : BitString (keccakStateBits l)) (blocks : Fin nBlocks → BitString r),
      (keccakAbsorbLoop l r nRounds hr nBlocks).eval (Fin.append st (flattenBlocks blocks)) =
        (List.ofFn blocks).foldl (fun a blk ↦ keccakF l nRounds (xorRateBlock a blk)) st
  | 0, st, blocks => by
    unfold keccakAbsorbLoop
    rw [eval_eqRec_in]
    simp only [eval_nil, List.ofFn_zero, List.foldl_nil]
    funext i
    simp only [Function.comp_apply]
    have hi : Fin.cast (show keccakStateBits l = keccakStateBits l + 0 * r by simp) i =
        Fin.castAdd (0 * r) i := Fin.ext rfl
    rw [hi, Fin.append_left]
  | k + 1, st, blocks => by
    unfold keccakAbsorbLoop
    dsimp only
    have hsplit : keccakStateBits l + (r + k * r) = keccakStateBits l + (k + 1) * r := by ring
    rw [eval_append, eval_eqRec_in hsplit]
    have hin :
        Fin.append st (flattenBlocks blocks) ∘ Fin.cast hsplit =
          Fin.append st
            (Fin.append (blocks 0) (flattenBlocks (fun i : Fin k ↦ blocks i.succ))) := by
      funext idx
      simp only [Function.comp_apply]
      by_cases h1 : idx.val < keccakStateBits l
      · have ha : Fin.cast hsplit idx = Fin.castAdd ((k + 1) * r) ⟨idx.val, h1⟩ := Fin.ext rfl
        have hb : idx = Fin.castAdd (r + k * r) ⟨idx.val, h1⟩ := Fin.ext rfl
        rw [ha, Fin.append_left]
        conv_rhs => rw [hb, Fin.append_left]
      · have hr_pos : 0 < r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          have hidx : idx.val < keccakStateBits l + (r + k * r) := idx.isLt
          have hzero : r + k * r = 0 := by rw [hr0]; simp
          omega
        by_cases h2 : idx.val < keccakStateBits l + r
        · have ha : Fin.cast hsplit idx =
              Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hb : idx = Fin.natAdd (keccakStateBits l)
              (Fin.castAdd (k * r) ⟨idx.val - keccakStateBits l, by omega⟩) :=
            Fin.ext (by dsimp; omega)
          rw [ha, Fin.append_right]
          conv_rhs => rw [hb, Fin.append_right, Fin.append_left]
          rw [flattenBlocks_get blocks _ hr_pos]
          have hdiv : (idx.val - keccakStateBits l) / r = 0 :=
            Nat.div_eq_of_lt (by omega)
          have hmod : (idx.val - keccakStateBits l) % r = idx.val - keccakStateBits l :=
            Nat.mod_eq_of_lt (by omega)
          have h0 : (⟨(idx.val - keccakStateBits l) / r,
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm (k + 1) r))⟩ :
              Fin (k + 1)) = 0 := Fin.ext hdiv
          have hm : (⟨(idx.val - keccakStateBits l) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) =
              ⟨idx.val - keccakStateBits l, by omega⟩ := Fin.ext hmod
          exact congrArg₂ blocks h0 hm
        · have ha : Fin.cast hsplit idx =
              Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hb : idx = Fin.natAdd (keccakStateBits l)
              (Fin.natAdd r ⟨idx.val - (keccakStateBits l + r), by omega⟩) :=
            Fin.ext (by dsimp; omega)
          rw [ha, Fin.append_right]
          conv_rhs => rw [hb, Fin.append_right, Fin.append_right]
          rw [flattenBlocks_get blocks _ hr_pos, flattenBlocks_get _ _ hr_pos]
          have hdiv : (idx.val - keccakStateBits l) / r =
              (idx.val - (keccakStateBits l + r)) / r + 1 := by
            have heq : idx.val - keccakStateBits l = (idx.val - (keccakStateBits l + r)) + r := by
              omega
            rw [heq, Nat.add_div_right _ hr_pos]
          have hmod : (idx.val - keccakStateBits l) % r =
              (idx.val - (keccakStateBits l + r)) % r := by
            have heq : idx.val - keccakStateBits l = (idx.val - (keccakStateBits l + r)) + r := by
              omega
            rw [heq, Nat.add_mod_right]
          have h0 : (⟨(idx.val - keccakStateBits l) / r,
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm (k + 1) r))⟩ :
              Fin (k + 1)) =
              (⟨(idx.val - (keccakStateBits l + r)) / r,
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (by omega) (Nat.mul_comm k r))⟩ :
                Fin k).succ := Fin.ext hdiv
          have hm : (⟨(idx.val - keccakStateBits l) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) =
              ⟨(idx.val - (keccakStateBits l + r)) % r, Nat.mod_lt _ hr_pos⟩ := Fin.ext hmod
          exact congrArg₂ blocks h0 hm
    rw [hin, eval_append, eval_absorbBlockXorCircuit, eval_carry, eval_keccakFCircuit]
    rw [eval_keccakAbsorbLoop l r nRounds hr k
      (keccakF l nRounds (xorRateBlock st (blocks 0))) (fun i ↦ blocks i.succ)]
    rw [List.ofFn_succ, List.foldl_cons]

/-- Exact depth of `keccakAbsorbLoop`: `nBlocks * (2 + 6 * nRounds)`. -/
@[simp]
theorem depth_keccakAbsorbLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) (nBlocks : ℕ) :
    (keccakAbsorbLoop l r nRounds hr nBlocks).depth = nBlocks * (2 + 6 * nRounds) := by
  induction nBlocks with
  | zero =>
    unfold keccakAbsorbLoop
    rw [depth_eqRec_in]
    simp
  | succ k ih =>
    unfold keccakAbsorbLoop
    dsimp only
    rw [depth_append, depth_eqRec_in, depth_append, depth_absorbBlockXorCircuit, depth_carry,
      depth_keccakFCircuit, ih]
    ring

private theorem width_keccakAbsorbLoop_zero (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    (keccakAbsorbLoop l r nRounds hr 0).width = 0 := by
  unfold keccakAbsorbLoop
  rw [width_eqRec_in]
  rfl

/-- Exact width of `keccakAbsorbLoop` for `1 ≤ nBlocks` and `1 ≤ nRounds`:
`11 * 25 * 2^l + (nBlocks - 1) * r`. -/
theorem width_keccakAbsorbLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    ∀ {nBlocks : ℕ}, 1 ≤ nBlocks → 1 ≤ nRounds →
      (keccakAbsorbLoop l r nRounds hr nBlocks).width =
        11 * keccakStateBits l + (nBlocks - 1) * r
  | 0, h, _ => by omega
  | 1, _, hnr => by
    unfold keccakAbsorbLoop
    dsimp only
    rw [width_append, width_eqRec_in, width_append, width_absorbBlockXorCircuit,
      width_carry _ _ (by simp; omega), width_keccakFCircuit hnr, width_keccakAbsorbLoop_zero]
    omega
  | k + 2, _, hnr => by
    have ih := width_keccakAbsorbLoop l r nRounds hr (nBlocks := k + 1) (by omega) hnr
    unfold keccakAbsorbLoop
    dsimp only
    rw [width_append, width_eqRec_in, width_append, width_absorbBlockXorCircuit,
      width_carry _ _ (by simp; omega), width_keccakFCircuit hnr, ih]
    have hmul : (k + 1) * r = k * r + r := by ring
    have hsub1 : (k + 2 - 1) * r = (k + 1) * r := rfl
    have hsub2 : (k + 1 - 1) * r = k * r := rfl
    rw [hsub1, hsub2, hmul]
    omega

/-- Initial zero-state layer carrying all `p = nBlocks * r` padded input bits. -/
@[expose]
def keccakZeroInitLayer (l p : ℕ) : ThresholdLayer p (keccakStateBits l + p) where
  gates := Fin.addCases
    (fun _ ↦ IntThresholdGate.const p false)
    (fun i ↦ IntThresholdGate.copy i)

/-- Left-block (zero state) gate of `keccakZeroInitLayer`. -/
theorem gates_keccakZeroInitLayer_left (l p : ℕ) (a : Fin (keccakStateBits l)) :
    (keccakZeroInitLayer l p).gates (Fin.castAdd p a) = IntThresholdGate.const p false := by
  simp [keccakZeroInitLayer]

/-- Right-block (carried input) gate of `keccakZeroInitLayer`. -/
theorem gates_keccakZeroInitLayer_right (l p : ℕ) (b : Fin p) :
    (keccakZeroInitLayer l p).gates (Fin.natAdd (keccakStateBits l) b) =
      IntThresholdGate.copy b := by
  simp [keccakZeroInitLayer]

@[simp]
theorem eval_keccakZeroInitLayer (l p : ℕ) (x : BitString p) :
    (keccakZeroInitLayer l p).eval x = Fin.append (fun _ ↦ false) x := by
  funext j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · rw [ThresholdLayer.eval_gate, gates_keccakZeroInitLayer_left, IntThresholdGate.eval_const,
      Fin.append_left]
  · rw [ThresholdLayer.eval_gate, gates_keccakZeroInitLayer_right, IntThresholdGate.eval_copy,
      Fin.append_right]

/-- Arbitrary-length input Keccak circuit (Section 4.1.3):
1 zero-state init layer + `nBlocks` absorb stages + 1 `r`-bit output layer. -/
@[expose]
def keccakAbsorbCircuit (l r nBlocks nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    LayeredThresholdCircuit (nBlocks * r) r :=
  .cons (keccakZeroInitLayer l (nBlocks * r))
    ((keccakAbsorbLoop l r nRounds hr nBlocks).append (.single (keccakOutputLayer l r hr)))

/-- `keccakAbsorbCircuit` computes the `r`-bit rate output of `keccakAbsorb` (Algorithm 2). -/
theorem eval_keccakAbsorbCircuit (l r nBlocks nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (blocks : Fin nBlocks → BitString r) :
    (keccakAbsorbCircuit l r nBlocks nRounds hr).eval (flattenBlocks blocks) =
      fun i ↦ keccakAbsorb l r nRounds (List.ofFn blocks)
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ := by
  rw [keccakAbsorb_eq_foldl]
  simp only [keccakAbsorbCircuit, eval_cons, eval_keccakZeroInitLayer, eval_append,
    eval_keccakAbsorbLoop, eval_single, eval_keccakOutputLayer]

/-- **Section 4.1.3, Eq. (6)**: Arbitrary-input Keccak depth equals
`2 + nBlocks * (2 + 6 * nRounds)`. -/
theorem depth_keccakAbsorbCircuit (l r nBlocks nRounds : ℕ) (hr : r ≤ keccakStateBits l) :
    (keccakAbsorbCircuit l r nBlocks nRounds hr).depth =
      2 + nBlocks * (2 + 6 * nRounds) := by
  simp only [keccakAbsorbCircuit, depth_cons, depth_append, depth_keccakAbsorbLoop, depth_single]
  omega

/-- **Section 4.1.3, Eq. (5)**: Arbitrary-input Keccak width is `11 * 25 * 2^l + p - r`
(where `p = nBlocks * r`) for `1 ≤ nBlocks` and `1 ≤ nRounds`. -/
theorem width_keccakAbsorbCircuit (l r nBlocks nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (keccakAbsorbCircuit l r nBlocks nRounds hr).width =
      11 * keccakStateBits l + nBlocks * r - r := by
  simp only [keccakAbsorbCircuit, width_cons, width_append,
    width_keccakAbsorbLoop l r nRounds hr hb hn, width_single]
  have hsub : (nBlocks - 1) * r = nBlocks * r - r := by
    cases nBlocks with
    | zero => omega
    | succ k => simp [Nat.add_mul]
  rw [hsub]
  have hpr : r ≤ nBlocks * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ nBlocks * r := Nat.mul_le_mul_right r hb
  omega

/-- **Table 2 verification (`tab:keccak-arbitrary-formula-check`, Appendix B lines 772–783)**:
all 12 tested configurations match `depth_keccakAbsorbCircuit` and `width_keccakAbsorbCircuit`
exactly. -/
theorem keccak_table2_verified :
    (keccakAbsorbCircuit 1 25 1 1 (by decide)).depth = 10 ∧
    (keccakAbsorbCircuit 1 25 1 1 (by decide)).width = 550 ∧
    (keccakAbsorbCircuit 1 25 2 1 (by decide)).depth = 18 ∧
    (keccakAbsorbCircuit 1 25 2 1 (by decide)).width = 575 ∧
    (keccakAbsorbCircuit 1 25 4 1 (by decide)).depth = 34 ∧
    (keccakAbsorbCircuit 1 25 4 1 (by decide)).width = 625 ∧
    (keccakAbsorbCircuit 1 25 1 2 (by decide)).depth = 16 ∧
    (keccakAbsorbCircuit 1 25 1 2 (by decide)).width = 550 ∧
    (keccakAbsorbCircuit 1 25 2 2 (by decide)).depth = 30 ∧
    (keccakAbsorbCircuit 1 25 2 2 (by decide)).width = 575 ∧
    (keccakAbsorbCircuit 1 25 4 2 (by decide)).depth = 58 ∧
    (keccakAbsorbCircuit 1 25 4 2 (by decide)).width = 625 ∧
    (keccakAbsorbCircuit 2 50 1 1 (by decide)).depth = 10 ∧
    (keccakAbsorbCircuit 2 50 1 1 (by decide)).width = 1100 ∧
    (keccakAbsorbCircuit 2 50 2 1 (by decide)).depth = 18 ∧
    (keccakAbsorbCircuit 2 50 2 1 (by decide)).width = 1150 ∧
    (keccakAbsorbCircuit 2 50 4 1 (by decide)).depth = 34 ∧
    (keccakAbsorbCircuit 2 50 4 1 (by decide)).width = 1250 ∧
    (keccakAbsorbCircuit 2 50 1 2 (by decide)).depth = 16 ∧
    (keccakAbsorbCircuit 2 50 1 2 (by decide)).width = 1100 ∧
    (keccakAbsorbCircuit 2 50 2 2 (by decide)).depth = 30 ∧
    (keccakAbsorbCircuit 2 50 2 2 (by decide)).width = 1150 ∧
    (keccakAbsorbCircuit 2 50 4 2 (by decide)).depth = 58 ∧
    (keccakAbsorbCircuit 2 50 4 2 (by decide)).width = 1250 := by
  simp only [depth_keccakAbsorbCircuit]
  have h1 := width_keccakAbsorbCircuit 1 25 1 1 (by decide) (by decide) (by decide)
  have h2 := width_keccakAbsorbCircuit 1 25 2 1 (by decide) (by decide) (by decide)
  have h3 := width_keccakAbsorbCircuit 1 25 4 1 (by decide) (by decide) (by decide)
  have h4 := width_keccakAbsorbCircuit 1 25 1 2 (by decide) (by decide) (by decide)
  have h5 := width_keccakAbsorbCircuit 1 25 2 2 (by decide) (by decide) (by decide)
  have h6 := width_keccakAbsorbCircuit 1 25 4 2 (by decide) (by decide) (by decide)
  have h7 := width_keccakAbsorbCircuit 2 50 1 1 (by decide) (by decide) (by decide)
  have h8 := width_keccakAbsorbCircuit 2 50 2 1 (by decide) (by decide) (by decide)
  have h9 := width_keccakAbsorbCircuit 2 50 4 1 (by decide) (by decide) (by decide)
  have h10 := width_keccakAbsorbCircuit 2 50 1 2 (by decide) (by decide) (by decide)
  have h11 := width_keccakAbsorbCircuit 2 50 2 2 (by decide) (by decide) (by decide)
  have h12 := width_keccakAbsorbCircuit 2 50 4 2 (by decide) (by decide) (by decide)
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  decide

/-! ### 5. Arbitrary-Output-Length Sponge Circuit and Scaling Laws (Section 4.1.4, Eqs. 7–10) -/

/-- Helper wire reindexing for `squeezeStepCircuit`. -/
@[expose]
def squeezeStepInMap (l r t : ℕ) (hr : r ≤ keccakStateBits l)
    (idx : Fin (keccakStateBits l + (t + 1) * r)) :
    Fin (keccakStateBits l + t * r) :=
  if h1 : idx.val < keccakStateBits l then
    ⟨idx.val, by omega⟩
  else if h2 : idx.val < keccakStateBits l + t * r then
    ⟨idx.val, h2⟩
  else
    ⟨idx.val - (keccakStateBits l + t * r), by
      have hmul : (t + 1) * r = t * r + r := by ring
      omega⟩

/-- `squeezeStepInMap` is injective on state-wire indices `< keccakStateBits l`. -/
theorem squeezeStepInMap_injOn_state (l r t : ℕ) (hr : r ≤ keccakStateBits l)
    (a b : Fin (keccakStateBits l + (t + 1) * r))
    (ha : a.val < keccakStateBits l) (hb : b.val < keccakStateBits l)
    (hab : squeezeStepInMap l r t hr a = squeezeStepInMap l r t hr b) : a = b := by
  unfold squeezeStepInMap at hab
  simp only [ha, hb, ↓reduceDIte] at hab
  have hv := congrArg Fin.val hab
  dsimp at hv
  exact Fin.ext hv

/-- One squeeze step (for `1 ≤ nRounds`): rewires `(state, acc : t*r)` to feed `state` into
`keccakFCircuit l nRounds` while carrying `acc ‖ rate(state)` (`(t + 1) * r` bits) in zero
extra layers. -/
@[expose]
def squeezeStepCircuit (l r nRounds t : ℕ) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    LayeredThresholdCircuit (keccakStateBits l + t * r) (keccakStateBits l + (t + 1) * r) :=
  ((keccakFCircuit l nRounds).carry ((t + 1) * r)).rewireInput
    (squeezeStepInMap l r t hr) (by simp; omega)

/-- Structural formula for `squeezeStepCircuit`. -/
theorem squeezeStepCircuit_eq (l r nRounds t : ℕ) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    squeezeStepCircuit l r nRounds t hr hn =
      ((keccakFCircuit l nRounds).carry ((t + 1) * r)).rewireInput
        (squeezeStepInMap l r t hr) (by simp; omega) := rfl

/-- Evaluating `squeezeStepCircuit` applies `keccakF` to the state and appends the pre-permutation
`r`-bit rate chunk to the accumulated output buffer. -/
theorem eval_squeezeStepCircuit (l r nRounds t : ℕ) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds)
    (st : BitString (keccakStateBits l)) (acc : BitString (t * r)) :
    (squeezeStepCircuit l r nRounds t hr hn).eval (Fin.append st acc) =
      Fin.append (keccakF l nRounds st)
        ((show t * r + r = (t + 1) * r by ring) ▸
          Fin.append acc (fun i : Fin r ↦ st ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) := by
  unfold squeezeStepCircuit
  rw [eval_rewireInput]
  have hcomp :
      Fin.append st acc ∘ squeezeStepInMap l r t hr =
      Fin.append st
        ((show t * r + r = (t + 1) * r by ring) ▸
          Fin.append acc (fun i : Fin r ↦ st ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩)) := by
    funext idx
    simp only [Function.comp_apply, squeezeStepInMap]
    have hmul : t * r + r = (t + 1) * r := by ring
    by_cases h1 : idx.val < keccakStateBits l
    · simp only [h1, ↓reduceDIte]
      have ha : (⟨idx.val, by omega⟩ : Fin (keccakStateBits l + t * r)) =
          Fin.castAdd (t * r) ⟨idx.val, h1⟩ := Fin.ext rfl
      have hb : idx = Fin.castAdd ((t + 1) * r) ⟨idx.val, h1⟩ := Fin.ext rfl
      rw [ha, Fin.append_left]
      conv_rhs => rw [hb, Fin.append_left]
    · by_cases h2 : idx.val < keccakStateBits l + t * r
      · simp only [h1, h2, ↓reduceDIte]
        have ha : (⟨idx.val, h2⟩ : Fin (keccakStateBits l + t * r)) =
            Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hb : idx = Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha, Fin.append_right]
        conv_rhs => rw [hb, Fin.append_right]
        have heq_rec : ∀ {a b : ℕ} (h : a = b) (f : BitString a) (k : Fin b),
            (h ▸ f) k = f (Fin.cast h.symm k) := by intro a b h f k; subst h; rfl
        rw [heq_rec hmul]
        have hc : Fin.cast hmul.symm ⟨idx.val - keccakStateBits l, by omega⟩ =
            Fin.castAdd r ⟨idx.val - keccakStateBits l, by omega⟩ := Fin.ext rfl
        rw [hc, Fin.append_left]
      · simp only [h1, h2, ↓reduceDIte]
        have ha : (⟨idx.val - (keccakStateBits l + t * r), by omega⟩ :
            Fin (keccakStateBits l + t * r)) =
            Fin.castAdd (t * r) ⟨idx.val - (keccakStateBits l + t * r), by omega⟩ := Fin.ext rfl
        have hb : idx = Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha, Fin.append_left]
        conv_rhs => rw [hb, Fin.append_right]
        have heq_rec : ∀ {a b : ℕ} (h : a = b) (f : BitString a) (k : Fin b),
            (h ▸ f) k = f (Fin.cast h.symm k) := by intro a b h f k; subst h; rfl
        rw [heq_rec hmul]
        have hc : Fin.cast hmul.symm ⟨idx.val - keccakStateBits l, by omega⟩ =
            Fin.natAdd (t * r) ⟨idx.val - (keccakStateBits l + t * r), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hc, Fin.append_right]
  rw [hcomp, eval_carry, eval_keccakFCircuit]

/-- Exact depth of `squeezeStepCircuit` is `6 * nRounds`. -/
@[simp]
theorem depth_squeezeStepCircuit (l r nRounds t : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) :
    (squeezeStepCircuit l r nRounds t hr hn).depth = 6 * nRounds := by
  simp [squeezeStepCircuit]

/-- Exact width of `squeezeStepCircuit` is `11 * 25 * 2^l + (t + 1) * r`. -/
@[simp]
theorem width_squeezeStepCircuit (l r nRounds t : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) :
    (squeezeStepCircuit l r nRounds t hr hn).width =
      11 * keccakStateBits l + (t + 1) * r := by
  rw [squeezeStepCircuit, width_rewireInput, width_carry _ _ (by simp; omega),
    width_keccakFCircuit hn]

/-- Multi-step squeeze loop running `s` squeeze stages starting from `0` accumulated bits. -/
@[expose]
def keccakSqueezeLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (s : ℕ) → LayeredThresholdCircuit (keccakStateBits l) (keccakStateBits l + s * r)
  | 0 => (show keccakStateBits l = keccakStateBits l + 0 * r by simp) ▸ .nil (keccakStateBits l)
  | s + 1 => (keccakSqueezeLoop l r nRounds hr hn s).append
      (squeezeStepCircuit l r nRounds s hr hn)

/-- Evaluating `keccakSqueezeLoop` produces the `s`-th iterated state together with the
concatenation of the first `s` `r`-bit rate chunks. -/
theorem eval_keccakSqueezeLoop (l r nRounds : ℕ) (hr0 : 0 < r) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) :
    ∀ (s : ℕ) (st : BitString (keccakStateBits l)),
      (keccakSqueezeLoop l r nRounds hr hn s).eval st =
        Fin.append ((keccakF l nRounds)^[s] st)
          (fun idx : Fin (s * r) ↦
            ((keccakF l nRounds)^[idx.val / r] st)
              ⟨idx.val % r, Nat.lt_of_lt_of_le (Nat.mod_lt _ hr0) hr⟩)
  | 0, st => by
    unfold keccakSqueezeLoop
    funext idx
    rw [eval_eqRec_out (show keccakStateBits l = keccakStateBits l + 0 * r by simp)]
    simp only [eval_nil, Function.iterate_zero, id_eq]
    have hlt : idx.val < keccakStateBits l := by have := idx.isLt; omega
    have hfin : idx = Fin.castAdd (0 * r) ⟨idx.val, hlt⟩ := Fin.ext rfl
    conv_rhs => rw [hfin, Fin.append_left]
    rfl
  | s + 1, st => by
    unfold keccakSqueezeLoop
    rw [eval_append, eval_keccakSqueezeLoop l r nRounds hr0 hr hn s st, eval_squeezeStepCircuit]
    funext idx
    have hmul : s * r + r = (s + 1) * r := by ring
    by_cases h1 : idx.val < keccakStateBits l
    · have hb : idx = Fin.castAdd ((s + 1) * r) ⟨idx.val, h1⟩ := Fin.ext rfl
      rw [hb, Fin.append_left, Fin.append_left, Function.iterate_succ_apply']
    · have hb : idx = Fin.natAdd (keccakStateBits l) ⟨idx.val - keccakStateBits l, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hb, Fin.append_right, Fin.append_right]
      have heq_rec : ∀ {a b : ℕ} (h : a = b) (f : BitString a) (k : Fin b),
          (h ▸ f) k = f (Fin.cast h.symm k) := by intro a b h f k; subst h; rfl
      rw [heq_rec hmul]
      set pos := idx.val - keccakStateBits l
      by_cases h2 : pos < s * r
      · have hc : Fin.cast hmul.symm ⟨pos, by omega⟩ = Fin.castAdd r ⟨pos, h2⟩ := Fin.ext rfl
        rw [hc, Fin.append_left]
      · have hc : Fin.cast hmul.symm ⟨pos, by omega⟩ =
            Fin.natAdd (s * r) ⟨pos - s * r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hc, Fin.append_right]
        have hdiv : pos / r = s := by
          have heq : pos = (pos - s * r) + s * r := by omega
          rw [heq, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : pos % r = pos - s * r := by
          have heq : pos = (pos - s * r) + s * r := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv]
        exact congrArg ((keccakF l nRounds)^[s] st) (Fin.ext hmod.symm)

/-- Exact depth of `keccakSqueezeLoop` is `6 * s * nRounds`. -/
@[simp]
theorem depth_keccakSqueezeLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) (s : ℕ) :
    (keccakSqueezeLoop l r nRounds hr hn s).depth = 6 * s * nRounds := by
  induction s with
  | zero =>
    unfold keccakSqueezeLoop
    rw [depth_eqRec_out (show keccakStateBits l = keccakStateBits l + 0 * r by simp)]
    simp
  | succ s ih =>
    unfold keccakSqueezeLoop
    rw [depth_append, ih, depth_squeezeStepCircuit]
    ring

/-- Exact width of `keccakSqueezeLoop`: `0` when `s = 0`, and `11 * 25 * 2^l + s * r`
when `1 ≤ s`. -/
theorem width_keccakSqueezeLoop (l r nRounds : ℕ) (hr : r ≤ keccakStateBits l)
    (hn : 1 ≤ nRounds) :
    ∀ s : ℕ, (keccakSqueezeLoop l r nRounds hr hn s).width =
      if s = 0 then 0 else 11 * keccakStateBits l + s * r
  | 0 => by
    unfold keccakSqueezeLoop
    rw [width_eqRec_out (show keccakStateBits l = keccakStateBits l + 0 * r by simp)]
    simp
  | s + 1 => by
    have ih := width_keccakSqueezeLoop l r nRounds hr hn s
    unfold keccakSqueezeLoop
    rw [width_append, ih, width_squeezeStepCircuit]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hs
    · subst hs; simp
    · have hle : s * r ≤ (s + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ s)
      omega

/-- Final output layer for the arbitrary-output-length sponge extracting `outSize` bits
from `(finalState, acc : s * r)`. -/
@[expose]
def keccakSpongeOutputLayer (l r outSize : ℕ) (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) :
    ThresholdLayer (keccakStateBits l + squeezeSteps r outSize * r) outSize where
  gates := fun idx ↦
    if h : idx.val < squeezeSteps r outSize * r then
      IntThresholdGate.copy ⟨keccakStateBits l + idx.val, by omega⟩
    else
      IntThresholdGate.copy ⟨idx.val - squeezeSteps r outSize * r, by
        have hbound := le_mul_squeezeSteps_succ hr0 outSize
        have hmul : r * (squeezeSteps r outSize + 1) = squeezeSteps r outSize * r + r := by ring
        omega⟩

/-- Gate coordinate of `keccakSpongeOutputLayer`. -/
theorem gates_keccakSpongeOutputLayer (l r outSize : ℕ) (hr0 : 0 < r)
    (hr : r ≤ keccakStateBits l) (idx : Fin outSize) :
    ∃ k : Fin (keccakStateBits l + squeezeSteps r outSize * r),
      (keccakSpongeOutputLayer l r outSize hr0 hr).gates idx = IntThresholdGate.copy k := by
  unfold keccakSpongeOutputLayer
  dsimp only
  split_ifs <;> exact ⟨_, rfl⟩

/-- Full arbitrary-input, arbitrary-output Keccak sponge circuit (Section 4.1.4). -/
@[expose]
def keccakSpongeCircuit (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    LayeredThresholdCircuit (nBlocks * r) outSize :=
  .cons (keccakZeroInitLayer l (nBlocks * r))
    ((keccakAbsorbLoop l r nRounds hr nBlocks).append
      ((keccakSqueezeLoop l r nRounds hr hn (squeezeSteps r outSize)).append
        (.single (keccakSpongeOutputLayer l r outSize hr0 hr))))

/-- `keccakSpongeCircuit` computes `keccakSponge` (Algorithms 2 & 3) identically. -/
theorem eval_keccakSpongeCircuit (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds)
    (blocks : Fin nBlocks → BitString r) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).eval (flattenBlocks blocks) =
      keccakSponge l r nBlocks nRounds outSize hr0 hr blocks := by
  funext idx
  rw [keccakSponge_bit]
  simp only [keccakSpongeCircuit, eval_cons, eval_keccakZeroInitLayer, eval_append,
    eval_keccakAbsorbLoop, eval_keccakSqueezeLoop l r nRounds hr0 hr hn, eval_single,
    ThresholdLayer.eval_gate]
  unfold keccakSpongeOutputLayer
  dsimp only
  split_ifs with h
  · simp only [IntThresholdGate.eval_copy]
    have ha : (⟨keccakStateBits l + idx.val, by omega⟩ :
        Fin (keccakStateBits l + squeezeSteps r outSize * r)) =
        Fin.natAdd (keccakStateBits l) ⟨idx.val, h⟩ := Fin.ext rfl
    rw [ha, Fin.append_right]
  · simp only [IntThresholdGate.eval_copy]
    have hbound := le_mul_squeezeSteps_succ hr0 outSize
    have hmul : r * (squeezeSteps r outSize + 1) = squeezeSteps r outSize * r + r := by ring
    have hlt_r : idx.val - squeezeSteps r outSize * r < r := by omega
    have ha : (⟨idx.val - squeezeSteps r outSize * r, by omega⟩ :
        Fin (keccakStateBits l + squeezeSteps r outSize * r)) =
        Fin.castAdd (squeezeSteps r outSize * r)
          ⟨idx.val - squeezeSteps r outSize * r, Nat.lt_of_lt_of_le hlt_r hr⟩ := Fin.ext rfl
    rw [ha, Fin.append_left]
    have hdiv : idx.val / r = squeezeSteps r outSize := by
      have heq : idx.val =
          (idx.val - squeezeSteps r outSize * r) + squeezeSteps r outSize * r := by omega
      rw [heq, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hlt_r, Nat.zero_add]
    have hmod : idx.val % r = idx.val - squeezeSteps r outSize * r := by
      have heq : idx.val =
          (idx.val - squeezeSteps r outSize * r) + squeezeSteps r outSize * r := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_r]
    rw [hdiv]
    exact congrArg _ (Fin.ext hmod.symm)

/-- **Section 4.1.4, Eq. (8)**: Exact arbitrary-output Keccak sponge circuit depth is
`2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds`. -/
theorem depth_keccakSpongeCircuit (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).depth =
      2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds := by
  simp only [keccakSpongeCircuit, depth_cons, depth_append, depth_keccakAbsorbLoop,
    depth_keccakSqueezeLoop, depth_single]
  omega

/-- Exact width of `keccakSpongeCircuit`:
- when `outSize ≤ r` (`squeezeSteps = 0`): `11 * 25 * 2^l + p - r`;
- when `outSize > r` (`squeezeSteps ≥ 1`):
  `max (11 * 25 * 2^l + p - r) (11 * 25 * 2^l + r * squeezeSteps r outSize)`. -/
theorem width_keccakSpongeCircuit (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).width =
      if outSize ≤ r then
        11 * keccakStateBits l + nBlocks * r - r
      else
        max (11 * keccakStateBits l + nBlocks * r - r)
          (11 * keccakStateBits l + r * squeezeSteps r outSize) := by
  have hsub : (nBlocks - 1) * r = nBlocks * r - r := by
    cases nBlocks with
    | zero => omega
    | succ k => simp [Nat.add_mul]
  have hpr : r ≤ nBlocks * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ nBlocks * r := Nat.mul_le_mul_right r hb
  have hbound := le_mul_squeezeSteps_succ hr0 outSize
  simp only [keccakSpongeCircuit, width_cons, width_append,
    width_keccakAbsorbLoop l r nRounds hr hb hn, width_keccakSqueezeLoop l r nRounds hr hn,
    width_single]
  rw [hsub]
  by_cases ho : outSize ≤ r
  · have hs0 : squeezeSteps r outSize = 0 := squeezeSteps_eq_zero_of_le ho
    simp only [ho, hs0, ↓reduceIte]
    omega
  · have h1 := one_le_squeezeSteps hr0 (by omega : r < outSize)
    have hsne : squeezeSteps r outSize ≠ 0 := by omega
    simp only [ho, hsne, ↓reduceIte]
    have hcomm : squeezeSteps r outSize * r = r * squeezeSteps r outSize := Nat.mul_comm _ _
    have hmul : r * (squeezeSteps r outSize + 1) = r * squeezeSteps r outSize + r := by ring
    omega

/-- **Section 4.1.4, Eq. (9)**: The full sponge circuit width satisfies the paper's asymptotic
bound with explicit constant `2`:
`width ≤ 2 * max (11 * 25 * 2^l + p - r) (25 * 2^l + r * ⌈(o - r) / r⌉)`. -/
theorem keccakSpongeCircuit_width_bound (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).width ≤
      2 * max (11 * keccakStateBits l + nBlocks * r - r)
        (keccakStateBits l + r * squeezeSteps r outSize) := by
  rw [width_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hb hn]
  have hpr : r ≤ nBlocks * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ ≤ nBlocks * r := Nat.mul_le_mul_right r hb
  split_ifs <;> omega

/-- **Formalization Note witness (Section 4.1.4, Eq. 7)**: at the paper's own squeeze-experiment
parameters (`l = 2`, `w = 4`, `r = 25`, `nBlocks = 1`, `nRounds = 1`, `outSize = 64`), the
layered squeeze-phase `θ` layer carries `2 * 25 = 50` already-squeezed output bits alongside
`11 * 25 * 4 = 1100` threshold gates for width `1150`, strictly exceeding Eq. (7)'s literal
formula `max (11 * 25 * 4 + 25 - 25) (25 * 4 + 25 * 2) = 1100`. -/
theorem keccakSponge_eq7_width_discrepancy :
    (keccakSpongeCircuit 2 25 1 1 64 (by decide) (by decide) (by decide)).width = 1150 ∧
    max (11 * keccakStateBits 2 + 1 * 25 - 25)
      (keccakStateBits 2 + 25 * squeezeSteps 25 64) = 1100 ∧
    1100 < (keccakSpongeCircuit 2 25 1 1 64 (by decide) (by decide) (by decide)).width := by
  rw [width_keccakSpongeCircuit 2 25 1 1 64 (by decide) (by decide) (by decide) (by decide)]
  decide

/-- **Section 4.1.4, Eq. (10) (fixed-round regime)**: for any fixed `nRounds ≥ 1`, the sponge
depth is `O(nBlocks * nRounds + ⌈(o - r) / r⌉)` with explicit constant `max 10 (6 * nRounds)`. -/
theorem keccakSpongeCircuit_depth_bound_fixed_rounds (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).depth ≤
      max 10 (6 * nRounds) * (nBlocks * nRounds + squeezeSteps r outSize) := by
  rw [depth_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn]
  have h1 : 10 ≤ max 10 (6 * nRounds) := le_max_left _ _
  have h2 : 6 * nRounds ≤ max 10 (6 * nRounds) := le_max_right _ _
  have hpart1 : 2 + nBlocks * (2 + 6 * nRounds) ≤ 10 * (nBlocks * nRounds) := by
    have hnb : 1 ≤ nBlocks * nRounds := Nat.mul_pos hb hn
    have h2nb : 2 * nBlocks ≤ 2 * (nBlocks * nRounds) := by
      have : nBlocks ≤ nBlocks * nRounds := Nat.le_mul_of_pos_right nBlocks hn
      omega
    calc 2 + nBlocks * (2 + 6 * nRounds)
        = 2 + 2 * nBlocks + 6 * (nBlocks * nRounds) := by ring
      _ ≤ 2 * (nBlocks * nRounds) + 2 * (nBlocks * nRounds) + 6 * (nBlocks * nRounds) := by omega
      _ = 10 * (nBlocks * nRounds) := by ring
  have hpart2 : 6 * squeezeSteps r outSize * nRounds ≤
      max 10 (6 * nRounds) * squeezeSteps r outSize := by
    calc 6 * squeezeSteps r outSize * nRounds
        = (6 * nRounds) * squeezeSteps r outSize := by ring
      _ ≤ max 10 (6 * nRounds) * squeezeSteps r outSize := Nat.mul_le_mul_right _ h2
  calc 2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds
      ≤ 10 * (nBlocks * nRounds) + max 10 (6 * nRounds) * squeezeSteps r outSize :=
        Nat.add_le_add hpart1 hpart2
    _ ≤ max 10 (6 * nRounds) * (nBlocks * nRounds) +
        max 10 (6 * nRounds) * squeezeSteps r outSize :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _
    _ = max 10 (6 * nRounds) * (nBlocks * nRounds + squeezeSteps r outSize) := by ring

/-- **Section 4.1.4, Eq. (10) (repaired joint asymptotic bound)**: uniformly over all
`nBlocks ≥ 1`, `nRounds ≥ 1`, and `outSize`, the sponge depth is
`O((nBlocks + ⌈(o - r) / r⌉) * nRounds)` with explicit constant `10`. -/
theorem keccakSpongeCircuit_depth_bound_joint (l r nBlocks nRounds outSize : ℕ)
    (hr0 : 0 < r) (hr : r ≤ keccakStateBits l) (hb : 1 ≤ nBlocks) (hn : 1 ≤ nRounds) :
    (keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn).depth ≤
      10 * ((nBlocks + squeezeSteps r outSize) * nRounds) := by
  rw [depth_keccakSpongeCircuit l r nBlocks nRounds outSize hr0 hr hn]
  have hnb : 1 ≤ nBlocks * nRounds := Nat.mul_pos hb hn
  have h2nb : 2 * nBlocks ≤ 2 * (nBlocks * nRounds) := by
    have : nBlocks ≤ nBlocks * nRounds := Nat.le_mul_of_pos_right nBlocks hn
    omega
  have hsq : 6 * squeezeSteps r outSize * nRounds ≤ 10 * (squeezeSteps r outSize * nRounds) := by
    calc 6 * squeezeSteps r outSize * nRounds
        = 6 * (squeezeSteps r outSize * nRounds) := by ring
      _ ≤ 10 * (squeezeSteps r outSize * nRounds) := Nat.mul_le_mul_right _ (by decide)
  calc 2 + nBlocks * (2 + 6 * nRounds) + 6 * squeezeSteps r outSize * nRounds
      = (2 + 2 * nBlocks + 6 * (nBlocks * nRounds)) + 6 * squeezeSteps r outSize * nRounds := by
        ring
    _ ≤ 10 * (nBlocks * nRounds) + 10 * (squeezeSteps r outSize * nRounds) := by omega
    _ = 10 * ((nBlocks + squeezeSteps r outSize) * nRounds) := by ring

/-- **Formalization Note counterexample (Section 4.1.4, Eq. 10)**: when `nRounds` and the
squeeze count `s = ⌈(o - r) / r⌉` vary jointly, no uniform constant `C` bounds Eq. (8) by
`C * (nBlocks * nRounds + s)`. -/
theorem keccakSponge_eq10_joint_counterexample (C : ℕ) :
    ∃ (nBlocks nRounds s : ℕ), 1 ≤ nBlocks ∧ 1 ≤ nRounds ∧ 1 ≤ s ∧
      C * (nBlocks * nRounds + s) < 2 + nBlocks * (2 + 6 * nRounds) + 6 * s * nRounds := by
  refine ⟨1, C + 1, C + 1, le_rfl, by omega, by omega, ?_⟩
  have h1 : C * (1 * (C + 1) + (C + 1)) = 2 * C * (C + 1) := by ring
  have h2 : 2 + 1 * (2 + 6 * (C + 1)) + 6 * (C + 1) * (C + 1) =
      6 * (C + 1) * (C + 1) + 6 * (C + 1) + 4 := by ring
  rw [h1, h2]
  have h3 : 2 * C * (C + 1) < 6 * (C + 1) * (C + 1) := by
    have : 2 * C < 6 * (C + 1) := by omega
    exact Nat.mul_lt_mul_of_pos_right this (by omega)
  omega

end Papers.arxiv_2606_29389
