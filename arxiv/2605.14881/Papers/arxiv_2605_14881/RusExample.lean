module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Ji Guan, Mingsheng Ying,
   "QSeqSim: A Symbolic Simulator for Qiskit While Loops Using Sequential Quantum Circuits",
   arXiv:2605.14881, https://arxiv.org/abs/2605.14881, DOI:
   https://doi.org/10.1007/978-3-032-26204-2_30. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14881.Simulator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Example: Repeat-Until-Success (RUS) `X` Gate and Non-Vacuity Witnesses

This module formalizes the worked Repeat-Until-Success (RUS) example from Section 2 and Appendix E
(`app:rus-example`, lines 1202–1246) of `arXiv:2605.14881`, together with general multi-iteration
correctness of the RUS `X`-gate sequential quantum circuit and concrete non-degenerate joint
non-vacuity witnesses exercising Algorithms 1 and 2, Clifford+T gates with complex `ω` phases,
mid-circuit measurements, `while`-loop iteration, and partial trace.

## Main definitions

* `Papers.arxiv_2605_14881.rusExInit`, `rusInInit`, `rusComposed`, `rusBodyGates`,
  `rusAfterBody`, `rusRetained`: step-by-step symbolic bit-sliced states for Appendix E.
* `Papers.arxiv_2605_14881.rusUnitary`: the two-qubit RUS loop-body unitary
  `CNOT_{q_0 → q_1} ∘ (H ⊗ I)`.

## Main results

* `Papers.arxiv_2605_14881.rusComposed_slice_d0`, `rusAfterBody_slice_d0`,
  `rusRetained_slice_d0`: exact verification of the Boolean formulas in Appendix E
  (`F_{d,total}^0 = ¬q_0 ∧ ¬q_1`, then `(q_0 ∧ q_1) ∨ (¬q_0 ∧ ¬q_1)`, then `F̂_{d,in}^0 = q_1`).
* `Papers.arxiv_2605_14881.rusRetained_bddSeqSimStep`: full Algorithm 2 (`BDDSeqSimStep`)
  derivation for one RUS iteration with path probability `1 / 2`.
* `Papers.arxiv_2605_14881.rus_termPathProb`, `rus_cumTermProb`, `rus_postMeasure_eq_not`:
  for any normalized input `|Φ⟩` on `q_1`, pattern `0^k 1` occurs with probability `1 / 2^(k + 1)`,
  cumulative termination probability is `1 - 1 / 2^(k + 1)`, and the post-termination state is
  `X |Φ⟩`.
* `Papers.arxiv_2605_14881.simulator_while_loop_witness`,
  `Papers.arxiv_2605_14881.multiQubit_complex_witness`: non-degenerate intended-domain
  witnesses for Algorithms 1–2 and Theorems 1–3 / Corollary 1.
-/

public section

namespace Papers.arxiv_2605_14881

open Finset

/-! ### Appendix E (`app:rus-example`): Bit-Sliced Symbolic Trace of One RUS Iteration -/

/-- External input state `|ψ_ex⟩ = |0⟩` on `q_0`, encoded as `(0, {F_{x,ex}^i})` with
`F_{d,ex}^0 = ¬q_0` and all other slices `false` (Appendix E, lines 1221–1224). -/
def rusExInit (r : ℕ) : BitSlicedState 1 r :=
  BitSlicedState.zeroState 1 r

/-- Internal initial state `|ψ_in⟩ = |0⟩` on `q_1`, encoded as `(0, {F_{x,in}^i})` with
`F_{d,in}^0 = ¬q_1` and all other slices `false` (Appendix E, lines 1215–1219). -/
def rusInInit (r : ℕ) : BitSlicedState 1 r :=
  BitSlicedState.zeroState 1 r

/-- Composed two-qubit state `|ψ_ex⟩ ⊗ |ψ_in⟩` via Theorem 1 (`stateCompose`, lines 1226–1235). -/
def rusComposed (r : ℕ) : BitSlicedState (1 + 1) r :=
  stateCompose (rusExInit r) (rusInInit r)

/-- RUS loop body circuit `[H(q_0), CNOT(q_0 → q_1)]` (Section 2 & Appendix E, line 1237). -/
def rusBodyGates : List (CliffordTGate (1 + 1)) :=
  [.h 0, .cnot 0 1 (by decide)]

/-- Symbolic two-qubit state after applying `H` on `q_0` and `CNOT_{q_0 → q_1}`
(Appendix E, lines 1237–1240). -/
def rusAfterBody (r : ℕ) : BitSlicedState (1 + 1) r :=
  applyCircuit (rusComposed r) rusBodyGates

/-- Retained internal state on `q_1` after measuring `M[q_0] = 1` via Theorem 3 (`stateRetain`,
lines 1242–1246). -/
def rusRetained (r : ℕ) : BitSlicedState 1 r :=
  stateRetain (rusAfterBody r) (fun _ ↦ true)

private theorem bitString1_eq_zero_iff (s : Cslib.BitString 1) :
    (s = fun _ ↦ false) ↔ s 0 = false := by
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; fin_cases i; exact h

/-- Appendix E (line 1223): `F_{d,ex}^0 = ¬q_0`. -/
theorem rusExInit_slice_d0 {r : ℕ} (hr : 2 ≤ r) (s : Cslib.BitString 1) :
    (rusExInit r).slice .d ⟨0, by omega⟩ s = !(s 0) := by
  rw [rusExInit, BitSlicedState.zeroState_slice]
  simp only [decide_true, Bool.true_and]
  cases hs : s 0
  · have h : s = fun _ ↦ false := (bitString1_eq_zero_iff s).mpr hs
    simp [h]
  · have h : s ≠ fun _ ↦ false := fun heq ↦ by
      have := (bitString1_eq_zero_iff s).mp heq
      simp [hs] at this
    simp [h]

/-- Appendix E (line 1218): `F_{d,in}^0 = ¬q_1`. -/
theorem rusInInit_slice_d0 {r : ℕ} (hr : 2 ≤ r) (t : Cslib.BitString 1) :
    (rusInInit r).slice .d ⟨0, by omega⟩ t = !(t 0) :=
  rusExInit_slice_d0 hr t

/-- Appendix E (lines 1228–1235): after state composition, `k = 0`. -/
theorem rusComposed_scale (r : ℕ) : (rusComposed r).scale = 0 := by
  simp [rusComposed, rusInInit]

/-- Appendix E (line 1234): after state composition, `F_{d,total}^0 = ¬q_0 ∧ ¬q_1`. -/
theorem rusComposed_slice_d0 {r : ℕ} (hr : 2 ≤ r) (z : Cslib.BitString (1 + 1)) :
    (rusComposed r).slice .d ⟨0, by omega⟩ z = (!(z 0) && !(z 1)) := by
  rw [rusComposed, stateCompose_slice, BitSlicedState.lsb_eq _ _ (by omega),
    rusExInit_slice_d0 hr, rusInInit_slice_d0 hr, splitEx_apply, splitIn_apply]
  rfl

/-- All slices of `rusComposed r` other than `F_{d,total}^0` are `false` (line 1232). -/
theorem rusComposed_slice_other {r : ℕ} (x : AmpComp) (i : Fin r)
    (hother : x ≠ .d ∨ i.val ≠ 0) (z : Cslib.BitString (1 + 1)) :
    (rusComposed r).slice x i z = false := by
  rw [rusComposed, stateCompose_slice]
  have hzero : (rusInInit r).slice x i (splitIn z) = false := by
    rw [rusInInit, BitSlicedState.zeroState_slice]
    cases x with
    | a | b | c => rfl
    | d =>
      rcases hother with hne | hi
      · exact absurd rfl hne
      · simp [hi]
  rw [hzero, Bool.and_false]

private theorem rusComposed_coeff {r : ℕ} (hr : 2 ≤ r) (x : AmpComp)
    (z : Cslib.BitString (1 + 1)) :
    (rusComposed r).coeff x z =
      match x with
      | .d => if !(z 0) && !(z 1) then 1 else 0
      | _ => 0 := by
  rw [BitSlicedState.coeff_eq]
  cases x with
  | a =>
    have hfun : (fun i : Fin r ↦ (rusComposed r).slice .a i z) = fun _ ↦ false :=
      funext fun i ↦ rusComposed_slice_other .a i (Or.inl (by decide)) z
    rw [hfun, decodeTwosComp_false]
  | b =>
    have hfun : (fun i : Fin r ↦ (rusComposed r).slice .b i z) = fun _ ↦ false :=
      funext fun i ↦ rusComposed_slice_other .b i (Or.inl (by decide)) z
    rw [hfun, decodeTwosComp_false]
  | c =>
    have hfun : (fun i : Fin r ↦ (rusComposed r).slice .c i z) = fun _ ↦ false :=
      funext fun i ↦ rusComposed_slice_other .c i (Or.inl (by decide)) z
    rw [hfun, decodeTwosComp_false]
  | d =>
    cases h00 : !(z 0) && !(z 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfun : (fun i : Fin r ↦ (rusComposed r).slice .d i z) = fun _ ↦ false := by
        funext i
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0, rusComposed_slice_d0 hr z, h00]
        · exact rusComposed_slice_other .d i (Or.inr hi) z
      rw [hfun, decodeTwosComp_false]
    · simp only [↓reduceIte]
      rw [decodeTwosComp_eq_one_iff hr]
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0, rusComposed_slice_d0 hr z, h00]
        rfl
      · rw [rusComposed_slice_other .d i (Or.inr hi) z]
        simp [hi]

/-- The RUS loop body `[H(q_0), CNOT(q_0 → q_1)]` is overflow-free on `rusComposed r` for any
precision `r ≥ 2`. -/
theorem rusBody_noOverflow {r : ℕ} (hr : 2 ≤ r) :
    CircuitNoOverflow (rusComposed r) rusBodyGates := by
  rw [rusBodyGates, circuitNoOverflow_cons_iff, circuitNoOverflow_cons_iff]
  refine ⟨(gateNoOverflow_h_iff _ _).mpr ⟨by omega, fun x z ↦ ?_⟩,
    gateNoOverflow_cnot _ _ _ _, circuitNoOverflow_nil _⟩
  have hpow : (2 : ℤ) ≤ (2 ^ (r - 1) : ℤ) := by
    have h1 : 1 ≤ r - 1 := by omega
    have h2 : (2 ^ 1 : ℤ) ≤ (2 ^ (r - 1) : ℤ) :=
      pow_le_pow_right₀ (by norm_num) h1
    simpa using h2
  rw [rusComposed_coeff hr, rusComposed_coeff hr]
  cases x
  · simp
  · simp
  · simp
  · cases hz1 : z 1
    · simp [hz1]
      omega
    · simp [hz1]

/-- Appendix E (line 1237): after `H(q_0)` and `CNOT(q_0 → q_1)`, `k = 1`. -/
theorem rusAfterBody_scale (r : ℕ) : (rusAfterBody r).scale = 1 := by
  simp [rusAfterBody, rusBodyGates, rusComposed_scale]

private theorem rusAfterH_slice {r : ℕ} (hr : 2 ≤ r) (x : AmpComp) (i : Fin r)
    (z : Cslib.BitString (1 + 1)) :
    (applyGate (rusComposed r) (.h 0)).slice x i z =
      match x with
      | .d => decide (i.val = 0) && !(z 1)
      | _ => false := by
  have h1 : (fun j : Fin r ↦ (rusComposed r).slice x j (Function.update z 0 true)) =
      fun _ ↦ false := by
    funext j
    by_cases hcond : x = .d ∧ j.val = 0
    · obtain ⟨rfl, hj0⟩ := hcond
      have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq, rusComposed_slice_d0 hr]
      simp
    · have hother : x ≠ .d ∨ j.val ≠ 0 := by tauto
      exact rusComposed_slice_other x j hother _
  have hsame :
      (applyGate (rusComposed r) (.h 0)).slice x i z =
        (rusComposed r).slice x i (Function.update z 0 false) := by
    rw [applyGate_h_slice, h1, bitSub_false_right, bitAdd_false_right]
    cases z 0 <;> rfl
  rw [hsame]
  cases x with
  | a => exact rusComposed_slice_other .a i (Or.inl (by decide)) _
  | b => exact rusComposed_slice_other .b i (Or.inl (by decide)) _
  | c => exact rusComposed_slice_other .c i (Or.inl (by decide)) _
  | d =>
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, rusComposed_slice_d0 hr]
      simp
    · rw [rusComposed_slice_other .d i (Or.inr hi)]
      simp [hi]

/-- Exact `F_{d,total}^0 = (q_0 ∧ q_1) ∨ (¬q_0 ∧ ¬q_1)` after `H` and `CNOT` (line 1239). -/
theorem rusAfterBody_slice_d0 {r : ℕ} (hr : 2 ≤ r) (z : Cslib.BitString (1 + 1)) :
    (rusAfterBody r).slice .d ⟨0, by omega⟩ z = ((z 0 && z 1) || (!(z 0) && !(z 1))) := by
  rw [rusAfterBody, rusBodyGates, applyCircuit_cons, applyCircuit_cons, applyCircuit_nil,
    applyGate_cnot_slice, rusAfterH_slice hr]
  simp only [decide_true, Bool.true_and, Function.update_self]
  cases z 0 <;> cases z 1 <;> rfl

/-- All slices of `rusAfterBody r` other than `F_{d,total}^0` remain `false` (line 1237). -/
theorem rusAfterBody_slice_other {r : ℕ} (hr : 2 ≤ r) (x : AmpComp) (i : Fin r)
    (hother : x ≠ .d ∨ i.val ≠ 0) (z : Cslib.BitString (1 + 1)) :
    (rusAfterBody r).slice x i z = false := by
  rw [rusAfterBody, rusBodyGates, applyCircuit_cons, applyCircuit_cons, applyCircuit_nil,
    applyGate_cnot_slice, rusAfterH_slice hr]
  cases x with
  | a | b | c => rfl
  | d =>
    rcases hother with hne | hi
    · exact absurd rfl hne
    · simp [hi]

/-- Appendix E (line 1242): after state retention with `M[q_0] = 1`, `k = 1`. -/
theorem rusRetained_scale (r : ℕ) : (rusRetained r).scale = 1 := by
  rw [rusRetained, stateRetain_scale, rusAfterBody_scale]

/-- Appendix E (line 1244): after state retention with `M[q_0] = 1`, `F̂_{d,in}^0 = q_1`. -/
theorem rusRetained_slice_d0 {r : ℕ} (hr : 2 ≤ r) (t : Cslib.BitString 1) :
    (rusRetained r).slice .d ⟨0, by omega⟩ t = t 0 := by
  rw [rusRetained, stateRetain_slice, rusAfterBody_slice_d0 hr]
  have h0 : joinBits (fun _ : Fin 1 ↦ true) t 0 = true :=
    joinBits_castAdd (fun _ : Fin 1 ↦ true) t 0
  have h1 : joinBits (fun _ : Fin 1 ↦ true) t 1 = t 0 :=
    joinBits_natAdd (fun _ : Fin 1 ↦ true) t 0
  rw [h0, h1]
  cases t 0 <;> rfl

/-- All slices of `rusRetained r` other than `F̂_{d,in}^0` remain `false` (line 1242). -/
theorem rusRetained_slice_other {r : ℕ} (hr : 2 ≤ r) (x : AmpComp) (i : Fin r)
    (hother : x ≠ .d ∨ i.val ≠ 0) (t : Cslib.BitString 1) :
    (rusRetained r).slice x i t = false := by
  rw [rusRetained, stateRetain_slice]
  exact rusAfterBody_slice_other hr x i hother (joinBits (fun _ ↦ true) t)

/-- The retained state `rusRetained r` denotes `(1 / √2) |1⟩` on `q_1`. -/
theorem rusRetained_toState {r : ℕ} (hr : 2 ≤ r) :
    (rusRetained r).toState =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) := by
  ext t
  rw [BitSlicedState.toState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply, BitSlicedState.amp_eq, rusRetained_scale]
  have hscale : scaleFactorReal 1 = (Real.sqrt 2)⁻¹ := by
    have := scaleFactorReal_add_one 0
    simpa only [zero_add, scaleFactorReal_zero, one_mul] using this
  have hcoeff (x : AmpComp) :
      (rusRetained r).coeff x t =
        match x with
        | .d => if t 0 then 1 else 0
        | _ => 0 := by
    rw [BitSlicedState.coeff_eq]
    cases x with
    | a =>
      have hfun : (fun i : Fin r ↦ (rusRetained r).slice .a i t) = fun _ ↦ false :=
        funext fun i ↦ rusRetained_slice_other hr .a i (Or.inl (by decide)) t
      rw [hfun, decodeTwosComp_false]
    | b =>
      have hfun : (fun i : Fin r ↦ (rusRetained r).slice .b i t) = fun _ ↦ false :=
        funext fun i ↦ rusRetained_slice_other hr .b i (Or.inl (by decide)) t
      rw [hfun, decodeTwosComp_false]
    | c =>
      have hfun : (fun i : Fin r ↦ (rusRetained r).slice .c i t) = fun _ ↦ false :=
        funext fun i ↦ rusRetained_slice_other hr .c i (Or.inl (by decide)) t
      rw [hfun, decodeTwosComp_false]
    | d =>
      cases ht : t 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfun : (fun i : Fin r ↦ (rusRetained r).slice .d i t) = fun _ ↦ false := by
          funext i
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            rw [hi0, rusRetained_slice_d0 hr t, ht]
          · exact rusRetained_slice_other hr .d i (Or.inr hi) t
        rw [hfun, decodeTwosComp_false]
      · simp only [↓reduceIte]
        rw [decodeTwosComp_eq_one_iff hr]
        funext i
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [hi0, rusRetained_slice_d0 hr t, ht]
          rfl
        · rw [rusRetained_slice_other hr .d i (Or.inr hi) t]
          simp [hi]
  rw [hscale, hcoeff .a, hcoeff .b, hcoeff .c, hcoeff .d]
  have htiff : (t = fun _ : Fin 1 ↦ true) ↔ t 0 = true :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  cases ht : t 0
  · have hne : t ≠ fun _ ↦ true := fun h ↦ by
      have h1 := htiff.mp h
      simp [ht] at h1
    simp [hne]
  · have heq : t = fun _ ↦ true := htiff.mpr ht
    simp [heq]

/-- The squared norm (and WMC probability) of outcome `M[q_0] = 1` in the Appendix E RUS iteration
is exactly `1 / 2`. -/
theorem rusRetained_prob {r : ℕ} (hr : 2 ≤ r) :
    wmcProb (rusAfterBody r) (Finset.univ.filter fun z ↦ splitEx z = fun _ ↦ true) = 1 / 2 := by
  rw [← norm_stateRetain_sq,
    show stateRetain (rusAfterBody r) (fun _ ↦ true) = rusRetained r from rfl,
    rusRetained_toState hr, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), Cslib.Quantum.norm_ket, mul_one,
    inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Complete Algorithm 2 (`BDDSeqSimStep`) derivation for one iteration of the Appendix E RUS
circuit (`|0⟩_ex ⊗ |0⟩_in ↦ H, CNOT ↦ retain M[q_0] = 1`), yielding `rusRetained r` with exact
probability `1 / 2`. -/
theorem rusRetained_bddSeqSimStep {r : ℕ} (hr : 2 ≤ r) :
    BDDSeqSimStep
      [.cqc (rusBodyGates.map CircuitOp.gate : List (CircuitOp (1 + 1) 1))]
      (rusInInit r) 1 (rusExInit r) [] (fun _ ↦ true) (rusRetained r) (1 / 2) := by
  have hov := rusBody_noOverflow hr
  rw [rusBodyGates, circuitNoOverflow_cons_iff, circuitNoOverflow_cons_iff] at hov
  obtain ⟨hH, hC, _⟩ := hov
  refine BDDSeqSimStep.intro ⟨rusAfterBody r, 1, fun _ ↦ false, []⟩ ?_ rfl ?_
  · have heq :
        applyGate (applyGate (stateCompose (rusExInit r) (rusInInit r)) (.h 0))
            (.cnot 0 1 (by decide)) = rusAfterBody r := by
      simp [rusAfterBody, rusBodyGates, rusComposed]
    have hops :
        SimExecOps
          ⟨stateCompose (rusExInit r) (rusInInit r), 1, fun _ ↦ false, []⟩
          (rusBodyGates.map CircuitOp.gate : List (CircuitOp (1 + 1) 1))
          [] ⟨rusAfterBody r, 1, fun _ ↦ false, []⟩ := by
      refine SimExecOps.gate hH (SimExecOps.gate hC ?_)
      simp only [heq]
      exact SimExecOps.nil _
    exact SimExecBlocks.cqc hops (SimExecBlocks.nil _)
  · have hden : wmcProb (rusAfterBody r) Finset.univ = 1 := by
      rw [wmcProb_eq_measureProb, Cslib.Quantum.measureProb_univ, rusAfterBody,
        applyCircuit_sound _ _ (rusBody_noOverflow hr), Cslib.Quantum.Circuit.norm_eval]
      have hcomp := stateCompose_sound (rusExInit r) (rusInInit r) (j := fun _ ↦ false)
        (BitSlicedState.zeroState_scale 1 r) (BitSlicedState.toState_zeroState hr)
      have hnorm : ‖(rusComposed r).toState‖ = 1 := by
        rw [← (splitStateEquiv 1 1).norm_map, rusComposed, hcomp, Cslib.Quantum.norm_prodState,
          rusExInit, rusInInit, BitSlicedState.toState_zeroState hr, Cslib.Quantum.norm_ket,
          mul_one]
      rw [hnorm, one_pow]
    rw [rusRetained_prob hr, hden, div_one, one_mul]

/-! ### General Multi-Iteration Correctness of the RUS `X`-Gate Protocol (Section 2 & Appendix E) -/

/-- Exact unitary action `CNOT_{q_0 → q_1} ∘ (H ⊗ I)` of the RUS loop body on `Qubits (1 + 1)`. -/
noncomputable def rusUnitary :
    Cslib.Quantum.Qubits (1 + 1) ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (1 + 1) :=
  (toQuantumCircuit rusBodyGates).eval

/-- Single-qubit `X` gate on `Qubits 1`. -/
noncomputable def pauliX1 : Cslib.Quantum.Qubits 1 ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits 1 :=
  (CliffordTGate.x (0 : Fin 1)).toPlacedGate.eval

private theorem eval_rusBody_apply (Ψ : Cslib.Quantum.Qubits (1 + 1))
    (z : Cslib.BitString (1 + 1)) :
    (rusUnitary Ψ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Ψ.ofLp (Function.update (Function.update z 1 (z 1 ^^ z 0)) 0 false) +
          (if z 0 then (-1 : ℂ) else 1) *
            Ψ.ofLp (Function.update (Function.update z 1 (z 1 ^^ z 0)) 0 true)) := by
  simp only [rusUnitary, rusBodyGates, toQuantumCircuit_cons, toQuantumCircuit_nil,
    Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
  rw [eval_gate_cnot, eval_gate_h]
  have hw0 : Function.update z 1 (z 1 ^^ z 0) 0 = z 0 :=
    Function.update_of_ne (by decide) _ _
  rw [hw0]

/-- In the RUS `X`-gate SQC, observing ancilla outcome `0` leaves an arbitrary internal state `Φ`
unchanged up to the factor `1 / √2` (allowing exact loop retry). -/
theorem rus_step_zero (Φ : Cslib.Quantum.Qubits 1) :
    sqcUnitaryStep rusUnitary.toLinearIsometry (fun _ ↦ false) (fun _ ↦ false) Φ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Φ := by
  ext t
  rw [sqcUnitaryStep_apply, LinearIsometryEquiv.coe_toLinearIsometry, eval_rusBody_apply]
  simp only [splitStateEquiv_symm_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have h0 : joinBits (fun _ : Fin 1 ↦ false) t 0 = false :=
    joinBits_castAdd (fun _ : Fin 1 ↦ false) t 0
  have h1 : joinBits (fun _ : Fin 1 ↦ false) t 1 = t 0 :=
    joinBits_natAdd (fun _ : Fin 1 ↦ false) t 0
  set w0 : Cslib.BitString (1 + 1) :=
    Function.update (joinBits (fun _ : Fin 1 ↦ false) t) 1
      (joinBits (fun _ : Fin 1 ↦ false) t 1 ^^ joinBits (fun _ : Fin 1 ↦ false) t 0)
  have hsplit0 : splitEx (Function.update w0 0 false) = fun _ : Fin 1 ↦ false := by
    funext i; fin_cases i; simp
  have hsplit1 : splitEx (Function.update w0 0 true) ≠ fun _ : Fin 1 ↦ false := by
    intro h
    have := congrFun h 0
    simp at this
  have hsplitIn0 : splitIn (Function.update w0 0 false) = t := by
    funext i; fin_cases i
    simp [w0, h0, h1]
  rw [hsplit0, ite_eq_left rfl, ite_eq_right hsplit1, hsplitIn0, h0]
  simp

/-- In the RUS `X`-gate SQC, observing ancilla outcome `1` applies `X` (`pauliX1`) to an arbitrary
internal state `Φ` up to the factor `1 / √2` (terminating with the exact `X` gate). -/
theorem rus_step_one (Φ : Cslib.Quantum.Qubits 1) :
    sqcUnitaryStep rusUnitary.toLinearIsometry (fun _ ↦ false) (fun _ ↦ true) Φ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliX1 Φ := by
  have hX (t : Cslib.BitString 1) : (pauliX1 Φ).ofLp t = Φ.ofLp (fun _ ↦ !(t 0)) := by
    rw [pauliX1, eval_gate_x]
    apply congrArg (fun f ↦ Φ.ofLp f)
    funext i; fin_cases i; simp
  ext t
  rw [sqcUnitaryStep_apply, LinearIsometryEquiv.coe_toLinearIsometry, eval_rusBody_apply]
  simp only [splitStateEquiv_symm_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hX]
  have h0 : joinBits (fun _ : Fin 1 ↦ true) t 0 = true :=
    joinBits_castAdd (fun _ : Fin 1 ↦ true) t 0
  have h1 : joinBits (fun _ : Fin 1 ↦ true) t 1 = t 0 :=
    joinBits_natAdd (fun _ : Fin 1 ↦ true) t 0
  set w1 : Cslib.BitString (1 + 1) :=
    Function.update (joinBits (fun _ : Fin 1 ↦ true) t) 1
      (joinBits (fun _ : Fin 1 ↦ true) t 1 ^^ joinBits (fun _ : Fin 1 ↦ true) t 0)
  have hsplit0 : splitEx (Function.update w1 0 false) = fun _ : Fin 1 ↦ false := by
    funext i; fin_cases i; simp
  have hsplit1 : splitEx (Function.update w1 0 true) ≠ fun _ : Fin 1 ↦ false := by
    intro h
    have := congrFun h 0
    simp at this
  have hsplitIn0 : splitIn (Function.update w1 0 false) = fun _ : Fin 1 ↦ !(t 0) := by
    funext i; fin_cases i
    simp [w1, h0, h1]
  rw [hsplit0, ite_eq_left rfl, ite_eq_right hsplit1, hsplitIn0, h0]
  simp

private theorem rus_replicate_zero (Φ : Cslib.Quantum.Qubits 1) (k : ℕ) :
    sqcUnitaryUnnorm rusUnitary.toLinearIsometry Φ
      (List.replicate k (fun _ ↦ false, fun _ ↦ false)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) • Φ := by
  induction k generalizing Φ with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, sqcUnitaryUnnorm_cons, rus_step_zero]
    rw [ih, pow_succ, smul_smul, mul_comm]

/-- For any normalized input `|Φ⟩` on `q_1`, the RUS `X`-gate loop terminates on pattern `0^k 1`
with exact path probability `1 / 2^(k + 1)`. -/
theorem rus_termPathProb (Φ : Cslib.Quantum.Qubits 1) (hnorm : ‖Φ‖ = 1) (k : ℕ) :
    termPathProb rusUnitary.toLinearIsometry Φ (fun _ ↦ false) false k =
      (1 / 2 : ℝ) ^ (k + 1) := by
  rw [termPathProb_eq]
  have hrep :
      sqcUnitaryUnnorm rusUnitary.toLinearIsometry Φ
        (List.replicate k (fun _ ↦ false, fun _ ↦ false) ++
          [(fun _ ↦ false, fun _ ↦ true)]) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k + 1)) • pauliX1 Φ := by
    rw [sqcUnitaryUnnorm_append, rus_replicate_zero]
    simp only [sqcUnitaryUnnorm_cons, sqcUnitaryUnnorm_nil, sqcUnitaryStep_smul, rus_step_one,
      smul_smul, pow_succ]
  rw [show (!false) = true from rfl, hrep, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), pauliX1.norm_map,
    hnorm, mul_one, ← pow_mul, mul_comm (k + 1) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num),
    one_div]

/-- For any normalized input `|Φ⟩`, the cumulative termination probability of the RUS `X`-gate
loop within `k + 1` iterations is `1 - 1 / 2^(k + 1)`. -/
theorem rus_cumTermProb (Φ : Cslib.Quantum.Qubits 1) (hnorm : ‖Φ‖ = 1) (k : ℕ) :
    cumTermProb rusUnitary.toLinearIsometry Φ (fun _ ↦ false) false k =
      1 - (1 / 2 : ℝ) ^ (k + 1) := by
  have hcons := cumTermProb_add_survivalProb rusUnitary.toLinearIsometry Φ hnorm
    (fun _ ↦ false) false k
  have hsurv :
      survivalProb rusUnitary.toLinearIsometry Φ (fun _ ↦ false) false (k + 1) =
        (1 / 2 : ℝ) ^ (k + 1) := by
    rw [survivalProb_eq, rus_replicate_zero, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hnorm, mul_one,
      ← pow_mul, mul_comm (k + 1) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  linarith

/-- For any normalized input `|Φ⟩` and any termination index `k : ℕ`, the step-by-step normalized
internal state after observing `0^k 1` equals `X |Φ⟩` (`pauliX1 Φ`). -/
theorem rus_postMeasure_eq_not (Φ : Cslib.Quantum.Qubits 1) (hnorm : ‖Φ‖ = 1) (k : ℕ) :
    (sqcUnitaryNorm rusUnitary.toLinearIsometry Φ 1
      (List.replicate k (fun _ ↦ false, fun _ ↦ false) ++ [(fun _ ↦ false, fun _ ↦ true)])).1 =
      pauliX1 Φ := by
  set steps : List (Cslib.BitString 1 × Cslib.BitString 1) :=
    List.replicate k (fun _ ↦ false, fun _ ↦ false) ++ [(fun _ ↦ false, fun _ ↦ true)]
  have hunnorm :
      sqcUnitaryUnnorm rusUnitary.toLinearIsometry Φ steps =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k + 1)) • pauliX1 Φ := by
    rw [sqcUnitaryUnnorm_append, rus_replicate_zero]
    simp only [sqcUnitaryUnnorm_cons, sqcUnitaryUnnorm_nil, sqcUnitaryStep_smul, rus_step_one,
      smul_smul, pow_succ]
  have hnorm_val :
      ‖sqcUnitaryUnnorm rusUnitary.toLinearIsometry Φ steps‖ = ((Real.sqrt 2)⁻¹ : ℝ) ^ (k + 1) := by
    rw [hunnorm, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), pauliX1.norm_map, hnorm, mul_one]
  have hpos : 0 < ((Real.sqrt 2)⁻¹ : ℝ) ^ (k + 1) := by positivity
  have hne : sqcUnitaryUnnorm rusUnitary.toLinearIsometry Φ steps ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_val
    linarith
  have hmain := (sqcUnitary_unnorm_eq_norm rusUnitary.toLinearIsometry Φ hnorm steps hne).2
  rw [← hmain, hnorm_val, hunnorm, smul_smul]
  have hcancel :
      ((((((Real.sqrt 2)⁻¹ : ℝ) ^ (k + 1))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k + 1)) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos),
      Complex.ofReal_one]
  rw [hcancel, one_smul]

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses for Algorithms 1–2 and Theorems 1–3 -/

/-- Joint non-degenerate witness for Algorithm 1 (`simulator_sound`) with a genuine `while`-loop
(`CircuitBlock.sqc`), mid-circuit measurement (`HandleMeasure`), and Clifford+T gates `H`, `T`,
and `CNOT` on `n = 2` qubits, `r = 3` bit slices, and `c = 1` classical bit: starting from `|00⟩`,
the loop runs while `clbits 0 = false`, applies `H(q_0)`, `T(q_0)`, `CNOT(q_0 → q_1)`, and
`measure(q_0 → c_0)`, terminates on outcome `true`, and achieves exact path probability `1 / 2`
with `clbits 0 = true`. -/
theorem simulator_while_loop_witness :
    let body : List (CircuitBlock 2 1) :=
      [.cqc [.gate (.h 0), .gate (.tGate 0), .gate (.cnot 0 1 (by decide)),
             .measure 0 0 false]]
    let prog : List (CircuitBlock 2 1) :=
      [.sqc (fun cl ↦ !(cl 0)) body]
    ∃ cfg' : SimConfig 2 3 1,
      SimExecBlocks (SimConfig.init 2 3 1) prog [true] cfg' ∧
      QuantumExecBlocks (QuantumConfig.init 2 1) prog [true] cfg'.toQuantum ∧
      cfg'.pGlobal = 1 / 2 ∧
      cfg'.clbits 0 = true := by
  intro body prog
  set s0 := (SimConfig.init 2 3 1).state
  have hs0 : s0 = rusComposed 3 := by
    ext x i z
    · simp [s0, rusComposed_scale]
    · simp only [s0, SimConfig.init_state, BitSlicedState.zeroState_slice]
      cases x with
      | a => exact (rusComposed_slice_other .a i (Or.inl (by decide)) z).symm
      | b => exact (rusComposed_slice_other .b i (Or.inl (by decide)) z).symm
      | c => exact (rusComposed_slice_other .c i (Or.inl (by decide)) z).symm
      | d =>
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, by norm_num⟩ := Fin.ext hi
          rw [hi0, rusComposed_slice_d0 (by norm_num) z]
          simp only [decide_true, Bool.true_and]
          have hiff : (z = fun _ : Fin 2 ↦ false) ↔ (z 0 = false ∧ z 1 = false) := by
            simp [funext_iff, Fin.forall_fin_two]
          cases h0 : z 0 <;> cases h1 : z 1 <;> simp [hiff, h0, h1]
        · simp only [hi, decide_false, Bool.false_and]
          exact (rusComposed_slice_other .d i (Or.inr hi) z).symm
  have hH_ov : GateNoOverflow s0 (.h 0) := by
    rw [hs0]
    have hov := rusBody_noOverflow (r := 3) (by norm_num)
    rw [rusBodyGates, circuitNoOverflow_cons_iff] at hov
    exact hov.1
  set s1 := applyGate s0 (.h 0)
  have hT_ov : GateNoOverflow s1 (.tGate 0) := by
    rw [gateNoOverflow_tGate_iff]
    refine ⟨by norm_num, fun z _ ↦ ?_⟩
    have hcoeff0 : s1.coeff .a z = 0 := by
      rw [BitSlicedState.coeff_eq]
      have hfun : (fun i : Fin 3 ↦ s1.slice .a i z) = fun _ ↦ false := by
        funext i
        rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num)]
      rw [hfun, decodeTwosComp_false]
    rw [hcoeff0]
    norm_num
  set s2 := applyGate s1 (.tGate 0)
  set s3 := applyGate s2 (.cnot 0 1 (by decide))
  set cfg3 : SimConfig 2 3 1 := ⟨s3, 1, fun _ ↦ false, []⟩
  set cfgFinal := handleMeasure cfg3 0 0 false true
  have hexec : SimExecBlocks (SimConfig.init 2 3 1) prog [true] cfgFinal := by
    have hbody : SimExecBlocks (SimConfig.init 2 3 1) body [true] cfgFinal := by
      have hcfg3_eq :
          ({ state := s3, pGlobal := (SimConfig.init 2 3 1).pGlobal,
             clbits := (SimConfig.init 2 3 1).clbits,
             deferred := (SimConfig.init 2 3 1).deferred } : SimConfig 2 3 1) = cfg3 := by
        ext <;> simp [cfg3]
      have hops :
          SimExecOps (SimConfig.init 2 3 1)
            [.gate (.h 0), .gate (.tGate 0), .gate (.cnot 0 1 (by decide)),
             .measure 0 0 false] [true] cfgFinal := by
        refine SimExecOps.gate hH_ov (SimExecOps.gate hT_ov
          (SimExecOps.gate (gateNoOverflow_cnot _ _ _ _) ?_))
        change SimExecOps
          { state := s3, pGlobal := (SimConfig.init 2 3 1).pGlobal,
            clbits := (SimConfig.init 2 3 1).clbits,
            deferred := (SimConfig.init 2 3 1).deferred }
          [.measure 0 0 false] [true] cfgFinal
        rw [hcfg3_eq]
        exact SimExecOps.measure_mid true (SimExecOps.nil _)
      simpa only [List.append_nil] using SimExecBlocks.cqc hops (SimExecBlocks.nil _)
    have hclFinal : cfgFinal.clbits 0 = true := by
      simp [cfgFinal]
    have hloopEnd : SimExecBlocks cfgFinal [.sqc (fun cl ↦ !(cl 0)) body] [] cfgFinal :=
      SimExecBlocks.sqc_false (by simp [hclFinal]) (SimExecBlocks.nil _)
    simpa only [List.append_nil] using
      SimExecBlocks.sqc_true (by simp) hbody hloopEnd
  obtain ⟨hqExec, hpNorm⟩ := simulator_sound (by norm_num) hexec
  have hprob : cfgFinal.pGlobal = 1 / 2 := by
    rw [hpNorm]
    have hproj_norm :
        ‖cfgFinal.state.toState‖ ^ 2 =
          Cslib.Quantum.measureProb s3.toState (Finset.univ.filter fun z ↦ z 0 = true) := by
      simpa only [cfgFinal, handleMeasure_mid_state] using norm_midMeasure_sq s3 0 true
    rw [hproj_norm]
    have hT_norm (z : Cslib.BitString 2) : ‖s2.toState.ofLp z‖ = ‖s1.toState.ofLp z‖ := by
      rw [show s2 = applyGate s1 (.tGate 0) from rfl, applyGate_sound s1 (.tGate 0) hT_ov,
        eval_gate_tGate, norm_mul]
      cases z 0
      · simp
      · simp
    have hCNOT_amp (z : Cslib.BitString 2) :
        s3.toState.ofLp z = s2.toState.ofLp (Function.update z 1 (z 1 ^^ z 0)) := by
      rw [show s3 = applyGate s2 (.cnot 0 1 (by decide)) from rfl,
        applyGate_sound s2 (.cnot 0 1 (by decide)) (gateNoOverflow_cnot _ _ _ _),
        eval_gate_cnot]
    have hs1_amp (z : Cslib.BitString 2) :
        ‖s1.toState.ofLp z‖ ^ 2 = if z 1 = false then 1 / 2 else 0 := by
      have hscale1 : s1.scale = 1 := by
        rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, applyGate_h_scale, rusComposed_scale]
        norm_num
      have hcoeff1 (x : AmpComp) :
          s1.coeff x z = match x with | .d => if !(z 1) then 1 else 0 | _ => 0 := by
        rw [BitSlicedState.coeff_eq]
        cases x with
        | a =>
          have hfun : (fun i : Fin 3 ↦ s1.slice .a i z) = fun _ ↦ false :=
            funext fun i ↦ by
              rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num)]
          rw [hfun, decodeTwosComp_false]
        | b =>
          have hfun : (fun i : Fin 3 ↦ s1.slice .b i z) = fun _ ↦ false :=
            funext fun i ↦ by
              rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num)]
          rw [hfun, decodeTwosComp_false]
        | c =>
          have hfun : (fun i : Fin 3 ↦ s1.slice .c i z) = fun _ ↦ false :=
            funext fun i ↦ by
              rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num)]
          rw [hfun, decodeTwosComp_false]
        | d =>
          cases hz1 : z 1
          · simp only [Bool.not_false, ↓reduceIte]
            rw [decodeTwosComp_eq_one_iff (by norm_num)]
            funext i
            rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num), hz1]
            simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hfun : (fun i : Fin 3 ↦ s1.slice .d i z) = fun _ ↦ false := by
              funext i
              rw [show s1 = applyGate s0 (.h 0) from rfl, hs0, rusAfterH_slice (by norm_num), hz1]
              simp
            rw [hfun, decodeTwosComp_false]
      rw [BitSlicedState.toState_apply, BitSlicedState.amp_eq, hscale1,
        hcoeff1 .a, hcoeff1 .b, hcoeff1 .c, hcoeff1 .d, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scaleFactorReal_pos _),
        scaleFactorReal_sq]
      cases z 1
      · simp
      · simp
    unfold Cslib.Quantum.measureProb
    have hsum2 :
        ∑ z ∈ Finset.univ.filter (fun z : Cslib.BitString 2 ↦ z 0 = true),
          ‖s3.toState.ofLp z‖ ^ 2 =
        ‖s3.toState.ofLp (fun i ↦ if i = 0 then true else false)‖ ^ 2 +
          ‖s3.toState.ofLp (fun _ ↦ true)‖ ^ 2 := by
      have hset :
          Finset.univ.filter (fun z : Cslib.BitString 2 ↦ z 0 = true) =
            {(fun i : Fin 2 ↦ if i = 0 then true else false), (fun _ : Fin 2 ↦ true)} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, funext_iff, Fin.forall_fin_two]
        cases z 0 <;> cases z 1 <;> simp
      rw [hset, Finset.sum_pair (by intro h; have := congrFun h 1; simp at this)]
    rw [hsum2, hCNOT_amp, hCNOT_amp, hT_norm, hT_norm, hs1_amp, hs1_amp]
    norm_num
  exact ⟨cfgFinal, hexec, hqExec, hprob, by simp [cfgFinal]⟩

/-- Joint non-degenerate intended-domain witness for Corollary 1 (`midMeasureMulti_sound`),
Theorem 3 (`stateRetain_sound`, `stateRetain_partialTraceLeft`), and `wmcProb_eq_measureProb`
on `m = 2` external qubits, `l = 1` internal qubit, and `r = 3` bit slices with nontrivial
complex `ω` amplitudes and negative signed coefficients. -/
theorem multiQubit_complex_witness :
    ∃ (ψ : BitSlicedState (2 + 1) 3) (M : Cslib.BitString 2),
      ‖(stateRetain ψ M).toState‖ ^ 2 = 1 / 2 ∧
      (midMeasureMulti ψ M).toState =
        Cslib.Quantum.projOutcomes (fun z ↦ splitEx z = M) ψ.toState ∧
      Cslib.Quantum.pureState (stateRetain ψ M).toState =
        Cslib.Quantum.partialTraceLeft
          (Cslib.Quantum.pureState (splitStateEquiv 2 1 (midMeasureMulti ψ M).toState)) := by
  let ψ : BitSlicedState (2 + 1) 3 :=
    { scale := 1
      slice := fun x i z ↦
        match x with
        | .c => decide (i.val = 0) && decide (z 0 = true ∧ z 1 = false ∧ z 2 = true)
        | .b => decide (z 0 = false ∧ z 1 = true ∧ z 2 = false)
        | _ => false }
  let M : Cslib.BitString 2 := fun i ↦ if i = 0 then true else false
  refine ⟨ψ, M, ?_, midMeasureMulti_sound ψ M, stateRetain_partialTraceLeft ψ M⟩
  rw [norm_stateRetain_sq, wmcProb_eq_measureProb]
  unfold Cslib.Quantum.measureProb
  have hsingle :
      Finset.univ.filter (fun z : Cslib.BitString (2 + 1) ↦ splitEx z = M) =
        {(fun i : Fin 3 ↦ if i = 0 then true else false),
         (fun i : Fin 3 ↦ if i = 1 then false else true)} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have h0 : z 0 = true := by
        have hc := congrFun h 0
        rw [splitEx_apply] at hc
        simpa [M] using hc
      have h1 : z 1 = false := by
        have hc := congrFun h 1
        rw [splitEx_apply] at hc
        simpa [M] using hc
      cases h2 : z 2
      · left; funext i; fin_cases i <;> simp [h0, h1, h2]
      · right; funext i; fin_cases i <;> simp [h0, h1, h2]
    · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [splitEx_apply, M]
  have hne :
      (fun i : Fin 3 ↦ if i = 0 then true else false) ≠
        (fun i : Fin 3 ↦ if i = 1 then false else true) := by
    intro h
    have := congrFun h 2
    simp at this
  have hnorm_z0 :
      ‖ψ.toState.ofLp (fun i : Fin 3 ↦ if i = 0 then true else false)‖ ^ 2 = 0 := by
    rw [BitSlicedState.toState_apply, BitSlicedState.amp_eq]
    have hc (x : AmpComp) : ψ.coeff x (fun i : Fin 3 ↦ if i = 0 then true else false) = 0 := by
      rw [BitSlicedState.coeff_eq]
      have hfun : (fun i : Fin 3 ↦ ψ.slice x i (fun j ↦ if j = 0 then true else false)) =
          fun _ ↦ false := by
        funext i; cases x <;> simp [ψ]
      rw [hfun, decodeTwosComp_false]
    rw [hc .a, hc .b, hc .c, hc .d]
    simp
  have hnorm_z1 :
      ‖ψ.toState.ofLp (fun i : Fin 3 ↦ if i = 1 then false else true)‖ ^ 2 = 1 / 2 := by
    rw [BitSlicedState.toState_apply, BitSlicedState.amp_eq]
    have ha : ψ.coeff .a (fun i : Fin 3 ↦ if i = 1 then false else true) = 0 := by
      rw [BitSlicedState.coeff_eq]; exact decodeTwosComp_false 3
    have hb : ψ.coeff .b (fun i : Fin 3 ↦ if i = 1 then false else true) = 0 := by
      rw [BitSlicedState.coeff_eq]
      have hfun : (fun i : Fin 3 ↦ ψ.slice .b i (fun j ↦ if j = 1 then false else true)) =
          fun _ ↦ false := by
        funext i; simp [ψ]
      rw [hfun, decodeTwosComp_false]
    have hd : ψ.coeff .d (fun i : Fin 3 ↦ if i = 1 then false else true) = 0 := by
      rw [BitSlicedState.coeff_eq]; exact decodeTwosComp_false 3
    have hc : ψ.coeff .c (fun i : Fin 3 ↦ if i = 1 then false else true) = 1 := by
      rw [BitSlicedState.coeff_eq, decodeTwosComp_eq_one_iff (by norm_num)]
      funext i; simp [ψ]
    rw [ha, hb, hc, hd, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (scaleFactorReal_pos _), scaleFactorReal_sq, norm_sq_ampEval]
    norm_num [ψ]
  rw [hsingle, Finset.sum_pair hne, hnorm_z0, hnorm_z1, zero_add]

end Papers.arxiv_2605_14881
