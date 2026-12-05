/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.QCMASim
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slot and Pauli-Rotation Semantics for the `QCMA` Simulator (`Prop 4.1`)

Proves the per-slot classical and Hadamard semantics (`classicalRun_simClassicalSlotCodes`,
`eval_condHadamardLoop_apply`, `eval_condHadamardOne_apply`) and the local Pauli-rotation
expectation identity (`pauliRot_parity_expect`) used by `QCMASimEval` and `QCMASimProb`.
-/

public section

namespace Papers.arxiv_2606_19545

open scoped InnerProductSpace
open Cslib.Quantum Matrix Finset

/-! ### Simulator state invariant for valid flags -/

/-- Amplitude of a single qubit in `|0⟩` (`isPlus = false`) or `|+⟩` (`isPlus = true`). -/
@[expose] noncomputable def bitAmp (isPlus b : Bool) : ℂ :=
  if isPlus then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else if b then 0 else 1

@[simp] theorem bitAmp_true (b : Bool) : bitAmp true b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

theorem bitAmp_false (b : Bool) : bitAmp false b = if b then 0 else 1 := by rfl

@[simp] theorem bitAmp_false_false : bitAmp false false = 1 := by rfl

@[simp] theorem bitAmp_false_true : bitAmp false true = 0 := by rfl

theorem sum_norm_sq_bitAmp (isPlus : Bool) :
    ∑ b : Bool, ‖bitAmp isPlus b‖ ^ 2 = 1 := by
  rw [Fintype.sum_bool]
  cases isPlus
  · simp [bitAmp]
  · simp only [bitAmp, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Predicate stating that the read-only flag wires of `X₀` encode `(C, P, signBit, M)`. -/
@[expose] def SimFlagsMatch (L : SimLayout) (X₀ : Fin L.width → Bool) (C : StatePrepCircuit)
    (P : PauliString C.outQubits) (signBit : Bool) (M : ℕ) : Prop :=
  readBit X₀ L.validWire = true ∧
  readBit X₀ L.signWire = signBit ∧
  (∀ i < L.n,
    readBit X₀ (L.pSdagWire i) =
      (if h : i < C.outQubits then decide (P ⟨i, h⟩ = .Y) else false) ∧
    readBit X₀ (L.pHWire i) =
      (if h : i < C.outQubits then decide (P ⟨i, h⟩ = .X ∨ P ⟨i, h⟩ = .Y) else false) ∧
    readBit X₀ (L.pParWire i) =
      (if h : i < C.outQubits then decide (P ⟨i, h⟩ ≠ .I) else false)) ∧
  (∀ b < L.kPrec, readBit X₀ (L.mBitWire b) = M.testBit b) ∧
  (∀ s < L.n, match C.gates[s]? with
    | some (true, t, []) =>
      readBit X₀ (L.hasC1Wire s) = false ∧
      readBit X₀ (L.hasC2Wire s) = false ∧
      (∀ i < L.n, readBit X₀ (L.hFlagWire s i) = decide (i = t)) ∧
      (∀ i < L.n, readBit X₀ (L.c1FlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.c2FlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.tFlagWire s i) = false)
    | some (false, t, cs) =>
      readBit X₀ (L.hasC1Wire s) = decide (1 ≤ cs.length) ∧
      readBit X₀ (L.hasC2Wire s) = decide (2 ≤ cs.length) ∧
      (∀ i < L.n, readBit X₀ (L.hFlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.c1FlagWire s i) =
        decide (1 ≤ cs.length ∧ cs.getD 0 L.n = i)) ∧
      (∀ i < L.n, readBit X₀ (L.c2FlagWire s i) =
        decide (2 ≤ cs.length ∧ cs.getD 1 L.n = i)) ∧
      (∀ i < L.n, readBit X₀ (L.tFlagWire s i) = decide (i = t))
    | _ =>
      readBit X₀ (L.hasC1Wire s) = false ∧
      readBit X₀ (L.hasC2Wire s) = false ∧
      (∀ i < L.n, readBit X₀ (L.hFlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.c1FlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.c2FlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.tFlagWire s i) = false))

/-- Swap bits `a` and `b` in a basis string `x : Fin W → Bool`. -/
private def swapBits {W : ℕ} (a b : Fin W) (x : Fin W → Bool) : Fin W → Bool :=
  fun q => if q = a then x b else if q = b then x a else x q

private theorem swapBits_involutive {W : ℕ} (a b : Fin W) (x : Fin W → Bool) :
    swapBits a b (swapBits a b x) = x := by
  funext q
  by_cases ha : q = a
  · subst ha
    by_cases hab : q = b
    · subst hab; simp [swapBits]
    · simp [swapBits, Ne.symm hab]
  · by_cases hb : q = b
    · subst hb; simp [swapBits, ha]
    · simp [swapBits, ha, hb]

private theorem classicalRun_cswapCodes {W ctrl a b : ℕ}
    (hc : ctrl < W) (ha : a < W) (hb : b < W) (hca : ctrl ≠ a) (_hcb : ctrl ≠ b) (hab : a ≠ b)
    (x : Fin W → Bool) :
    GateCode.classicalRun (cswapCodes ctrl a b) x =
      if x ⟨ctrl, hc⟩ then swapBits ⟨a, ha⟩ ⟨b, hb⟩ x else x := by
  funext q
  have hbit : GateCode.classicalRun (cswapCodes ctrl a b) x q =
      readBit (GateCode.classicalRun (cswapCodes ctrl a b) x) q.val := by
    simp [readBit, q.isLt]
  rw [hbit]
  simp only [cswapCodes_eq, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
    List.all_nil, Bool.and_true, ha, hb, and_true]
  have hxc : readBit x ctrl = x ⟨ctrl, hc⟩ := by simp [readBit, hc]
  have hxa : readBit x a = x ⟨a, ha⟩ := by simp [readBit, ha]
  have hxb : readBit x b = x ⟨b, hb⟩ := by simp [readBit, hb]
  have hxq : readBit x q.val = x q := by simp [readBit, q.isLt]
  rw [hxc]
  by_cases hqa : q.val = a
  · have hqeq : q = ⟨a, ha⟩ := Fin.ext hqa
    subst hqeq; rw [hxa, hxb]
    cases h1 : x ⟨ctrl, hc⟩ <;> cases h2 : x ⟨a, ha⟩ <;> cases h3 : x ⟨b, hb⟩ <;>
      simp [swapBits, h2, h3, hca, hab, hab.symm]
  · by_cases hqb : q.val = b
    · have hqeq : q = ⟨b, hb⟩ := Fin.ext hqb
      subst hqeq; rw [hxa, hxb]
      cases h1 : x ⟨ctrl, hc⟩ <;> cases h2 : x ⟨a, ha⟩ <;> cases h3 : x ⟨b, hb⟩ <;>
        simp [swapBits, Fin.ext_iff, h2, h3, hca, hab.symm]
    · have h1 : q ≠ ⟨a, ha⟩ := fun h => hqa (congrArg Fin.val h)
      have h2 : q ≠ ⟨b, hb⟩ := fun h => hqb (congrArg Fin.val h)
      cases x ⟨ctrl, hc⟩ <;> simp [hqa, hqb, hxq, swapBits, h1, h2]

/-- Action of `condHadamardOneCodes flag t anc` on any vector whose support fixes `flag` to `b`.
-/
theorem eval_condHadamardOne_apply {W flag t anc : ℕ}
    (hf : flag < W) (ht : t < W) (ha : anc < W)
    (hft : flag ≠ t) (hfa : flag ≠ anc) (hta : t ≠ anc)
    {b : Bool} {ψ : Qubits W} (hψ : ∀ y, y ⟨flag, hf⟩ ≠ b → ψ.ofLp y = 0)
    (y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W (condHadamardOneCodes flag t anc)) ψ).ofLp y =
      (Circuit.eval (Circuit.ofCodes W [(true, if b then t else anc, [])]) ψ).ofLp y := by
  have hcl := isClassical_cswapCodes hf ht ha hft hfa hta
  have hinv (z : Fin W → Bool) :
      GateCode.classicalUnrun (cswapCodes flag t anc) z =
        GateCode.classicalRun (cswapCodes flag t anc) z := by
    have hself : GateCode.classicalRun (cswapCodes flag t anc)
        (GateCode.classicalRun (cswapCodes flag t anc) z) = z := by
      by_cases hz : z ⟨flag, hf⟩ = true
      · have hz' : swapBits ⟨t, ht⟩ ⟨anc, ha⟩ z ⟨flag, hf⟩ = true := by
          simpa [swapBits, Fin.ext_iff, hft, hfa] using hz
        simp only [classicalRun_cswapCodes hf ht ha hft hfa hta, hz, hz', ↓reduceIte,
          swapBits_involutive]
      · simp [classicalRun_cswapCodes hf ht ha hft hfa hta, hz]
    simpa [hself] using
      (GateCode.classicalUnrun_classicalRun hcl
        (GateCode.classicalRun (cswapCodes flag t anc) z))
  rw [condHadamardOneCodes_eq]
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_apply hcl, hinv, eval_hadamard_apply ha]
  simp_rw [Circuit.eval_ofCodes_apply hcl, hinv]
  by_cases hyf : y ⟨flag, hf⟩ = b
  · cases b
    · simp only [classicalRun_cswapCodes hf ht ha hft hfa hta, hyf, Bool.false_eq_true, ↓reduceIte]
      rw [eval_hadamard_apply ha]
      refine Finset.sum_congr rfl fun c _ => ?_
      have huf : Function.update y ⟨anc, ha⟩ c ⟨flag, hf⟩ = false := by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hfa]), hyf]
      simp only [huf, Bool.false_eq_true, ↓reduceIte]
    · simp only [classicalRun_cswapCodes hf ht ha hft hfa hta, hyf, ↓reduceIte]
      rw [eval_hadamard_apply ht]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hswa : swapBits ⟨t, ht⟩ ⟨anc, ha⟩ y ⟨anc, ha⟩ = y ⟨t, ht⟩ := by
        simp [swapBits, Fin.ext_iff, hta.symm]
      have huf : Function.update (swapBits ⟨t, ht⟩ ⟨anc, ha⟩ y) ⟨anc, ha⟩ c ⟨flag, hf⟩ = true := by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hfa])]
        simpa [swapBits, Fin.ext_iff, hft, hfa] using hyf
      have hsw2 : swapBits ⟨t, ht⟩ ⟨anc, ha⟩
          (Function.update (swapBits ⟨t, ht⟩ ⟨anc, ha⟩ y) ⟨anc, ha⟩ c) =
          Function.update y ⟨t, ht⟩ c := by
        funext q
        by_cases hqt : q = ⟨t, ht⟩
        · subst hqt; simp [swapBits]
        · by_cases hqa : q = ⟨anc, ha⟩
          · subst hqa
            have hne_ta : (⟨t, ht⟩ : Fin W) ≠ ⟨anc, ha⟩ := fun h => hta (congrArg Fin.val h)
            simp [swapBits, hne_ta, hne_ta.symm]
          · simp [swapBits, hqt, hqa]
      simp only [huf, ↓reduceIte, hswa, hsw2]
  · -- Outside the support (`y flag ≠ b`), both sides vanish.
    have h0_rhs :
        (Circuit.eval (Circuit.ofCodes W [(true, if b then t else anc, [])]) ψ).ofLp y = 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval_hadamard_apply ha]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hψ _ (by rw [Function.update_of_ne (by simp [Fin.ext_iff, hfa])]; exact hyf), mul_zero]
      · simp only [↓reduceIte]
        rw [eval_hadamard_apply ht]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hψ _ (by rw [Function.update_of_ne (by simp [Fin.ext_iff, hft])]; exact hyf), mul_zero]
    rw [h0_rhs]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hflag_pres : ∀ z : Fin W → Bool,
        (GateCode.classicalRun (cswapCodes flag t anc) z) ⟨flag, hf⟩ = z ⟨flag, hf⟩ := fun z => by
      rw [classicalRun_cswapCodes hf ht ha hft hfa hta]
      split_ifs <;> simp [swapBits, Fin.ext_iff, hft, hfa]
    have hne : (GateCode.classicalRun (cswapCodes flag t anc)
        (Function.update (GateCode.classicalRun (cswapCodes flag t anc) y) ⟨anc, ha⟩ c))
        ⟨flag, hf⟩ ≠ b := by
      rw [hflag_pres, Function.update_of_ne (by simp [Fin.ext_iff, hfa]), hflag_pres]
      exact hyf
    rw [hψ _ hne, mul_zero]

/-- Action of `condHadamardLoopCodes` when `hFlag` is either all-false (applies `H` to `anc`) or
one-hot at `t₀ < n` (applies `H` to `sim t₀`). -/
theorem eval_condHadamardLoop_apply {W n anc : ℕ} {hFlag sim : ℕ → ℕ}
    (hfh : ∀ i < n, hFlag i < W)
    (hsh : ∀ i < n, sim i < W)
    (hah : anc < W)
    (hdisj_fs : ∀ i < n, ∀ j < n, hFlag i ≠ sim j)
    (hdisj_fa : ∀ i < n, hFlag i ≠ anc)
    (hdisj_sa : ∀ i < n, sim i ≠ anc)
    {X₀ : Fin W → Bool} {ψ : Qubits W}
    (hψ : ∀ y, (∃ i, ∃ hi : i < n, y ⟨hFlag i, hfh i hi⟩ ≠ X₀ ⟨hFlag i, hfh i hi⟩) → ψ.ofLp y = 0)
    (target? : Option (Fin n))
    (hmatch : ∀ i (hi : i < n), X₀ ⟨hFlag i, hfh i hi⟩ = decide (target?.map Fin.val = some i))
    (y : Fin W → Bool) :
    (Circuit.eval (Circuit.ofCodes W (condHadamardLoopCodes hFlag sim n anc)) ψ).ofLp y =
      (Circuit.eval (Circuit.ofCodes W
        [(true, match target? with | some t₀ => sim t₀.val | none => anc, [])]) ψ).ofLp y := by
  let sw := (List.range n).flatMap fun i => cswapCodes (hFlag i) (sim i) anc
  have hcl : GateCode.IsClassical W sw := by
    refine GateCode.IsClassical.flatMap fun i hi => ?_
    have hi' := List.mem_range.mp hi
    exact isClassical_cswapCodes (hfh i hi') (hsh i hi') hah (hdisj_fs i hi' i hi')
      (hdisj_fa i hi') (hdisj_sa i hi')
  have hsw_flag (z : Fin W → Bool) (i : ℕ) (hi : i < n) :
      (GateCode.classicalRun sw z) ⟨hFlag i, hfh i hi⟩ = z ⟨hFlag i, hfh i hi⟩ := by
    have hbit : readBit (GateCode.classicalRun sw z) (hFlag i) =
        readBit z (hFlag i) := by
      refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) z
      obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have hj' := List.mem_range.mp hj
      simp only [cswapCodes_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact (hdisj_fs i hi j hj').symm
      · exact (hdisj_fa i hi).symm
      · exact (hdisj_fs i hi j hj').symm
    simpa [readBit, hfh i hi] using hbit
  have hsw_eval (z : Fin W → Bool)
      (hz : ∀ i (hi : i < n), z ⟨hFlag i, hfh i hi⟩ = X₀ ⟨hFlag i, hfh i hi⟩) :
      GateCode.classicalRun sw z =
        match target? with
        | some t₀ => swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ z
        | none => z := by
    suffices h : ∀ k ≤ n,
        GateCode.classicalRun ((List.range k).flatMap fun i => cswapCodes (hFlag i) (sim i) anc) z =
          match target? with
          | some t₀ =>
            if t₀.val < k then swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ z else z
          | none => z by
      have hres := h n le_rfl
      cases target? with
      | none => exact hres
      | some t₀ => simpa [t₀.isLt] using hres
    intro k hk
    induction k with
    | zero => cases target? <;> simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append, ih (by omega)]
      have hkf : k < n := by omega
      have hzf : z ⟨hFlag k, hfh k hkf⟩ = decide (target?.map Fin.val = some k) := by
        rw [hz k hkf, hmatch k hkf]
      cases target? with
      | none =>
        rw [classicalRun_cswapCodes (hfh k hkf) (hsh k hkf) hah (hdisj_fs k hkf k hkf)
          (hdisj_fa k hkf) (hdisj_sa k hkf)]
        simp [hzf]
      | some t₀ =>
        dsimp only
        by_cases hlt : t₀.val < k
        · have hlt1 : t₀.val < k + 1 := by omega
          have hne : t₀.val ≠ k := by omega
          rw [ite_eq_left hlt, ite_eq_left hlt1,
            classicalRun_cswapCodes (hfh k hkf) (hsh k hkf) hah (hdisj_fs k hkf k hkf)
              (hdisj_fa k hkf) (hdisj_sa k hkf)]
          have hf0 : swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ z
              ⟨hFlag k, hfh k hkf⟩ = false := by
            simp [swapBits, Fin.ext_iff, hdisj_fs k hkf t₀.val t₀.isLt, hdisj_fa k hkf, hzf, hne]
          simp [hf0]
        · by_cases heq : t₀.val = k
          · have hlt1 : t₀.val < k + 1 := by omega
            rw [ite_eq_right hlt, ite_eq_left hlt1,
              classicalRun_cswapCodes (hfh k hkf) (hsh k hkf) hah (hdisj_fs k hkf k hkf)
                (hdisj_fa k hkf) (hdisj_sa k hkf)]
            simp [hzf, heq]
          · have hnot1 : ¬(t₀.val < k + 1) := by omega
            rw [ite_eq_right hlt, ite_eq_right hnot1,
              classicalRun_cswapCodes (hfh k hkf) (hsh k hkf) hah (hdisj_fs k hkf k hkf)
                (hdisj_fa k hkf) (hdisj_sa k hkf)]
            simp [hzf, heq]
  have hsw_unrun (z : Fin W → Bool)
      (hz : ∀ i (hi : i < n), z ⟨hFlag i, hfh i hi⟩ = X₀ ⟨hFlag i, hfh i hi⟩) :
      GateCode.classicalUnrun sw z = GateCode.classicalRun sw z := by
    have hself : GateCode.classicalRun sw (GateCode.classicalRun sw z) = z := by
      rw [hsw_eval _ (fun i hi => by rw [hsw_flag z i hi, hz i hi]), hsw_eval z hz]
      cases target? with
      | none => rfl
      | some t₀ => exact swapBits_involutive _ _ z
    simpa [hself] using GateCode.classicalUnrun_classicalRun hcl (GateCode.classicalRun sw z)
  change (Circuit.eval (Circuit.ofCodes W (sw ++ [(true, anc, [])] ++ sw)) ψ).ofLp y = _
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_apply hcl, eval_hadamard_apply hah]
  simp_rw [Circuit.eval_ofCodes_apply hcl]
  by_cases hy : ∀ i (hi : i < n), y ⟨hFlag i, hfh i hi⟩ = X₀ ⟨hFlag i, hfh i hi⟩
  · rw [hsw_unrun y hy, hsw_eval y hy]
    cases target? with
    | none =>
      rw [eval_hadamard_apply hah]
      refine Finset.sum_congr rfl fun c _ => ?_
      have huc : ∀ i (hi : i < n), Function.update y ⟨anc, hah⟩ c ⟨hFlag i, hfh i hi⟩ =
          X₀ ⟨hFlag i, hfh i hi⟩ := fun i hi => by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hdisj_fa i hi]), hy i hi]
      rw [hsw_unrun _ huc, hsw_eval _ huc]
    | some t₀ =>
      rw [eval_hadamard_apply (hsh t₀.val t₀.isLt)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have huc : ∀ i (hi : i < n),
          Function.update (swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ y)
            ⟨anc, hah⟩ c ⟨hFlag i, hfh i hi⟩ = X₀ ⟨hFlag i, hfh i hi⟩ := fun i hi => by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hdisj_fa i hi])]
        simp [swapBits, Fin.ext_iff, hdisj_fs i hi t₀.val t₀.isLt, hdisj_fa i hi, hy i hi]
      rw [hsw_unrun _ huc, hsw_eval _ huc]
      dsimp only
      have hswa : swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ y ⟨anc, hah⟩ =
          y ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ := by
        simp [swapBits, Fin.ext_iff, (hdisj_sa t₀.val t₀.isLt).symm]
      have hsw2 : swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩
          (Function.update (swapBits ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ ⟨anc, hah⟩ y)
            ⟨anc, hah⟩ c) =
          Function.update y ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ c := by
        funext q
        by_cases hqt : q = ⟨sim t₀.val, hsh t₀.val t₀.isLt⟩
        · subst hqt; simp [swapBits]
        · by_cases hqa : q = ⟨anc, hah⟩
          · subst hqa
            have hne_sa : (⟨sim t₀.val, hsh t₀.val t₀.isLt⟩ : Fin W) ≠ ⟨anc, hah⟩ :=
              fun h => hdisj_sa t₀.val t₀.isLt (congrArg Fin.val h)
            simp [swapBits, hne_sa, hne_sa.symm]
          · simp [swapBits, hqt, hqa]
      simp only [hswa, hsw2]
  · push Not at hy
    obtain ⟨i₀, hi₀, hne⟩ := hy
    have hunrun_flag (z : Fin W → Bool) :
        (GateCode.classicalUnrun sw z) ⟨hFlag i₀, hfh i₀ hi₀⟩ = z ⟨hFlag i₀, hfh i₀ hi₀⟩ := by
      have htmp := hsw_flag (GateCode.classicalUnrun sw z) i₀ hi₀
      rw [GateCode.classicalRun_classicalUnrun hcl] at htmp
      exact htmp.symm
    have h0_lhs :
        (∑ c : Bool,
          (if (c && (GateCode.classicalUnrun sw y) ⟨anc, hah⟩) = true then -1 else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ψ.ofLp (GateCode.classicalUnrun sw
              (Function.update (GateCode.classicalUnrun sw y) ⟨anc, hah⟩ c))) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      refine mul_eq_zero_of_right _ (hψ _ ⟨i₀, hi₀, ?_⟩)
      rw [hunrun_flag, Function.update_of_ne (by simp [Fin.ext_iff, hdisj_fa i₀ hi₀]), hunrun_flag]
      exact hne
    rw [h0_lhs]
    cases target? with
    | none =>
      symm
      rw [eval_hadamard_apply hah]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hψ _ ⟨i₀, hi₀, by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hdisj_fa i₀ hi₀])]; exact hne⟩, mul_zero]
    | some t₀ =>
      symm
      rw [eval_hadamard_apply (hsh t₀.val t₀.isLt)]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hψ _ ⟨i₀, hi₀, by
        rw [Function.update_of_ne (by simp [Fin.ext_iff, hdisj_fs i₀ hi₀ t₀.val t₀.isLt])]
        exact hne⟩, mul_zero]

/-- Classical action of `computeCtlCodes`: XORs `(!hasC ^^ ⨁_{i < n} (cFlag i && sim i))` into
wire `ctl` and leaves every other wire untouched. -/
private theorem classicalRun_computeCtlCodes {W n hasC ctl : ℕ} {cFlag sim : ℕ → ℕ}
    (hctl : ctl < W) (hne_has : hasC ≠ ctl)
    (hne_cf : ∀ i < n, cFlag i ≠ ctl) (hne_sm : ∀ i < n, sim i ≠ ctl)
    (x : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun (computeCtlCodes hasC cFlag sim n ctl) x) q =
      if q = ctl then
        (readBit x ctl ^^ !readBit x hasC ^^
          boolParity n (fun i => readBit x (cFlag i))
            (fun i => readBit x (sim i)))
      else readBit x q := by
  let x0 := GateCode.classicalRun [(false, ctl, []), (false, ctl, [hasC])] x
  have hx0 (p : ℕ) : readBit x0 p =
      if p = ctl then (readBit x ctl ^^ !readBit x hasC)
      else readBit x p := by
    simp only [x0, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, Bool.and_true, hctl, and_true, hne_has]
    by_cases hp : p = ctl
    · subst p; cases readBit x ctl <;> cases readBit x hasC <;> simp
    · simp [hp]
  suffices h : ∀ k ≤ n, ∀ p,
      readBit (GateCode.classicalRun
        ((List.range k).map fun i => (false, ctl, [cFlag i, sim i])) x0) p =
      if p = ctl then
        (readBit x ctl ^^ !readBit x hasC ^^
          boolParity k (fun i => readBit x (cFlag i))
            (fun i => readBit x (sim i)))
      else readBit x p by
    rw [computeCtlCodes_eq]
    rw [GateCode.classicalRun_append]
    exact h n le_rfl q
  intro k hk
  induction k with
  | zero =>
    intro p; simpa using hx0 p
  | succ k ih =>
    intro p
    rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append,
      GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    have hih := ih (by omega)
    have hcf : cFlag k ≠ ctl := hne_cf k (by omega)
    have hsm : sim k ≠ ctl := hne_sm k (by omega)
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
      Bool.and_true, hih, hcf, hsm, ↓reduceIte, hctl, and_true, boolParity_succ]
    by_cases hp : p = ctl
    · subst hp; simp
    · simp [hp]

private theorem boolParity_oneHot {n i₀ : ℕ} (hi₀ : i₀ < n)
    {p z : ℕ → Bool} (hp : ∀ i < n, p i = decide (i = i₀)) :
    boolParity n p z = z i₀ := by
  suffices h : ∀ k ≤ n, boolParity k p z = if i₀ < k then z i₀ else false by
    simpa [hi₀] using h n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [boolParity_succ, ih (by omega), hp k (by omega)]
    by_cases hlt : i₀ < k
    · have hlt1 : i₀ < k + 1 := by omega
      have hne : k ≠ i₀ := by omega
      simp [hlt, hlt1, hne]
    · by_cases heq : k = i₀
      · subst heq; simp
      · have hnot1 : ¬(i₀ < k + 1) := by omega
        simp [hlt, hnot1, heq]

private theorem boolParity_allFalse {n : ℕ} {p z : ℕ → Bool} (hp : ∀ i < n, p i = false) :
    boolParity n p z = false := by
  suffices h : ∀ k ≤ n, boolParity k p z = false from h n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih => rw [boolParity_succ, ih (by omega), hp k (by omega)]; simp

/-- Exact action of `simClassicalSlotCodes L s` on basis states agreeing with `X₀` on flags and
having `ctl1 = ctl2 = tgtAct = false`. -/
theorem classicalRun_simClassicalSlotCodes {L : SimLayout} (hL : L.Valid)
    {X₀ : Fin L.width → Bool} {C : StatePrepCircuit} {P : PauliString C.outQubits}
    {signBit : Bool} {M : ℕ}
    (hC : C.WellFormed) (hCn : C.totalQubits ≤ L.n)
    (hMatch : SimFlagsMatch L X₀ C P signBit M)
    {s : ℕ} (hs : s < L.n)
    (x : Fin L.width → Bool)
    (hflags : ∀ q : Fin L.width, q.val < L.workBase → x q = X₀ q)
    (hctl1 : readBit x L.ctl1Wire = false)
    (hctl2 : readBit x L.ctl2Wire = false)
    (htgt : readBit x L.tgtActWire = false) :
    GateCode.classicalRun (simClassicalSlotCodes L s) x =
      match C.gates[s]? with
      | some (false, t, cs) =>
        GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) x
      | _ => x := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  have hrf (w : ℕ) (hw : w < L.workBase) : readBit x w = readBit X₀ w := by
    have hw' : w < L.width := by simp only [SimLayout.width_eq]; omega
    simp [readBit, hw', hflags ⟨w, hw'⟩ hw]
  have hslot_lt (i : ℕ) (hi : i < L.n) : L.tFlagWire s i < L.workBase :=
    L.slot_flag_lt_workBase hL hs hi
  have hhas1_lt : L.hasC1Wire s < L.workBase := by
    have := hslot_lt 0 (by omega)
    simp only [SimLayout.hasC1Wire_eq, SimLayout.tFlagWire_eq] at *; omega
  have hhas2_lt : L.hasC2Wire s < L.workBase := by
    have := hslot_lt 0 (by omega)
    simp only [SimLayout.hasC2Wire_eq, SimLayout.tFlagWire_eq] at *; omega
  have hc1_lt (i : ℕ) (hi : i < L.n) : L.c1FlagWire s i < L.workBase := by
    have := hslot_lt i hi; simp only [SimLayout.c1FlagWire_eq, SimLayout.tFlagWire_eq] at *; omega
  have hc2_lt (i : ℕ) (hi : i < L.n) : L.c2FlagWire s i < L.workBase := by
    have := hslot_lt i hi; simp only [SimLayout.c2FlagWire_eq, SimLayout.tFlagWire_eq] at *; omega
  let b1 : Bool := !readBit X₀ (L.hasC1Wire s) ^^
    boolParity L.n (fun i => readBit X₀ (L.c1FlagWire s i))
      (fun i => readBit x (L.simWire i))
  let b2 : Bool := !readBit X₀ (L.hasC2Wire s) ^^
    boolParity L.n (fun i => readBit X₀ (L.c2FlagWire s i))
      (fun i => readBit x (L.simWire i))
  have hctl1_lt : L.ctl1Wire < L.width := by
    simp only [SimLayout.ctl1Wire_eq, SimLayout.width_eq]; omega
  have hctl2_lt : L.ctl2Wire < L.width := by
    simp only [SimLayout.ctl2Wire_eq, SimLayout.width_eq]; omega
  have htgt_lt : L.tgtActWire < L.width := by
    simp only [SimLayout.tgtActWire_eq, SimLayout.width_eq]; omega
  -- Helper: compute `ctl1`, `ctl2`, `tgtAct`, apply target loop, then uncompute.
  let c1Gs := computeCtlCodes (L.hasC1Wire s) (L.c1FlagWire s) L.simWire L.n L.ctl1Wire
  let c2Gs := computeCtlCodes (L.hasC2Wire s) (L.c2FlagWire s) L.simWire L.n L.ctl2Wire
  let tGs : List GateCode := [(false, L.tgtActWire, [L.ctl1Wire, L.ctl2Wire])]
  let appGs := (List.range L.n).map fun i => (false, L.simWire i, [L.tFlagWire s i, L.tgtActWire])
  have h1 (q : ℕ) : readBit (GateCode.classicalRun c1Gs x) q =
      if q = L.ctl1Wire then b1 else readBit x q := by
    rw [classicalRun_computeCtlCodes hctl1_lt
      (by simp only [SimLayout.ctl1Wire_eq]; omega)
      (fun i hi => by have := hc1_lt i hi; simp only [SimLayout.ctl1Wire_eq]; omega)
      (fun i hi => by simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)]
    split_ifs with hq
    · rw [hctl1, Bool.false_xor, hrf _ hhas1_lt]
      have hpar : boolParity L.n (fun i => readBit x (L.c1FlagWire s i))
            (fun i => readBit x (L.simWire i)) =
          boolParity L.n (fun i => readBit X₀ (L.c1FlagWire s i))
            (fun i => readBit x (L.simWire i)) := by
        suffices ∀ k ≤ L.n, boolParity k (fun i => readBit x (L.c1FlagWire s i))
            (fun i => readBit x (L.simWire i)) =
          boolParity k (fun i => readBit X₀ (L.c1FlagWire s i))
            (fun i => readBit x (L.simWire i)) from this L.n le_rfl
        intro k hk; induction k with
        | zero => rfl
        | succ k ih => rw [boolParity_succ, boolParity_succ, ih (by omega),
          hrf _ (hc1_lt k (by omega))]
      rw [hpar]
    · rfl
  let y1 := GateCode.classicalRun c1Gs x
  let y2 := GateCode.classicalRun c2Gs y1
  have h2 (q : ℕ) : readBit y2 q =
      if q = L.ctl2Wire then b2 else if q = L.ctl1Wire then b1 else readBit x q := by
    rw [classicalRun_computeCtlCodes hctl2_lt
      (by simp only [SimLayout.ctl2Wire_eq]; omega)
      (fun i hi => by have := hc2_lt i hi; simp only [SimLayout.ctl2Wire_eq]; omega)
      (fun i hi => by simp only [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega)]
    have hy1_c2 : readBit y1 L.ctl2Wire = false := by
      rw [h1, ite_eq_right (by rw [SimLayout.ctl2Wire_eq, SimLayout.ctl1Wire_eq]; omega), hctl2]
    have hy1_has2 : readBit y1 (L.hasC2Wire s) = readBit X₀ (L.hasC2Wire s) := by
      rw [h1, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ hhas2_lt]
    have hpar2 : boolParity L.n (fun i => readBit y1 (L.c2FlagWire s i))
          (fun i => readBit y1 (L.simWire i)) =
        boolParity L.n (fun i => readBit X₀ (L.c2FlagWire s i))
          (fun i => readBit x (L.simWire i)) := by
      suffices ∀ k ≤ L.n, boolParity k (fun i => readBit y1 (L.c2FlagWire s i))
          (fun i => readBit y1 (L.simWire i)) =
        boolParity k (fun i => readBit X₀ (L.c2FlagWire s i))
          (fun i => readBit x (L.simWire i)) from this L.n le_rfl
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [boolParity_succ, boolParity_succ, ih (by omega)]
        rw [h1, ite_eq_right (by have := hc2_lt k (by omega); rw [SimLayout.ctl1Wire_eq]; omega),
          hrf _ (hc2_lt k (by omega)), h1,
          ite_eq_right (by simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)]
    by_cases hq : q = L.ctl2Wire
    · rw [ite_eq_left hq, ite_eq_left hq, hy1_c2, Bool.false_xor, hy1_has2, hpar2]
    · rw [ite_eq_right hq, ite_eq_right hq]
      exact h1 q
  let y3 := GateCode.classicalRun tGs y2
  have h3 (q : ℕ) : readBit y3 q =
      if q = L.tgtActWire then (b1 && b2)
      else if q = L.ctl2Wire then b2
      else if q = L.ctl1Wire then b1
      else readBit x q := by
    simp only [y3, tGs, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, Bool.and_true, htgt_lt, and_true, h2]
    have hne1 : L.ctl1Wire ≠ L.ctl2Wire := by
      rw [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq]; omega
    have hne2 : L.tgtActWire ≠ L.ctl2Wire := by
      simp only [SimLayout.tgtActWire_eq, SimLayout.ctl2Wire_eq]; omega
    have hne3 : L.tgtActWire ≠ L.ctl1Wire := by
      simp only [SimLayout.tgtActWire_eq, SimLayout.ctl1Wire_eq]; omega
    by_cases hq : q = L.tgtActWire
    · subst hq; simp [hne1, hne2, hne3, htgt]
    · simp [hq]
  let y4 := GateCode.classicalRun appGs y3
  have h4_all : ∀ k ≤ L.n, ∀ q,
      readBit (GateCode.classicalRun
        ((List.range k).map fun i => (false, L.simWire i, [L.tFlagWire s i, L.tgtActWire])) y3) q =
      if hq : L.workBase ≤ q ∧ q < L.workBase + k then
        (readBit x q ^^ (readBit X₀ (L.tFlagWire s (q - L.workBase)) && (b1 && b2)))
      else readBit y3 q := by
    intro k hk
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [List.range_succ, List.map_append, List.map_singleton, GateCode.classicalRun_append,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
      have hih := ih (by omega)
      have hsm_lt : L.simWire k < L.width := by
        simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
      have htf_out : ¬(L.workBase ≤ L.tFlagWire s k ∧ L.tFlagWire s k < L.workBase + k) := by
        have := hslot_lt k (by omega); omega
      have hta_out : ¬(L.workBase ≤ L.tgtActWire ∧ L.tgtActWire < L.workBase + k) := by
        simp only [SimLayout.tgtActWire_eq]; omega
      have hy3_tf : readBit y3 (L.tFlagWire s k) = readBit X₀ (L.tFlagWire s k) := by
        have := hslot_lt k (by omega)
        rw [h3, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
          ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
          ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ this]
      have hy3_ta : readBit y3 L.tgtActWire = (b1 && b2) := by rw [h3, ite_eq_left rfl]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hih, htf_out, hta_out, ↓reduceDIte, hy3_tf, hy3_ta, hsm_lt, and_true]
      by_cases hqk : q = L.simWire k
      · subst hqk
        have h1' : L.workBase ≤ L.simWire k ∧ L.simWire k < L.workBase + (k + 1) := by
          simp only [SimLayout.simWire_eq]; omega
        have h0' : ¬(L.workBase ≤ L.simWire k ∧ L.simWire k < L.workBase + k) := by
          simp only [SimLayout.simWire_eq]; omega
        have hsub : L.simWire k - L.workBase = k := by simp only [SimLayout.simWire_eq]; omega
        have hy3_sm : readBit y3 (L.simWire k) = readBit x (L.simWire k) := by
          rw [h3, ite_eq_right (by rw [SimLayout.simWire_eq, SimLayout.tgtActWire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)]
        rw [dite_eq_left h1', dite_eq_right h0', hsub, hy3_sm]
        simp
      · simp only [hqk, decide_false, Bool.false_and, Bool.xor_false]
        split_ifs with ha hb
        · rfl
        · simp only [SimLayout.simWire_eq] at hqk; omega
        · simp only [SimLayout.simWire_eq] at hqk; omega
        · rfl
  have h4 (q : ℕ) : readBit y4 q =
      if L.workBase ≤ q ∧ q < L.workBase + L.n then
        (readBit x q ^^ (readBit X₀ (L.tFlagWire s (q - L.workBase)) && (b1 && b2)))
      else readBit y3 q := h4_all L.n le_rfl q
  -- Uncompute `tgtAct`, `ctl2`, `ctl1`. We need `b1`, `b2` unchanged on `y4` (true since target ∉
  -- controls).
  have hslot_match := hMatch.2.2.2.2 s hs
  have hkey :
      (∀ i < L.n, readBit X₀ (L.c1FlagWire s i) = true →
        readBit X₀ (L.tFlagWire s i) = false) ∧
      (∀ i < L.n, readBit X₀ (L.c2FlagWire s i) = true →
        readBit X₀ (L.tFlagWire s i) = false) := by
    cases hgs : C.gates[s]? with
    | none =>
      rw [hgs] at hslot_match
      exact ⟨fun i hi h => by simp [hslot_match.2.2.2.1 i hi] at h,
        fun i hi h => by simp [hslot_match.2.2.2.2.1 i hi] at h⟩
    | some g =>
      have hgw : g.WellFormed C.totalQubits :=
        (StatePrepCircuit.wellFormed_iff C).mp hC g (List.mem_of_getElem? hgs)
      rcases g with ⟨isH, t, cs⟩
      cases isH
      · rw [hgs] at hslot_match
        rcases hgw with ⟨_, hnd, _⟩
        have ht_not_mem : t ∉ cs := (List.nodup_cons.mp hnd).1
        constructor
        · intro i hi hc1
          rw [hslot_match.2.2.2.1 i hi] at hc1
          obtain ⟨h1l, hget⟩ := decide_eq_true_eq.mp hc1
          rw [hslot_match.2.2.2.2.2 i hi, decide_eq_false_iff_not]
          intro hit
          have hmem : i ∈ cs := by
            rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              Option.getD_some]
            exact List.getElem_mem _
          rw [hit] at hmem
          exact ht_not_mem hmem
        · intro i hi hc2
          rw [hslot_match.2.2.2.2.1 i hi] at hc2
          obtain ⟨h2l, hget⟩ := decide_eq_true_eq.mp hc2
          rw [hslot_match.2.2.2.2.2 i hi, decide_eq_false_iff_not]
          intro hit
          have hmem : i ∈ cs := by
            rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              Option.getD_some]
            exact List.getElem_mem _
          rw [hit] at hmem
          exact ht_not_mem hmem
      · cases cs with
        | nil =>
          rw [hgs] at hslot_match
          exact ⟨fun i hi h => by simp [hslot_match.2.2.2.1 i hi] at h,
            fun i hi h => by simp [hslot_match.2.2.2.2.1 i hi] at h⟩
        | cons _ _ => exact absurd hgw.2 (List.cons_ne_nil _ _)
  let y5 := GateCode.classicalRun tGs y4
  have h5 (q : ℕ) : readBit y5 q =
      if q = L.tgtActWire then false else readBit y4 q := by
    have h4_c1 : readBit y4 L.ctl1Wire = b1 := by
      rw [h4, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), h3,
        ite_eq_right (by simp only [SimLayout.ctl1Wire_eq, SimLayout.tgtActWire_eq]; omega),
        ite_eq_right (by rw [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq]; omega), ite_eq_left rfl]
    have h4_c2 : readBit y4 L.ctl2Wire = b2 := by
      rw [h4, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega), h3,
        ite_eq_right (by rw [SimLayout.ctl2Wire_eq, SimLayout.tgtActWire_eq]; omega),
        ite_eq_left rfl]
    have h4_ta : readBit y4 L.tgtActWire = (b1 && b2) := by
      rw [h4, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega), h3, ite_eq_left rfl]
    simp only [y5, tGs, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, Bool.and_true, htgt_lt, and_true, h4_c1, h4_c2]
    by_cases hq : q = L.tgtActWire
    · subst hq; simp [h4_ta]
    · simp [hq]
  let y6 := GateCode.classicalRun c2Gs y5
  have h6 (q : ℕ) : readBit y6 q =
      if q = L.ctl2Wire then false else readBit y5 q := by
    rw [classicalRun_computeCtlCodes hctl2_lt
      (by simp only [SimLayout.ctl2Wire_eq]; omega)
      (fun i hi => by have := hc2_lt i hi; simp only [SimLayout.ctl2Wire_eq]; omega)
      (fun i hi => by simp only [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega)]
    have hy5_c2 : readBit y5 L.ctl2Wire = b2 := by
      rw [h5, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq, SimLayout.tgtActWire_eq]; omega),
        h4, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
        h3, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq, SimLayout.tgtActWire_eq]; omega),
          ite_eq_left rfl]
    have hy5_has2 : readBit y5 (L.hasC2Wire s) = readBit X₀ (L.hasC2Wire s) := by
      rw [h5, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
        h4, ite_eq_right (by omega), h3,
        ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
        ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
        ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ hhas2_lt]
    have hpar2 : boolParity L.n (fun i => readBit y5 (L.c2FlagWire s i))
          (fun i => readBit y5 (L.simWire i)) =
        boolParity L.n (fun i => readBit X₀ (L.c2FlagWire s i))
          (fun i => readBit x (L.simWire i)) := by
      suffices ∀ k ≤ L.n, boolParity k (fun i => readBit y5 (L.c2FlagWire s i))
          (fun i => readBit y5 (L.simWire i)) =
        boolParity k (fun i => readBit X₀ (L.c2FlagWire s i))
          (fun i => readBit x (L.simWire i)) from this L.n le_rfl
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [boolParity_succ, boolParity_succ, ih (by omega)]
        have hklt : k < L.n := by omega
        have hc2k : readBit y5 (L.c2FlagWire s k) = readBit X₀ (L.c2FlagWire s k) := by
          have := hc2_lt k hklt
          rw [h5, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
            h4, ite_eq_right (by omega), h3,
            ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ this]
        rw [hc2k]
        cases hc2v : readBit X₀ (L.c2FlagWire s k)
        · simp
        · have htf0 := hkey.2 k hklt hc2v
          have hsmk : readBit y5 (L.simWire k) = readBit x (L.simWire k) := by
            rw [h5, ite_eq_right (by rw [SimLayout.simWire_eq, SimLayout.tgtActWire_eq]; omega),
              h4, ite_eq_left (by simp only [SimLayout.simWire_eq]; omega)]
            have hsub : L.simWire k - L.workBase = k := by simp only [SimLayout.simWire_eq]; omega
            rw [hsub, htf0]; simp
          rw [hsmk]
    split_ifs with hq
    · rw [hy5_c2, hy5_has2, hpar2]
      dsimp only [b2]
      cases readBit X₀ (L.hasC2Wire s) <;>
        cases boolParity L.n (fun i => readBit X₀ (L.c2FlagWire s i))
          (fun i => readBit x (L.simWire i)) <;> rfl
    · rfl
  let y7 := GateCode.classicalRun c1Gs y6
  have h7 (q : ℕ) : readBit y7 q =
      if L.workBase ≤ q ∧ q < L.workBase + L.n then
        (readBit x q ^^ (readBit X₀ (L.tFlagWire s (q - L.workBase)) && (b1 && b2)))
      else readBit x q := by
    rw [classicalRun_computeCtlCodes hctl1_lt
      (by simp only [SimLayout.ctl1Wire_eq]; omega)
      (fun i hi => by have := hc1_lt i hi; simp only [SimLayout.ctl1Wire_eq]; omega)
      (fun i hi => by simp only [SimLayout.simWire_eq, SimLayout.ctl1Wire_eq]; omega)]
    have hy6_c1 : readBit y6 L.ctl1Wire = b1 := by
      rw [h6, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq]; omega),
        h5, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq, SimLayout.tgtActWire_eq]; omega),
        h4, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega),
        h3, ite_eq_right (by simp only [SimLayout.ctl1Wire_eq, SimLayout.tgtActWire_eq]; omega),
        ite_eq_right (by rw [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq]; omega), ite_eq_left rfl]
    have hy6_has1 : readBit y6 (L.hasC1Wire s) = readBit X₀ (L.hasC1Wire s) := by
      rw [h6, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
        h5, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
        h4, ite_eq_right (by omega), h3,
        ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
        ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
        ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ hhas1_lt]
    have hpar1 : boolParity L.n (fun i => readBit y6 (L.c1FlagWire s i))
          (fun i => readBit y6 (L.simWire i)) =
        boolParity L.n (fun i => readBit X₀ (L.c1FlagWire s i))
          (fun i => readBit x (L.simWire i)) := by
      suffices ∀ k ≤ L.n, boolParity k (fun i => readBit y6 (L.c1FlagWire s i))
          (fun i => readBit y6 (L.simWire i)) =
        boolParity k (fun i => readBit X₀ (L.c1FlagWire s i))
          (fun i => readBit x (L.simWire i)) from this L.n le_rfl
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [boolParity_succ, boolParity_succ, ih (by omega)]
        have hklt : k < L.n := by omega
        have hc1k : readBit y6 (L.c1FlagWire s k) = readBit X₀ (L.c1FlagWire s k) := by
          have := hc1_lt k hklt
          rw [h6, ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
            h5, ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
            h4, ite_eq_right (by omega), h3,
            ite_eq_right (by simp only [SimLayout.tgtActWire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.ctl2Wire_eq]; omega),
            ite_eq_right (by simp only [SimLayout.ctl1Wire_eq]; omega), hrf _ this]
        rw [hc1k]
        cases hc1v : readBit X₀ (L.c1FlagWire s k)
        · simp
        · have htf0 := hkey.1 k hklt hc1v
          have hsmk : readBit y6 (L.simWire k) = readBit x (L.simWire k) := by
            rw [h6, ite_eq_right (by rw [SimLayout.simWire_eq, SimLayout.ctl2Wire_eq]; omega),
              h5, ite_eq_right (by rw [SimLayout.simWire_eq, SimLayout.tgtActWire_eq]; omega),
              h4, ite_eq_left (by simp only [SimLayout.simWire_eq]; omega)]
            have hsub : L.simWire k - L.workBase = k := by simp only [SimLayout.simWire_eq]; omega
            rw [hsub, htf0]; simp
          rw [hsmk]
    by_cases hq1 : q = L.ctl1Wire
    · subst hq1
      rw [ite_eq_left rfl, ite_eq_right (by rw [SimLayout.ctl1Wire_eq]; omega), hy6_c1, hy6_has1,
        hpar1, hctl1]
      dsimp only [b1]
      cases readBit X₀ (L.hasC1Wire s) <;>
        cases boolParity L.n (fun i => readBit X₀ (L.c1FlagWire s i))
          (fun i => readBit x (L.simWire i)) <;> rfl
    · rw [ite_eq_right hq1, h6]
      by_cases hq2 : q = L.ctl2Wire
      · subst hq2; rw [ite_eq_left rfl, ite_eq_right (by rw [SimLayout.ctl2Wire_eq]; omega), hctl2]
      · rw [ite_eq_right hq2, h5]
        by_cases hq3 : q = L.tgtActWire
        · subst hq3; rw [ite_eq_left rfl, ite_eq_right (by rw [SimLayout.tgtActWire_eq]; omega),
          htgt]
        · rw [ite_eq_right hq3, h4]
          split_ifs with hqin
          · rfl
          · rw [h3, ite_eq_right hq3, ite_eq_right hq2, ite_eq_right hq1]
  -- Match `y7` with `C.gates[s]?`.
  have hrun_eq : GateCode.classicalRun (simClassicalSlotCodes L s) x = y7 := by
    simp only [simClassicalSlotCodes_eq, y7, y6, y5, y4, y3, y2, y1, c1Gs, c2Gs, tGs, appGs,
      GateCode.classicalRun_append]
  rw [hrun_eq]
  cases hgs : C.gates[s]? with
  | none =>
    rw [hgs] at hslot_match
    funext q
    have hbit := h7 q.val
    rw [show readBit y7 q.val = y7 q by simp [readBit, q.isLt],
      show readBit x q.val = x q by simp [readBit, q.isLt]] at hbit
    rw [hbit]
    split_ifs with hqin
    · rw [hslot_match.2.2.2.2.2 (q.val - L.workBase) (by omega)]; simp
    · rfl
  | some g =>
    have hgw : g.WellFormed C.totalQubits :=
      (StatePrepCircuit.wellFormed_iff C).mp hC g (List.mem_of_getElem? hgs)
    rcases g with ⟨isH, t, cs⟩
    cases isH
    · rw [hgs] at hslot_match
      rcases hgw with ⟨hlen, _, hlt⟩
      have ht_lt : t < L.n := by
        have := hlt t List.mem_cons_self; omega
      have hb12 : (b1 && b2) = (cs.map L.simWire).all (readBit x) := by
        match cs, hlen, hlt, hslot_match with
        | [], _, _, hm =>
          have hb1 : b1 = true := by
            simp only [b1, hm.1]
            have hpar : boolParity L.n (fun i => readBit X₀ (L.c1FlagWire s i))
                (fun i => readBit x (L.simWire i)) = false :=
              boolParity_allFalse fun i hi => by rw [hm.2.2.2.1 i hi]; simp
            rw [hpar]; simp
          have hb2 : b2 = true := by
            simp only [b2, hm.2.1]
            have hpar : boolParity L.n (fun i => readBit X₀ (L.c2FlagWire s i))
                (fun i => readBit x (L.simWire i)) = false :=
              boolParity_allFalse fun i hi => by rw [hm.2.2.2.2.1 i hi]; simp
            rw [hpar]; simp
          simp [hb1, hb2]
        | [c₁], _, hlt, hm =>
          have hc1_lt_n : c₁ < L.n := by
            have := hlt c₁ (List.mem_cons_of_mem _ List.mem_cons_self); omega
          have hb1 : b1 = readBit x (L.simWire c₁) := by
            simp only [b1, hm.1, List.length_singleton, le_refl, decide_true, Bool.not_true,
              Bool.false_xor]
            exact boolParity_oneHot hc1_lt_n fun i hi => by
              rw [hm.2.2.2.1 i hi]; simp [eq_comm]
          have hb2 : b2 = true := by
            simp only [b2, hm.2.1, List.length_singleton, Nat.not_ofNat_le_one, decide_false,
              Bool.not_false]
            rw [boolParity_allFalse fun i hi => by rw [hm.2.2.2.2.1 i hi]; simp]
            rfl
          simp [hb1, hb2]
        | [c₁, c₂], _, hlt, hm =>
          have hc1_lt_n : c₁ < L.n := by
            have := hlt c₁ (List.mem_cons_of_mem _ List.mem_cons_self); omega
          have hc2_lt_n : c₂ < L.n := by
            have := hlt c₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            omega
          have hb1 : b1 = readBit x (L.simWire c₁) := by
            simp only [b1, hm.1, List.length_cons, List.length_nil, Nat.reduceLeDiff, decide_true,
              Bool.not_true, Bool.false_xor]
            exact boolParity_oneHot hc1_lt_n fun i hi => by
              rw [hm.2.2.2.1 i hi]; simp [eq_comm]
          have hb2 : b2 = readBit x (L.simWire c₂) := by
            simp only [b2, hm.2.1, List.length_cons, List.length_nil, le_refl, decide_true,
              Bool.not_true, Bool.false_xor]
            exact boolParity_oneHot hc2_lt_n fun i hi => by
              rw [hm.2.2.2.2.1 i hi]; simp [eq_comm]
          simp [hb1, hb2]
        | _ :: _ :: _ :: _, hlen, _, _ => simp at hlen
      funext q
      have hbit := h7 q.val
      have hstep := GateCode.readBit_classicalStep (false, L.simWire t, cs.map L.simWire) x q.val
      rw [show readBit y7 q.val = y7 q by simp [readBit, q.isLt],
        show readBit x q.val = x q by simp [readBit, q.isLt]] at hbit
      rw [show readBit (GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) x) q.val =
          GateCode.classicalStep (false, L.simWire t, cs.map L.simWire) x q by
            simp [readBit, q.isLt],
        show readBit x q.val = x q by simp [readBit, q.isLt]] at hstep
      simp only [GateCode.target_mk, GateCode.controls_mk] at hstep
      dsimp only
      rw [hbit, hstep, ← hb12]
      have hsmt_lt : L.simWire t < L.width := by
        simp only [SimLayout.simWire_eq, SimLayout.width_eq]; omega
      by_cases hqin : L.workBase ≤ q.val ∧ q.val < L.workBase + L.n
      · rw [ite_eq_left hqin, hslot_match.2.2.2.2.2 (q.val - L.workBase) (by omega)]
        have hiff : q.val - L.workBase = t ↔ q.val = L.simWire t ∧ L.simWire t < L.width := by
          simp only [SimLayout.simWire_eq]; omega
        simp [hiff]
      · have hne : q.val ≠ L.simWire t := by simp only [SimLayout.simWire_eq]; omega
        simp [hqin, hne]
    · cases cs with
      | nil =>
        rw [hgs] at hslot_match
        funext q
        have hbit := h7 q.val
        rw [show readBit y7 q.val = y7 q by simp [readBit, q.isLt],
          show readBit x q.val = x q by simp [readBit, q.isLt]] at hbit
        rw [hbit]
        split_ifs with hqin
        · rw [hslot_match.2.2.2.2.2 (q.val - L.workBase) (by omega)]; simp
        · rfl
      | cons _ _ => exact absurd hgw.2 (List.cons_ne_nil _ _)

/-! ### Pauli rotation identity on `Qubits n` -/

/-- Single-qubit basis rotation matrix for a Pauli operator `p`: `I` for `I, Z`, `H` for `X`, and
`H · S†` for `Y`. -/
private noncomputable def singlePauliRotMat : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .Z => 1
  | .X =>
    Matrix.of fun y x =>
      (if x && y then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | .Y =>
    (Matrix.of fun y x => (if x && y then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
      Matrix.diagonal fun x => if x then -Complex.I else 1

/-- Single-qubit diagonal sign matrix `I` for `p = I` and `Z` for `p ∈ {X, Y, Z}`. -/
private noncomputable def singlePauliDiagZ : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | _ => pauliZ

/-- Single-qubit exact diagonalization: `U(p)† · Z(p) · U(p) = p` for every `p ∈ {I, X, Y, Z}`. -/
private theorem singlePauliRot_conj (p : SinglePauli) :
    (singlePauliRotMat p)ᴴ * singlePauliDiagZ p * singlePauliRotMat p = singlePauliMatrix p := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  have hsqI1 : ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * Complex.I) = Complex.I / 2 := by
    linear_combination Complex.I * hsq
  have hsqI2 : Complex.I * ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = Complex.I / 2 := by
    linear_combination Complex.I * hsq
  cases p
  · ext a b; cases a <;> cases b <;>
      simp [singlePauliRotMat, singlePauliDiagZ, singlePauliMatrix_I]
  · ext a b; cases a <;> cases b <;>
      simp [singlePauliRotMat, singlePauliDiagZ, singlePauliMatrix_X, Matrix.mul_apply,
        Matrix.conjTranspose_apply, pauliX_apply, pauliZ_apply, Complex.conj_ofReal, hsq, hhalf]
  · ext a b; cases a <;> cases b <;>
      simp [singlePauliRotMat, singlePauliDiagZ, singlePauliMatrix_Y, Matrix.mul_apply,
        Matrix.conjTranspose_apply, pauliY_apply, pauliZ_apply, Complex.conj_ofReal, hsqI1, hsqI2,
        ← neg_add, add_halves]
  · ext a b; cases a <;> cases b <;>
      simp [singlePauliRotMat, singlePauliDiagZ, singlePauliMatrix_Z, Matrix.mul_apply,
        pauliZ_apply]

/-- Pauli rotation circuit on `n` qubits implementing `⨂_{i < n} U(P i)`. -/
@[expose] noncomputable def pauliRotLocalCodes {n : ℕ} (P : PauliString n) : List PhaseGateCode :=
  (List.range n).flatMap fun i =>
    if h : i < n then
      (if P ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
      (if P ⟨i, h⟩ = .X ∨ P ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
    else []

theorem pauliRotLocalCodes_eq {n : ℕ} (P : PauliString n) :
    pauliRotLocalCodes P =
      (List.range n).flatMap fun i =>
        if h : i < n then
          (if P ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
          (if P ⟨i, h⟩ = .X ∨ P ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
        else [] := by rfl

private theorem eval_pauliRotLocal_apply {n : ℕ} (P : PauliString n) (ψ : Qubits n)
    (y : Fin n → Bool) :
    (Circuit.eval (Circuit.ofPhaseCodes n (pauliRotLocalCodes P)) ψ).ofLp y =
      ∑ x : Fin n → Bool, (∏ i : Fin n, singlePauliRotMat (P i) (y i) (x i)) * ψ.ofLp x := by
  suffices h : ∀ k ≤ n, ∀ y : Fin n → Bool,
      (Circuit.eval (Circuit.ofPhaseCodes n
        ((List.range k).flatMap fun i =>
          if h : i < n then
            (if P ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
            (if P ⟨i, h⟩ = .X ∨ P ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
          else [])) ψ).ofLp y =
      ∑ x : Fin n → Bool,
        ((∏ i : Fin n,
          if i.val < k then singlePauliRotMat (P i) (y i) (x i)
          else if y i = x i then 1 else 0) * ψ.ofLp x) by
    simpa only [pauliRotLocalCodes, Fin.is_lt, ↓reduceIte] using h n le_rfl y
  intro k hk
  induction k with
  | zero =>
    intro y
    simp only [List.range_zero, List.flatMap_nil, Circuit.ofPhaseCodes, List.filterMap_nil,
      Circuit.eval_nil, Nat.not_lt_zero, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    intro y
    have hkn : k < n := by omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofPhaseCodes,
      List.filterMap_append]
    change (Circuit.eval
        (Circuit.ofPhaseCodes n _ ++ Circuit.ofPhaseCodes n _) ψ).ofLp y = _
    rw [Circuit.eval_append, dite_eq_left hkn]
    set φ := Circuit.eval (Circuit.ofPhaseCodes n
      ((List.range k).flatMap fun i =>
        if h : i < n then
          (if P ⟨i, h⟩ = .Y then [(true, (true, i, []))] else []) ++
          (if P ⟨i, h⟩ = .X ∨ P ⟨i, h⟩ = .Y then [(false, (true, i, []))] else [])
        else [])) ψ
    -- Apply single-qubit rotation on wire `⟨k, hkn⟩` to `φ`.
    have hstep (v : Qubits n) (z : Fin n → Bool) :
        (Circuit.eval (Circuit.ofPhaseCodes n
          ((if P ⟨k, hkn⟩ = .Y then [(true, (true, k, []))] else []) ++
          (if P ⟨k, hkn⟩ = .X ∨ P ⟨k, hkn⟩ = .Y then [(false, (true, k, []))] else []))) v).ofLp z =
        ∑ c : Bool, singlePauliRotMat (P ⟨k, hkn⟩) (z ⟨k, hkn⟩) c *
          v.ofLp (Function.update z ⟨k, hkn⟩ c) := by
      have hSdag (u : Qubits n) (w : Fin n → Bool) :
          (Circuit.eval (Circuit.ofPhaseCodes n [(true, (true, k, []))]) u).ofLp w =
            (if w ⟨k, hkn⟩ then -Complex.I else 1) * u.ofLp w := by
        let e1 : Fin 1 ↪ Fin n := ⟨![⟨k, hkn⟩], fun a b _ => Subsingleton.elim a b⟩
        have hto : PhaseGateCode.toPlacedGate? n (true, (true, k, [])) =
            some (PlacedGate.ctrlPhase true e1) := by
          simp [PhaseGateCode.toPlacedGate?, hkn, e1]
        conv_lhs => rw [← sum_smul_ket u, map_sum]
        simp only [Circuit.ofPhaseCodes, List.filterMap_cons, hto, List.filterMap_nil,
          Circuit.eval_cons, Circuit.eval_nil, map_smul, PlacedGate.eval_ctrlPhase_ket,
          WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        rw [Finset.sum_eq_single w]
        · have he0 : e1 0 = ⟨k, hkn⟩ := rfl
          simp only [ite_true, mul_one, Fin.forall_fin_one, he0, Bool.cond_true]
          ring
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      cases hPk : P ⟨k, hkn⟩
      · simp only [singlePauliRotMat, Matrix.one_apply, reduceCtorEq, ↓reduceIte, or_self,
          List.append_nil, Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.eval_nil,
          Fintype.sum_bool]
        cases hz : z ⟨k, hkn⟩ <;> simp [← hz]
      · simp only [reduceCtorEq, ↓reduceIte, true_or, List.nil_append]
        rw [show [(false, (true, k, []))] = [(true, k, [])].map (fun g => (false, g)) from rfl,
          Circuit.ofPhaseCodes_map, eval_hadamard_apply hkn]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [singlePauliRotMat]
      · simp only [↓reduceIte, or_true, Circuit.ofPhaseCodes, List.filterMap_append]
        change (Circuit.eval
            (Circuit.ofPhaseCodes n [(true, (true, k, []))] ++
              Circuit.ofPhaseCodes n [(false, (true, k, []))]) v).ofLp z = _
        rw [Circuit.eval_append,
          show [(false, (true, k, []))] = [(true, k, [])].map (fun g => (false, g)) from rfl,
          Circuit.ofPhaseCodes_map, eval_hadamard_apply hkn]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hSdag, Function.update_self]
        simp only [singlePauliRotMat, Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply,
          Matrix.diagonal_apply]
        cases c <;> cases z ⟨k, hkn⟩ <;> simp <;> ring
      · simp only [singlePauliRotMat, Matrix.one_apply, reduceCtorEq, ↓reduceIte, or_self,
          List.append_nil, Circuit.ofPhaseCodes, List.filterMap_nil, Circuit.eval_nil,
          Fintype.sum_bool]
        cases hz : z ⟨k, hkn⟩ <;> simp [← hz]
    rw [hstep φ y]
    simp_rw [ih (by omega), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    -- Only `c = x ⟨k, hkn⟩` contributes in the inner sum over `c : Bool`.
    rw [Finset.sum_eq_single (x ⟨k, hkn⟩)]
    · rw [← mul_assoc]
      congr 1
      have hk_prod (f : Fin n → ℂ) : ∏ i : Fin n, f i =
          f ⟨k, hkn⟩ * ∏ i ∈ Finset.univ.erase ⟨k, hkn⟩, f i :=
        (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)).symm
      rw [hk_prod (fun i => if i.val < k + 1 then singlePauliRotMat (P i) (y i) (x i)
          else if y i = x i then 1 else 0),
        hk_prod (fun i => if i.val < k then
            singlePauliRotMat (P i) (Function.update y ⟨k, hkn⟩ (x ⟨k, hkn⟩) i) (x i)
          else if Function.update y ⟨k, hkn⟩ (x ⟨k, hkn⟩) i = x i then 1 else 0)]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, Function.update_self, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ ⟨k, hkn⟩ := (Finset.mem_erase.mp hi).1
      have hne_val : i.val ≠ k := fun h => hne (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [Function.update_of_ne hne, hiff]
    · intro c _ hc
      have h0 : (∏ i : Fin n,
          if i.val < k then
            singlePauliRotMat (P i) (Function.update y ⟨k, hkn⟩ c i) (x i)
          else if Function.update y ⟨k, hkn⟩ c i = x i then 1 else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨k, hkn⟩) (by simp [Function.update_self, hc])
      rw [h0, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Expectation identity relating the parity of the Pauli-rotated pure state `Φ` to
`(pauliExpect P C.preparedState).re` (`main.tex:380-386`). -/
theorem pauliRot_parity_expect {n : ℕ} (C : StatePrepCircuit)
    (hC : C.WellFormed) (hn : C.totalQubits ≤ n) (P : PauliString C.outQubits) :
    let P_ext : PauliString n := fun i => if h : i.val < C.outQubits then P ⟨i.val, h⟩ else .I
    let ψ_sim : Qubits n := Circuit.run (Circuit.ofCodes n C.gates) (fun _ => false)
    let Φ : Qubits n := Circuit.eval (Circuit.ofPhaseCodes n (pauliRotLocalCodes P_ext)) ψ_sim
    ((∑ z : Fin n → Bool,
        (if boolParity n (fun i => if h : i < n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
              (fun i => if h : i < n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1) *
          ‖Φ.ofLp z‖ ^ 2 : ℝ) : ℂ) =
      pauliExpect P C.preparedState := by
  intro P_ext ψ_sim Φ
  -- Step 1: express the LHS as `⟪ψ_sim, pauliMatrix P_ext ψ_sim⟫_ℂ`.
  have hpar_sign (z : Fin n → Bool) :
      ((if boolParity n (fun i => if h : i < n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
            (fun i => if h : i < n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1 : ℝ) : ℂ) =
      ∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i) := by
    suffices h : ∀ k (hk : k ≤ n),
        ((if boolParity k (fun i => if h : i < n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
              (fun i => if h : i < n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1 : ℝ) : ℂ) =
        ∏ i : Fin k, singlePauliDiagZ (P_ext ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
          (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) (z ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) by
      simpa using h n le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [boolParity_succ, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
      have hkn : k < n := by omega
      simp only [dite_eq_left hkn]
      cases hPk : P_ext ⟨k, hkn⟩ <;> cases hzk : z ⟨k, hkn⟩ <;>
        cases boolParity k _ _ <;>
        simp [singlePauliDiagZ, pauliZ_apply]
  have hnorm_sq (z : Fin n → Bool) :
      ((‖Φ.ofLp z‖ ^ 2 : ℝ) : ℂ) = Φ.ofLp z * star (Φ.ofLp z) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hlhs :
      ((∑ z : Fin n → Bool,
          (if boolParity n (fun i => if h : i < n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
                (fun i => if h : i < n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1) *
            ‖Φ.ofLp z‖ ^ 2 : ℝ) : ℂ) =
      ⟪ψ_sim, Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P_ext) ψ_sim⟫_ℂ := by
    rw [Complex.ofReal_sum]
    -- Reorder `∑ z, ∑ x', ∑ x` to `∑ x', ∑ x, ∑ z` and apply `singlePauliRot_conj`.
    let T (x' x z : Fin n → Bool) : ℂ :=
      (∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i)) *
        ((∏ i : Fin n, singlePauliRotMat (P_ext i) (z i) (x i)) * ψ_sim.ofLp x) *
        ((∏ i : Fin n, star (singlePauliRotMat (P_ext i) (z i) (x' i))) * star (ψ_sim.ofLp x'))
    have hswap :
        (∑ z, ∑ x', ∑ x, T x' x z) = ∑ x', ∑ x, ∑ z, T x' x z := by
      let e : (Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool)) ≃
          ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) :=
        { toFun := fun (z, (x', x)) => ((x', x), z)
          invFun := fun ((x', x), z) => (z, (x', x))
          left_inv := fun (_, (_, _)) => rfl
          right_inv := fun ((_, _), _) => rfl }
      simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
        (fun a => T a.2.1 a.2.2 a.1) (fun b => T b.1.1 b.1.2 b.2) (fun (_, (_, _)) => rfl)
    have hstep1 :
        (∑ z : Fin n → Bool,
          ∑ x' : Fin n → Bool, ∑ x : Fin n → Bool,
            (∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i)) *
              ((∏ i : Fin n, singlePauliRotMat (P_ext i) (z i) (x i)) * ψ_sim.ofLp x) *
              ((∏ i : Fin n, star (singlePauliRotMat (P_ext i) (z i) (x' i))) *
                star (ψ_sim.ofLp x'))) =
        ∑ x' : Fin n → Bool, ∑ x : Fin n → Bool,
          pauliMatrix P_ext x' x * ψ_sim.ofLp x * star (ψ_sim.ofLp x') := by
      change (∑ z, ∑ x', ∑ x, T x' x z) = _
      rw [hswap]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
      have hT (z : Fin n → Bool) : T x' x z =
          (∏ i : Fin n, (star (singlePauliRotMat (P_ext i) (z i) (x' i)) *
            singlePauliDiagZ (P_ext i) (z i) (z i) *
            singlePauliRotMat (P_ext i) (z i) (x i))) *
          (ψ_sim.ofLp x * star (ψ_sim.ofLp x')) := by
        dsimp only [T]
        simp only [Finset.prod_mul_distrib]
        ring
      simp_rw [hT, ← Finset.sum_mul]
      rw [mul_assoc]
      congr 1
      rw [(Fintype.prod_sum fun i b =>
        star (singlePauliRotMat (P_ext i) b (x' i)) *
          singlePauliDiagZ (P_ext i) b b *
          singlePauliRotMat (P_ext i) b (x i)).symm, pauliMatrix_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hconj := congrFun (congrFun (singlePauliRot_conj (P_ext i)) (x' i)) (x i)
      rw [← hconj]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
      cases hPi : P_ext i <;>
        simp [singlePauliDiagZ, pauliZ_apply]
    have hreord :
        (∑ z : Fin n → Bool,
          (∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i)) *
            ((∑ x : Fin n → Bool,
                (∏ i : Fin n, singlePauliRotMat (P_ext i) (z i) (x i)) * ψ_sim.ofLp x) *
              ∑ x' : Fin n → Bool,
                (∏ i : Fin n, star (singlePauliRotMat (P_ext i) (z i) (x' i))) *
                  star (ψ_sim.ofLp x'))) =
        ∑ z : Fin n → Bool, ∑ x' : Fin n → Bool, ∑ x : Fin n → Bool, T x' x z := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by
        dsimp only [T]; ring
    have hgoal_eq :
        (∑ z : Fin n → Bool,
          ∑ x' : Fin n → Bool, ∑ x : Fin n → Bool,
            (∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i)) *
              ((∏ i : Fin n, singlePauliRotMat (P_ext i) (z i) (x i)) * ψ_sim.ofLp x) *
              ((∏ i : Fin n, star (singlePauliRotMat (P_ext i) (z i) (x' i))) *
                star (ψ_sim.ofLp x'))) =
        ⟪ψ_sim, Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P_ext) ψ_sim⟫_ℂ := by
      rw [hstep1, EuclideanSpace.inner_eq_star_dotProduct]
      change _ = (Matrix.mulVec (pauliMatrix P_ext) ψ_sim.ofLp) ⬝ᵥ star ψ_sim.ofLp
      simp [dotProduct, Matrix.mulVec, Finset.sum_mul]
    have hterm :
        (∑ z : Fin n → Bool,
          (((if boolParity n
              (fun i => if h : i < n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
              (fun i => if h : i < n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1) *
            ‖Φ.ofLp z‖ ^ 2 : ℝ) : ℂ)) =
        ∑ z : Fin n → Bool,
          (∏ i : Fin n, singlePauliDiagZ (P_ext i) (z i) (z i)) *
            ((∑ x : Fin n → Bool,
                (∏ i : Fin n, singlePauliRotMat (P_ext i) (z i) (x i)) * ψ_sim.ofLp x) *
              ∑ x' : Fin n → Bool,
                (∏ i : Fin n, star (singlePauliRotMat (P_ext i) (z i) (x' i))) *
                  star (ψ_sim.ofLp x')) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.ofReal_mul, hpar_sign z, hnorm_sq z, eval_pauliRotLocal_apply]
      simp only [star_sum, star_mul', star_prod]
    exact hterm.trans (hreord.trans hgoal_eq)
  rw [hlhs, StatePrepCircuit.pauliExpect_preparedState_eq_inner]
  -- Step 2: `ψ_sim = embedState (blockEmb 0 hn) (fun _ => false) C.pureVec`.
  let e0 : Fin C.totalQubits ↪ Fin n := blockEmb 0 (by omega)
  have hcodes :
      Circuit.ofCodes n C.gates = (Circuit.ofCodes C.totalQubits C.gates).mapWires e0 := by
    have hmap : C.gates = C.gates.map (GateCode.shift 0) := by
      rw [List.map_congr_left fun g _ => GateCode.shift_zero g, List.map_id']
    conv_lhs => rw [hmap]
    exact Circuit.ofCodes_map_shift (o := 0) (by omega) ((StatePrepCircuit.wellFormed_iff C).mp hC)
  have hψ_emb : ψ_sim = embedState e0 (fun _ => false) C.pureVec := by
    dsimp only [ψ_sim, Circuit.run]
    have hgl : glue e0 (fun _ => false) (fun _ => false) = fun _ => false := by
      funext i; by_cases h : ∃ j, e0 j = i
      · obtain ⟨j, rfl⟩ := h; simp
      · exact glue_of_not e0 _ _ (forall_not_of_not_exists h)
    rw [StatePrepCircuit.pureVec_eq, hcodes, Circuit.run, ← hgl,
      ← embedState_ket e0 (fun _ => false) (fun _ => false), Circuit.eval_mapWires_embedState, hgl]
  rw [hψ_emb, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (Matrix.mulVec (pauliMatrix P_ext) (embedState e0 (fun _ => false) C.pureVec).ofLp) ⬝ᵥ
      star (embedState e0 (fun _ => false) C.pureVec).ofLp =
    (Matrix.mulVec (pauliMatrix (StatePrepCircuit.extendPauliIdentity P C.auxQubits))
        C.pureVec.ofLp) ⬝ᵥ
      star C.pureVec.ofLp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, embedState_apply,
    apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [sum_agreeOff e0 (fun _ => false)]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [sum_agreeOff e0 (fun _ => false)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [glue_comp]
  congr 2
  rw [pauliMatrix_apply, pauliMatrix_apply]
  have hsplit : (∏ i : Fin n,
      singlePauliMatrix (P_ext i) (glue e0 a' (fun _ => false) i) (glue e0 a (fun _ => false) i)) =
      (∏ i ∈ Finset.univ.filter fun i : Fin n => i.val < C.totalQubits,
        singlePauliMatrix (P_ext i) (glue e0 a' (fun _ => false) i)
          (glue e0 a (fun _ => false) i)) *
      (∏ i ∈ Finset.univ.filter fun i : Fin n => ¬(i.val < C.totalQubits),
        singlePauliMatrix (P_ext i) (glue e0 a' (fun _ => false) i)
          (glue e0 a (fun _ => false) i)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have htail : (∏ i ∈ Finset.univ.filter fun i : Fin n => ¬(i.val < C.totalQubits),
      singlePauliMatrix (P_ext i) (glue e0 a' (fun _ => false) i)
        (glue e0 a (fun _ => false) i)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hge : ¬(i.val < C.totalQubits) := (Finset.mem_filter.mp hi).2
    have hnot : ∀ j : Fin C.totalQubits, e0 j ≠ i := fun j hj => by
      have : j.val = i.val := by simpa [e0, blockEmb] using congrArg Fin.val hj
      omega
    have hP : P_ext i = .I := by
      dsimp only [P_ext]
      change ¬(i.val < C.outQubits + C.auxQubits) at hge
      rw [dite_eq_right (by omega)]
    rw [hP, singlePauliMatrix_I, glue_of_not e0 _ _ hnot, glue_of_not e0 _ _ hnot,
      Matrix.one_apply_eq]
  rw [htail, mul_one]
  refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val (n := C.totalQubits)) h))
    (fun j _ => ⟨e0 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e0, blockEmb, j.isLt]⟩,
      by apply Fin.ext; simp [e0, blockEmb]⟩)
    (fun i hi => ?_)
  have hi' : i.val < C.totalQubits := (Finset.mem_filter.mp hi).2
  have heq : i = e0 ⟨i.val, hi'⟩ := by apply Fin.ext; simp [e0, blockEmb]
  conv_lhs => rw [heq]
  rw [glue_apply_emb, glue_apply_emb]
  have hPe : P_ext (e0 ⟨i.val, hi'⟩) =
      StatePrepCircuit.extendPauliIdentity P C.auxQubits ⟨i.val, hi'⟩ := by
    dsimp only [P_ext, e0, blockEmb, Function.Embedding.coeFn_mk]
    simp [StatePrepCircuit.extendPauliIdentity_apply]
  rw [hPe]

end Papers.arxiv_2606_19545
