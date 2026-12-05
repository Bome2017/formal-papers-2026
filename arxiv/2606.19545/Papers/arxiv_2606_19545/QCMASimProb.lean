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

public import Papers.arxiv_2606_19545.QCMASimEval
import CslibFrontier.Computability.Circuit.Quantum.Classical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Acceptance Probabilities of the Single-Copy `QCMA` Simulator (`Prop 4.1`)

Proves `acceptProb_qcmaSimPhaseCodes_invalid` (invalid flag yields acceptance probability `0`)
and `acceptProb_qcmaSimPhaseCodes_valid` (valid flags yield
`(1 / 2) * ((1 + (-1)^s Tr(P ρ_C)) / 2) + (1 / 2) * (M / 2^kPrec)`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib.Quantum Finset

/-! ### Invalid-flag acceptance probability is identically zero -/

/-- Whenever the read-only `valid` flag is `false` (and all quantum work wires start at `false`),
the single-copy simulator accepts with probability `0`, regardless of all other flags. -/
theorem acceptProb_qcmaSimPhaseCodes_invalid {L : SimLayout} (hL : L.Valid)
    (X₀ : Fin L.width → Bool)
    (hwork : ∀ q : Fin L.width, L.workBase ≤ q.val → X₀ q = false)
    (hinv : readBit X₀ L.validWire = false) :
    measureProb
      (Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaSimPhaseCodes L)) (ket X₀))
      (accepting L.width) = 0 := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  have hq_wf : ∀ g ∈ qcmaQuantumPhaseCodes L, g.WellFormed L.width := fun g hg =>
    wellFormed_qcmaSimPhaseCodes hL g (List.mem_append_left _ hg)
  have hq_no (q : Fin L.width) (hq : q.val < L.workBase ∨ L.parWire ≤ q.val) :
      ∀ g ∈ qcmaQuantumPhaseCodes L, g.1 = false → g.2.2.1 ≠ q.val := fun g hg hf => by
    have hr := qcmaQuantumPhaseCodes_targets_range hL hg hf
    omega
  set ψ := Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L)) (ket X₀)
  have hψ_val : ∀ y : Fin L.width → Bool,
      y ⟨L.validWire, L.validWire_lt_width hL⟩ ≠ false →
      ψ.ofLp y = 0 := by
    refine eval_ofPhaseCodes_preserves_wire hq_wf
      (hq_no _ (Or.inl (L.validWire_lt_workBase hL))) fun y hy => ?_
    rw [ket_apply, ite_eq_right]
    intro h; subst h
    have hvlt : L.validWire < L.width := L.validWire_lt_width hL
    exact hy (by simpa [readBit, hvlt] using hinv)
  have hψ_zero (q : Fin L.width) (hq : L.parWire ≤ q.val) :
      ∀ y : Fin L.width → Bool, y q ≠ false → ψ.ofLp y = 0 := by
    refine eval_ofPhaseCodes_preserves_wire hq_wf (hq_no q (Or.inr hq)) fun y hy => ?_
    rw [ket_apply, ite_eq_right]
    intro h; subst h
    exact hy (hwork q (le_trans L.workBase_le_parWire hq))
  rw [qcmaSimPhaseCodes_eq, Circuit.ofPhaseCodes, List.filterMap_append]
  change measureProb (Circuit.eval
      (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L) ++
        Circuit.ofPhaseCodes L.width ((postClassicalCodes L).map fun g => (false, g))) (ket X₀))
      (accepting L.width) = 0
  rw [Circuit.eval_append, Circuit.ofPhaseCodes_map,
    Circuit.measureProb_eval_ofCodes (isClassical_postClassicalCodes hL)]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hgood :
      y ⟨L.validWire, L.validWire_lt_width hL⟩ = false ∧
      ∀ q : Fin L.width, L.parWire ≤ q.val → y q = false
  · have hzero : ∀ q, L.parWire ≤ q → q < L.width → readBit y q = false := fun q hq1 hq2 => by
      simp [readBit, hq2, hgood.2 ⟨q, hq2⟩ hq1]
    have hrun := classicalRun_postClassicalCodes_zero hL y hzero
    have hvlt : L.validWire < L.width := L.validWire_lt_width hL
    have hvy : readBit y L.validWire = false := by
      simp [readBit, hvlt, hgood.1]
    rw [hvy, Bool.false_and] at hrun
    have hnot : GateCode.classicalRun (postClassicalCodes L) y ∉ accepting L.width := by
      rw [mem_accepting L.width_pos]
      simpa [readBit, L.width_pos] using hrun
    simp [hnot]
  · push Not at hgood
    have h0 : ψ.ofLp y = 0 := by
      by_cases hv : y ⟨L.validWire, L.validWire_lt_width hL⟩ = false
      · obtain ⟨q, hq, hne⟩ := hgood hv
        exact hψ_zero q hq y hne
      · exact hψ_val y hv
    dsimp only [ψ] at h0
    simp [h0]

/-! ### Exact valid-flag acceptance probability theorem -/

/-- Exact acceptance probability of the single-copy simulator under valid flags matching
`(C, P, signBit, M)` (`main.tex:380-393`):
`Pr[accept] = (1 / 2) * ((1 + (-1)^s Tr(P ρ_C)) / 2) + (1 / 2) * (M / 2^kPrec)`,
and `(pauliExpect P C.preparedState).im = 0`. -/
theorem acceptProb_qcmaSimPhaseCodes_valid {L : SimLayout} (hL : L.Valid)
    (X₀ : Fin L.width → Bool)
    (hwork : ∀ q : Fin L.width, L.workBase ≤ q.val → X₀ q = false)
    {C : StatePrepCircuit} {P : PauliString C.outQubits} {signBit : Bool} {M : ℕ}
    (hC : C.WellFormed) (hCn : C.totalQubits ≤ L.n) (hCg : C.gates.length ≤ L.n)
    (hM : M < 2 ^ L.kPrec)
    (hMatch : SimFlagsMatch L X₀ C P signBit M) :
    (pauliExpect P C.preparedState).im = 0 ∧
    measureProb
      (Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaSimPhaseCodes L)) (ket X₀))
      (accepting L.width) =
      (1 / 2 : ℝ) * ((1 + (if signBit then (-1 : ℝ) else 1) *
          (pauliExpect P C.preparedState).re) / 2) +
        (1 / 2 : ℝ) * ((M : ℝ) / ((2 ^ L.kPrec : ℕ) : ℝ)) := by
  have hL' : L.flagBase + (2 + 3 * L.n + L.kPrec + L.n * (4 * L.n + 2)) ≤ L.workBase := hL
  let P_ext : PauliString L.n := fun i => if h : i.val < C.outQubits then P ⟨i.val, h⟩ else .I
  let Φ : Qubits L.n :=
    Circuit.eval (Circuit.ofPhaseCodes L.n (pauliRotLocalCodes P_ext))
      (Circuit.run (Circuit.ofCodes L.n C.gates) (fun _ => false))
  let uhPlus (s : Fin L.n) : Bool :=
    match C.gates[s.val]? with | some (true, _, []) => false | _ => true
  let upPlus (i : Fin L.n) : Bool := !decide (P_ext i = .X ∨ P_ext i = .Y)
  have hpar_eq := pauliRot_parity_expect C hC hCn P
  have him : (pauliExpect P C.preparedState).im = 0 := by
    rw [← hpar_eq]; exact Complex.ofReal_im _
  have hre : (pauliExpect P C.preparedState).re =
      ∑ z : Fin L.n → Bool,
        (if boolParity L.n (fun i => if h : i < L.n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
              (fun i => if h : i < L.n then z ⟨i, h⟩ else false) then (-1 : ℝ) else 1) *
          ‖Φ.ofLp z‖ ^ 2 := by
    rw [← hpar_eq]; exact Complex.ofReal_re _
  refine ⟨him, ?_⟩
  -- Norm of `Φ` is `1`.
  have hΦ_norm : ∑ z : Fin L.n → Bool, ‖Φ.ofLp z‖ ^ 2 = 1 := by
    have h1 : ‖Φ‖ = 1 := by
      dsimp only [Φ]
      rw [LinearIsometryEquiv.norm_map, Circuit.norm_run]
    have h2 := measureProb_univ Φ
    rw [measureProb, h1, one_pow] at h2
    exact h2
  -- Probability of parity matching `signBit`.
  let parOf (z : Fin L.n → Bool) : Bool :=
    boolParity L.n (fun i => if h : i < L.n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
      (fun i => if h : i < L.n then z ⟨i, h⟩ else false)
  have hpauli_prob :
      (∑ z : Fin L.n → Bool, if !(parOf z ^^ signBit) then ‖Φ.ofLp z‖ ^ 2 else 0) =
      (1 + (if signBit then (-1 : ℝ) else 1) * (pauliExpect P C.preparedState).re) / 2 := by
    have hsum_add :
        (∑ z : Fin L.n → Bool, if !(parOf z ^^ signBit) then ‖Φ.ofLp z‖ ^ 2 else 0) +
        (∑ z : Fin L.n → Bool, if (parOf z ^^ signBit) then ‖Φ.ofLp z‖ ^ 2 else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hΦ_norm]
      refine Finset.sum_congr rfl fun z _ => by cases parOf z ^^ signBit <;> simp
    have hsum_sub :
        (∑ z : Fin L.n → Bool, if !(parOf z ^^ signBit) then ‖Φ.ofLp z‖ ^ 2 else 0) -
        (∑ z : Fin L.n → Bool, if (parOf z ^^ signBit) then ‖Φ.ofLp z‖ ^ 2 else 0) =
        (if signBit then (-1 : ℝ) else 1) * (pauliExpect P C.preparedState).re := by
      rw [hre, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if (!(parOf z ^^ signBit)) = true then ‖Φ.ofLp z‖ ^ 2 else 0) -
          (if (parOf z ^^ signBit) = true then ‖Φ.ofLp z‖ ^ 2 else 0) =
        (if signBit = true then (-1 : ℝ) else 1) *
          ((if parOf z = true then (-1 : ℝ) else 1) * ‖Φ.ofLp z‖ ^ 2)
      rcases Bool.eq_false_or_eq_true (parOf z) with h | h <;> cases signBit <;> simp [h]
    linarith
  -- Split `qcmaSimPhaseCodes L` and apply `Circuit.measureProb_eval_ofCodes`.
  rw [qcmaSimPhaseCodes_eq, Circuit.ofPhaseCodes, List.filterMap_append]
  change measureProb (Circuit.eval
      (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L) ++
        Circuit.ofPhaseCodes L.width ((postClassicalCodes L).map fun g => (false, g))) (ket X₀))
      (accepting L.width) = _
  rw [Circuit.eval_append, Circuit.ofPhaseCodes_map,
    Circuit.measureProb_eval_ofCodes (isClassical_postClassicalCodes hL)]
  -- Parameterize the support of `ψ` by the active quantum registers `(z_sim, z_uh, z_up, z_r,
  -- z_cmix)`.
  let Active := (Fin L.n → Bool) × (Fin L.n → Bool) × (Fin L.n → Bool) ×
    (Fin L.kPrec → Bool) × Bool
  let mkState (a : Active) : Fin L.width → Bool := fun q =>
    if h1 : q.val < L.workBase then X₀ q
    else if h2 : q.val < L.workBase + L.n then a.1 ⟨q.val - L.workBase, by omega⟩
    else if h3 : q.val < L.workBase + L.n + 3 then false
    else if h4 : q.val < L.workBase + 2 * L.n + 3 then a.2.1 ⟨q.val - (L.workBase + L.n +
      3), by omega⟩
    else if h5 : q.val < L.workBase + 3 * L.n + 3 then a.2.2.1 ⟨q.val - (L.workBase + 2 * L.n +
      3), by omega⟩
    else if h6 : q.val < L.workBase + 3 * L.n + 3 + L.kPrec then
      a.2.2.2.1 ⟨q.val - (L.workBase + 3 * L.n + 3), by omega⟩
    else if q.val = L.cMixWire then a.2.2.2.2
    else false
  let projState (y : Fin L.width → Bool) : Active :=
    ( fun i => y ⟨L.simWire i.val, L.simWire_lt_width i.isLt⟩
    , fun s => y ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩
    , fun i => y ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩
    , fun b => y ⟨L.rWire b.val, L.rWire_lt_width b.isLt⟩
    , y ⟨L.cMixWire, L.cMixWire_lt_width⟩ )
  let goodCore (y : Fin L.width → Bool) : Prop :=
    (∀ q : Fin L.width, q.val < L.workBase → y q = X₀ q) ∧
    y ⟨L.ctl1Wire, L.ctl1Wire_lt_width⟩ = false ∧
    y ⟨L.ctl2Wire, L.ctl2Wire_lt_width⟩ = false ∧
    y ⟨L.tgtActWire, L.tgtActWire_lt_width⟩ = false ∧
    (∀ q : Fin L.width, L.parWire ≤ q.val → y q = false)
  have hmk_good (a : Active) : goodCore (mkState a) := by
    refine ⟨fun q hq => by simp [mkState, hq],
      by dsimp only [mkState]; split_ifs <;> first | rfl | (rw [SimLayout.ctl1Wire_eq] at *; omega),
      by dsimp only [mkState]; split_ifs <;> first | rfl | (rw [SimLayout.ctl2Wire_eq] at *; omega),
      by dsimp only [mkState]
         split_ifs <;> first | rfl | (rw [SimLayout.tgtActWire_eq] at *; omega),
      fun q hq => ?_⟩
    rw [SimLayout.parWire_eq] at hq
    simp [mkState, SimLayout.cMixWire_eq, show ¬(q.val < L.workBase) by omega,
      show ¬(q.val < L.workBase + L.n) by omega, show ¬(q.val < L.workBase + L.n + 3) by omega,
      show ¬(q.val < L.workBase + 2 * L.n + 3) by omega,
      show ¬(q.val < L.workBase + 3 * L.n + 3) by omega,
      show ¬(q.val < L.workBase + 3 * L.n + 3 + L.kPrec) by omega,
      show q.val ≠ L.workBase + 3 * L.n + 3 + L.kPrec by omega]
  have hproj_mk (a : Active) : projState (mkState a) = a := by
    rcases a with ⟨z1, z2, z3, z4, z5⟩
    dsimp only [projState]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun s => ?_)
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun b => ?_) ?_)))
    · simp only [mkState, SimLayout.simWire_eq, show ¬(L.workBase + i.val < L.workBase) by omega,
        show L.workBase + i.val < L.workBase + L.n by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [mkState, SimLayout.uhWire_eq, show ¬(L.workBase + L.n + 3 +
      s.val < L.workBase) by omega,
        show ¬(L.workBase + L.n + 3 + s.val < L.workBase + L.n) by omega,
        show ¬(L.workBase + L.n + 3 + s.val < L.workBase + L.n + 3) by omega,
        show L.workBase + L.n + 3 + s.val < L.workBase + 2 * L.n + 3 by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [mkState, SimLayout.upWire_eq, show ¬(L.workBase + 2 * L.n + 3 +
      i.val < L.workBase) by omega,
        show ¬(L.workBase + 2 * L.n + 3 + i.val < L.workBase + L.n) by omega,
        show ¬(L.workBase + 2 * L.n + 3 + i.val < L.workBase + L.n + 3) by omega,
        show ¬(L.workBase + 2 * L.n + 3 + i.val < L.workBase + 2 * L.n + 3) by omega,
        show L.workBase + 2 * L.n + 3 + i.val < L.workBase + 3 * L.n + 3 by omega, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [mkState, SimLayout.rWire_eq, show ¬(L.workBase + 3 * L.n + 3 +
      b.val < L.workBase) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + b.val < L.workBase + L.n) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + b.val < L.workBase + L.n + 3) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + b.val < L.workBase + 2 * L.n + 3) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + b.val < L.workBase + 3 * L.n + 3) by omega,
        show L.workBase + 3 * L.n + 3 + b.val < L.workBase + 3 * L.n + 3 + L.kPrec by omega,
        ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [mkState, SimLayout.cMixWire_eq,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase + L.n) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase + L.n + 3) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase + 2 * L.n + 3) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase + 3 * L.n + 3) by omega,
        show ¬(L.workBase + 3 * L.n + 3 + L.kPrec < L.workBase + 3 * L.n + 3 + L.kPrec) by omega,
        ↓reduceDIte, ↓reduceIte]
  have hmk_proj (y : Fin L.width → Bool) (hy : goodCore y) : mkState (projState y) = y := by
    funext q
    dsimp only [mkState, projState]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · exact (hy.1 q h1).symm
    · congr 1; apply Fin.ext; dsimp only; rw [SimLayout.simWire_eq]; omega
    · have hcases : q.val = L.ctl1Wire ∨ q.val = L.ctl2Wire ∨ q.val = L.tgtActWire := by
        rw [SimLayout.ctl1Wire_eq, SimLayout.ctl2Wire_eq, SimLayout.tgtActWire_eq]; omega
      rcases hcases with hq | hq | hq
      · have : q = ⟨L.ctl1Wire, L.ctl1Wire_lt_width⟩ := Fin.ext hq
        rw [this, hy.2.1]
      · have : q = ⟨L.ctl2Wire, L.ctl2Wire_lt_width⟩ := Fin.ext hq
        rw [this, hy.2.2.1]
      · have : q = ⟨L.tgtActWire, L.tgtActWire_lt_width⟩ := Fin.ext hq
        rw [this, hy.2.2.2.1]
    · congr 1; apply Fin.ext; dsimp only; rw [SimLayout.uhWire_eq]; omega
    · congr 1; apply Fin.ext; dsimp only; rw [SimLayout.upWire_eq]; omega
    · congr 1; apply Fin.ext; dsimp only; rw [SimLayout.rWire_eq]; omega
    · congr 1; exact (Fin.ext h7).symm
    · exact (hy.2.2.2.2 q
        (by simp only [SimLayout.parWire_eq, SimLayout.cMixWire_eq] at h7 ⊢; omega)).symm
  -- Restrict sum to `goodCore` and reindex via `mkState`/`projState`.
  have hvalid_ev := eval_qcmaQuantumPhaseCodes_valid hL X₀ hwork hC hCn hCg hMatch
  have hrestrict :
      (∑ y : Fin L.width → Bool,
        if GateCode.classicalRun (postClassicalCodes L) y ∈ accepting L.width then
          ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
            (ket X₀)).ofLp y‖ ^ 2
        else 0) =
      ∑ a : Active,
        if GateCode.classicalRun (postClassicalCodes L) (mkState a) ∈ accepting L.width then
          ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
            (ket X₀)).ofLp (mkState a)‖ ^ 2
        else 0 := by
    have hfilt :
        (∑ y : Fin L.width → Bool,
          if GateCode.classicalRun (postClassicalCodes L) y ∈ accepting L.width then
            ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
              (ket X₀)).ofLp y‖ ^ 2
          else 0) =
        ∑ y ∈ Finset.univ.filter (fun y => goodCore y),
          if GateCode.classicalRun (postClassicalCodes L) y ∈ accepting L.width then
            ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
              (ket X₀)).ofLp y‖ ^ 2
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hg : goodCore y
      · simp [hg]
      · have h0 := hvalid_ev y
        rw [ite_eq_right hg] at h0
        simp [hg, h0]
    rw [hfilt]
    refine Finset.sum_nbij' projState mkState (fun _ _ => Finset.mem_univ _)
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_good a⟩)
      (fun y hy => hmk_proj y (Finset.mem_filter.mp hy).2)
      (fun a _ => hproj_mk a)
      (fun y hy => by rw [hmk_proj y (Finset.mem_filter.mp hy).2])
  rw [hrestrict]
  -- Evaluate the acceptance condition and norm-squared on `mkState a`.
  have hacc (a : Active) :
      (GateCode.classicalRun (postClassicalCodes L) (mkState a) ∈ accepting L.width) ↔
        ((if a.2.2.2.2 then !(parOf a.1 ^^ signBit) else decide (natOfBits a.2.2.2.1 < M)) =
          true) := by
    rw [mem_accepting L.width_pos]
    have hbit0 : GateCode.classicalRun (postClassicalCodes L) (mkState a) ⟨0, L.width_pos⟩ =
        readBit (GateCode.classicalRun (postClassicalCodes L) (mkState a)) 0 := by
      simp [readBit, L.width_pos]
    rw [hbit0, classicalRun_postClassicalCodes_zero hL (mkState a) (fun q hq1 hq2 => by
      simp [readBit, hq2, (hmk_good a).2.2.2.2 ⟨q, hq2⟩ hq1])]
    have hrf (w : ℕ) (hw : w < L.workBase) : readBit (mkState a) w = readBit X₀ w := by
      have hw' : w < L.width := by rw [SimLayout.width_eq]; omega
      simp [readBit, hw', (hmk_good a).1 ⟨w, hw'⟩ hw]
    rw [hrf L.validWire (L.validWire_lt_workBase hL), hMatch.1, Bool.true_and,
      hrf L.signWire (by rw [SimLayout.signWire_eq]; omega), hMatch.2.1]
    have hcm : readBit (mkState a) L.cMixWire = a.2.2.2.2 := by
      have hlt : L.cMixWire < L.width := L.cMixWire_lt_width
      have hp := congrArg (fun p => p.2.2.2.2) (hproj_mk a)
      simpa [readBit, hlt, projState] using hp
    have hpar_eq' :
        boolParity L.n (fun i => readBit (mkState a) (L.pParWire i))
          (fun i => readBit (mkState a) (L.simWire i)) = parOf a.1 := by
      suffices ∀ k ≤ L.n,
          boolParity k (fun i => readBit (mkState a) (L.pParWire i))
            (fun i => readBit (mkState a) (L.simWire i)) =
          boolParity k (fun i => if h : i < L.n then decide (P_ext ⟨i, h⟩ ≠ .I) else false)
            (fun i => if h : i < L.n then a.1 ⟨i, h⟩ else false) from this L.n le_rfl
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        have hklt : k < L.n := by omega
        rw [boolParity_succ, boolParity_succ, ih (by omega), dite_eq_left hklt, dite_eq_left hklt]
        have hpp : readBit (mkState a) (L.pParWire k) = decide (P_ext ⟨k, hklt⟩ ≠ .I) := by
          rw [hrf _ (by rw [SimLayout.pParWire_eq]; omega), (hMatch.2.2.1 k hklt).2.2]
          dsimp only [P_ext]; split_ifs <;> simp
        have hsm : readBit (mkState a) (L.simWire k) = a.1 ⟨k, hklt⟩ := by
          have hlt : L.simWire k < L.width := L.simWire_lt_width hklt
          have hp := congrFun (congrArg Prod.fst (hproj_mk a)) ⟨k, hklt⟩
          simpa [readBit, hlt, projState] using hp
        rw [hpp, hsm]
    have hnat_r : natOfBits (fun b : Fin L.kPrec => readBit (mkState a) (L.rWire b.val)) =
        natOfBits a.2.2.2.1 := by
      congr 1; funext b
      have hlt : L.rWire b.val < L.width := L.rWire_lt_width b.isLt
      have hp := congrFun (congrArg (fun p => p.2.2.2.1) (hproj_mk a)) b
      simpa [readBit, hlt, projState] using hp
    have hnat_m : natOfBits (fun b : Fin L.kPrec => readBit (mkState a) (L.mBitWire b.val)) =
      M := by
      rw [← natOfBits_testBit hM]
      congr 1; funext b
      rw [hrf _ (by rw [SimLayout.mBitWire_eq]; omega), hMatch.2.2.2.1 b.val b.isLt]
    rw [hcm, hpar_eq', hnat_r, hnat_m]
  have hnorm_a (a : Active) :
      ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
        (ket X₀)).ofLp (mkState a)‖ ^ 2 =
      ‖Φ.ofLp a.1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (a.2.1 s)‖ ^ 2) *
        (∏ i : Fin L.n, ‖bitAmp (upPlus i) (a.2.2.1 i)‖ ^ 2) *
        (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) * (1 / 2 : ℝ) := by
    rw [hvalid_ev (mkState a), ite_eq_left (hmk_good a)]
    have h1 := congrArg Prod.fst (hproj_mk a)
    have h2 := congrArg (fun p => p.2.1) (hproj_mk a)
    have h3 := congrArg (fun p => p.2.2.1) (hproj_mk a)
    dsimp only [projState] at h1 h2 h3
    rw [h1]
    have h2' (s : Fin L.n) :
        mkState a ⟨L.uhWire s.val, L.uhWire_lt_width s.isLt⟩ =
          a.2.1 s := congrFun h2 s
    have h3' (i : Fin L.n) :
        mkState a ⟨L.upWire i.val, L.upWire_lt_width i.isLt⟩ =
          a.2.2.1 i := congrFun h3 i
    simp_rw [h2', h3']
    simp only [norm_mul, norm_pow, norm_prod, mul_pow, Finset.prod_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)]
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hpow : (((Real.sqrt 2)⁻¹) ^ L.kPrec) ^ 2 = (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) := by
      rw [← pow_mul, mul_comm, pow_mul, hsq, one_div, inv_pow]; push_cast; rfl
    rw [hsq, hpow]; rfl
  have hsum_active :
      (∑ a : Active,
        if GateCode.classicalRun (postClassicalCodes L) (mkState a) ∈ accepting L.width then
          ‖(Circuit.eval (Circuit.ofPhaseCodes L.width (qcmaQuantumPhaseCodes L))
            (ket X₀)).ofLp (mkState a)‖ ^ 2
        else 0) =
      ∑ z1 : Fin L.n → Bool, ∑ z2 : Fin L.n → Bool, ∑ z3 : Fin L.n → Bool,
        ∑ z4 : Fin L.kPrec → Bool, ∑ z5 : Bool,
          if (if z5 then !(parOf z1 ^^ signBit) else decide (natOfBits z4 < M)) = true then
            ‖Φ.ofLp z1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) *
              (∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) *
              (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) * (1 / 2 : ℝ)
          else 0 := by
    simp only [Active, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun z2 _ =>
      Finset.sum_congr rfl fun z3 _ => Finset.sum_congr rfl fun z4 _ =>
      Finset.sum_congr rfl fun z5 _ => ?_
    rw [if_congr (hacc (z1, z2, z3, z4, z5)) rfl rfl, hnorm_a (z1, z2, z3, z4, z5)]
  rw [hsum_active]
  -- Sum out `z5`, `z4`, `z3`, `z2`, `z1` cleanly!
  have hsum_uh : (∑ z2 : Fin L.n → Bool, ∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) = 1 := by
    rw [(Fintype.prod_sum fun s b => ‖bitAmp (uhPlus s) b‖ ^ 2).symm]
    exact Finset.prod_eq_one fun s _ => sum_norm_sq_bitAmp (uhPlus s)
  have hsum_up : (∑ z3 : Fin L.n → Bool, ∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) = 1 := by
    rw [(Fintype.prod_sum fun i b => ‖bitAmp (upPlus i) b‖ ^ 2).symm]
    exact Finset.prod_eq_one fun i _ => sum_norm_sq_bitAmp (upPlus i)
  have hsum_r_all : (∑ _ : Fin L.kPrec → Bool, (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hsum_r_lt :
      (∑ z4 : Fin L.kPrec → Bool,
        if decide (natOfBits z4 < M) = true then (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) else 0) =
      (M : ℝ) / ((2 ^ L.kPrec : ℕ) : ℝ) := by
    rw [Fintype.sum_equiv (natOfBitsEquiv L.kPrec) _
      (fun m : Fin (2 ^ L.kPrec) => if m.val < M then (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) else 0)
      (fun z4 => by simp [natOfBitsEquiv_apply_val])]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    congr 1
    have hcard : (Finset.univ.filter fun m : Fin (2 ^ L.kPrec) => m.val < M).card = M := by
      have hbij : (Finset.univ.filter fun m : Fin (2 ^ L.kPrec) => m.val < M).card =
          (Finset.univ : Finset (Fin M)).card := by
        refine Finset.card_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun m₁ _ m₂ _ h => Fin.ext (congrArg (Fin.val (n := M)) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      simpa using hbij
    exact_mod_cast hcard
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib]
  -- Split into the `z5 = true` (Pauli) branch and `z5 = false` (dyadic coin) branch.
  have hbranch1 :
      (∑ z1 : Fin L.n → Bool, ∑ z2 : Fin L.n → Bool, ∑ z3 : Fin L.n → Bool,
        ∑ z4 : Fin L.kPrec → Bool,
          if (!(parOf z1 ^^ signBit)) = true then
            ‖Φ.ofLp z1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) *
              (∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) *
              (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) * (1 / 2 : ℝ)
          else 0) =
      (1 / 2 : ℝ) * ((1 + (if signBit then (-1 : ℝ) else 1) *
          (pauliExpect P C.preparedState).re) / 2) := by
    rw [← hpauli_prob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    by_cases hp : (!(parOf z1 ^^ signBit)) = true
    · simp only [hp, ↓reduceIte]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum_up, hsum_uh, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
      have h2ne : ((2 ^ L.kPrec : ℕ) : ℝ) ≠ 0 := by positivity
      have h2inv : ((2 ^ L.kPrec : ℕ) : ℝ) * (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) = 1 :=
        mul_inv_cancel₀ h2ne
      linear_combination (‖Φ.ofLp z1‖ ^ 2 * (1 / 2)) * h2inv
    · simp [hp]
  have hbranch2 :
      (∑ z1 : Fin L.n → Bool, ∑ z2 : Fin L.n → Bool, ∑ z3 : Fin L.n → Bool,
        ∑ z4 : Fin L.kPrec → Bool,
          if decide (natOfBits z4 < M) = true then
            ‖Φ.ofLp z1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) *
              (∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) *
              (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) * (1 / 2 : ℝ)
          else 0) =
      (1 / 2 : ℝ) * ((M : ℝ) / ((2 ^ L.kPrec : ℕ) : ℝ)) := by
    have hinner (z1 z2 z3 : Fin L.n → Bool) :
        (∑ z4 : Fin L.kPrec → Bool,
          if decide (natOfBits z4 < M) = true then
            ‖Φ.ofLp z1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) *
              (∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) *
              (((2 ^ L.kPrec : ℕ) : ℝ)⁻¹) * (1 / 2 : ℝ)
          else 0) =
        ‖Φ.ofLp z1‖ ^ 2 * (∏ s : Fin L.n, ‖bitAmp (uhPlus s) (z2 s)‖ ^ 2) *
          (∏ i : Fin L.n, ‖bitAmp (upPlus i) (z3 i)‖ ^ 2) *
          ((M : ℝ) / ((2 ^ L.kPrec : ℕ) : ℝ)) * (1 / 2 : ℝ) := by
      rw [← hsum_r_lt]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z4 _ => by split_ifs <;> ring
    simp_rw [hinner]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum_up, hsum_uh, hΦ_norm]
    ring
  rw [hbranch1, hbranch2]

end Papers.arxiv_2606_19545
