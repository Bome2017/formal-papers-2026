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

public import Papers.arxiv_2606_19545.Defs
public import Papers.arxiv_2606_19545.FlatEncoding

/-!
# Unconditional non-degenerate non-vacuity witnesses

This module constructs concrete, non-degenerate joint-hypothesis YES- and NO-instance witnesses
for `LPC`, `PureLPC`, `LPCBounded`, and `GapMWC (9 / 8)` on intended-domain objects (at least 2
qubits / nontrivial `2 × 4` binary linear codes).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib.Quantum Finset Matrix
open scoped BigOperators InnerProductSpace

/-- Non-degenerate 2-qubit pure YES-instance of `LPC`, `PureLPC`, and `LPCBounded (Polynomial.C 2)`
(`|00⟩`, `ε = 1 / 2`). -/
theorem exists_PureLPC_yes_nondegenerate :
    ∃ I : LPCInstance, 2 ≤ I.circuit.outQubits ∧
      I ∈ PureLPC.yes ∧ I ∈ LPC.yes ∧ I ∈ (LPCBounded (Polynomial.C 2)).yes := by
  let I : LPCInstance :=
    { circuit := { outQubits := 2, auxQubits := 0, gates := [] }, eps := 1 / 2 }
  have hyes : I ∈ LPC.yes := by
    rw [mem_yes_LPC]
    refine ⟨(LPCInstance.wellFormed_iff _).mpr
        ⟨(StatePrepCircuit.wellFormed_iff _).mpr (by intro g hg; simp [I] at hg),
          by norm_num, by norm_num⟩,
      pauliZString (fun i : Fin 2 => if i.val = 0 then (1 : ZMod 2) else 0), ?_, ?_⟩
    · intro h
      have h0 := congrFun ((pauliZString_eq_identity_iff _).mp h) ⟨0, by decide⟩
      simp at h0
    · rw [StatePrepCircuit.pauliExpect_preparedState_eq_inner I.circuit]
      have hpure : I.circuit.pureVec = ket (fun _ : Fin (2 + 0) => false) := by
        rw [StatePrepCircuit.pureVec_eq]; dsimp only [I]; simp [Circuit.run]; rfl
      rw [hpure]
      have hext : StatePrepCircuit.extendPauliIdentity
            (pauliZString fun i : Fin 2 => if i.val = 0 then (1 : ZMod 2) else 0) 0 =
          pauliZString fun i : Fin (2 + 0) => if i.val = 0 then (1 : ZMod 2) else 0 := by
        funext i
        rw [StatePrepCircuit.extendPauliIdentity_apply, dite_eq_left i.isLt]
      rw [hext, EuclideanSpace.inner_eq_star_dotProduct]
      change ((1 / 2 : ℚ) : ℝ) ≤ ‖(Matrix.mulVec
          (pauliMatrix (pauliZString fun i : Fin 2 => if i.val = 0 then (1 : ZMod 2) else 0))
          (ket (fun _ : Fin 2 => false)).ofLp) ⬝ᵥ star (ket (fun _ : Fin 2 => false)).ofLp‖
      simp only [dotProduct, Matrix.mulVec, ket_apply, Pi.star_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_one, star_zero]
      rw [pauliMatrix_apply, Fin.prod_univ_two]
      simp [pauliZString_apply, singlePauliMatrix_Z, singlePauliMatrix_I, pauliZ_apply]
      norm_num
  have hbd : (1 : ℝ) ≤
      (((Polynomial.C 2).eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by
    simp [I]
  exact ⟨I, by decide, (mem_yes_PureLPC).mpr ⟨hyes, (StatePrepCircuit.isPure_iff _).mpr rfl⟩,
    hyes, (mem_yes_LPCBounded).mpr ⟨hyes, hbd⟩⟩

/-- Non-degenerate 10-qubit pure NO-instance of `PureLPC`, `LPC`, and `LPCBounded (Polynomial.C 2)`
prepared by `flatEncCodes 10` (`ε = 1 / 2`, every non-identity Pauli has expectation `≤ 1 / 4`). -/
theorem exists_PureLPC_no_nondegenerate :
    ∃ I : LPCInstance, 2 ≤ I.circuit.outQubits ∧
      I ∈ PureLPC.no ∧ I ∈ LPC.no ∧ I ∈ (LPCBounded (Polynomial.C 2)).no := by
  let C10 : StatePrepCircuit :=
    { outQubits := 10, auxQubits := 0, gates := flatEncCodes 10 (by omega) }
  let I : LPCInstance := { circuit := C10, eps := 1 / 2 }
  have hno : I ∈ LPC.no := by
    rw [mem_no_LPC]
    refine ⟨(LPCInstance.wellFormed_iff _).mpr
        ⟨(StatePrepCircuit.wellFormed_iff _).mpr (wellFormed_flatEncCodes (by omega)),
          by norm_num, by norm_num⟩,
      fun P hP => ?_⟩
    rw [StatePrepCircuit.pauliExpect_preparedState_eq_inner C10 P]
    have hext : StatePrepCircuit.extendPauliIdentity P 0 = P := funext fun i => by
      simp [StatePrepCircuit.extendPauliIdentity_apply]
    have hzero : (fun _ : Fin 10 => false) = flatInput 10 false := funext fun i => by
      rw [flatInput_apply]; split_ifs <;> rfl
    have hpure : C10.pureVec =
        Circuit.run (Circuit.ofCodes 10 (flatEncCodes 10 (by omega))) (flatInput 10 false) := by
      rw [StatePrepCircuit.pureVec_eq, ← hzero]; rfl
    rw [hext, hpure]
    refine (pauli_flat_inner_bound (by omega : 3 ≤ 10) false false hP).trans ?_
    have hpow : (Real.sqrt 2) ^ 10 = (32 : ℝ) := by
      rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hpow]; norm_num
  have hbd : (1 : ℝ) ≤
      (((Polynomial.C 2).eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by
    simp [I]
  exact ⟨I, by decide, (mem_no_PureLPC).mpr ⟨hno, (StatePrepCircuit.isPure_iff _).mpr rfl⟩,
    hno, (mem_no_LPCBounded).mpr ⟨hno, hbd⟩⟩

/-- Non-degenerate `2 × 4` YES-instance and NO-instance of `(9 / 8)-GapMWC` (each with nontrivial
4-codeword binary linear code and `threshold = 1`). -/
theorem exists_GapMWC_yes_and_no_nondegenerate :
    (∃ I : GapMWCInstance, 2 ≤ I.rows ∧ 2 ≤ I.cols ∧ I ∈ (GapMWC (9 / 8)).yes) ∧
    (∃ I : GapMWCInstance, 2 ≤ I.rows ∧ 2 ≤ I.cols ∧ I ∈ (GapMWC (9 / 8)).no) := by
  constructor
  · let I : GapMWCInstance :=
      { rows := 2, cols := 4
        entries := [[true, false, false, false], [false, true, false, false]]
        threshold := 1 }
    have hwf : I.WellFormed := (I.wellFormed_iff).mpr ⟨rfl, by decide, by decide⟩
    let c₀ : Fin 4 → ZMod 2 :=
      (fun i : Fin 2 => if i.val = 0 then (1 : ZMod 2) else 0) ᵥ* I.toMatrix
    have hc₀_val (j : Fin 4) : c₀ j = if j.val = 0 then 1 else 0 := by
      dsimp only [c₀]
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases j <;> simp [I, GapMWCInstance.toMatrix_apply, boolToZMod2_true, boolToZMod2_false]
    have hc₀_ne : c₀ ≠ 0 := fun h0 =>
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [hc₀_val] using congrFun h0 (0 : Fin 4))
    have hne : I.code ≠ ⊥ := by
      intro hbot
      have hmem : c₀ ∈ I.code := by
        rw [GapMWCInstance.code_eq, Matrix.generatedBy_def, LinearMap.mem_range]
        exact ⟨fun i : Fin 2 => if i.val = 0 then (1 : ZMod 2) else 0, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hc₀_ne hmem
    have hmin_le : I.minDist ≤ 1 := by
      refine (I.minDist_le_hammingNorm_vecMul hc₀_ne).trans ?_
      change hammingNorm c₀ ≤ 1
      have hfilt : (Finset.univ.filter fun j : Fin 4 => c₀ j ≠ 0) = {(0 : Fin 4)} := by
        ext j; fin_cases j <;> simp [hc₀_val]
      simp [hammingNorm, hfilt]
    exact ⟨I, by decide, by decide, (mem_yes_GapMWC).mpr ⟨hwf, hne, hmin_le⟩⟩
  · let I : GapMWCInstance :=
      { rows := 2, cols := 4
        entries := [[true, true, false, false], [false, false, true, true]]
        threshold := 1 }
    have hwf : I.WellFormed := (I.wellFormed_iff).mpr ⟨rfl, by decide, by decide⟩
    have hcw (x : Fin 2 → ZMod 2) (j : Fin 4) :
        (x ᵥ* I.toMatrix) j = if j.val < 2 then x 0 else x 1 := by
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      fin_cases j <;> simp [I, GapMWCInstance.toMatrix_apply, boolToZMod2_true, boolToZMod2_false]
    have hne : I.code ≠ ⊥ := by
      intro hbot
      let x₀ : Fin 2 → ZMod 2 := fun i => if i.val = 0 then 1 else 0
      have hmem : x₀ ᵥ* I.toMatrix ∈ I.code := by
        rw [GapMWCInstance.code_eq, Matrix.generatedBy_def, LinearMap.mem_range]; exact ⟨x₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrFun hmem (0 : Fin 4)
      simp [hcw, x₀] at h0
    have hmin_ge : 2 ≤ I.minDist := by
      obtain ⟨x, hx_ne, hx_wt⟩ := I.exists_vecMul_hammingNorm_eq_minDist hne
      rw [← hx_wt]
      have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        apply hx_ne; funext j; rw [hcw]; split_ifs <;> [exact h.1; exact h.2]
      rcases hx01 with h0 | h1
      · have hsub : ({(0 : Fin 4), 1} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j : Fin 4 => (x ᵥ* I.toMatrix) j ≠ 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_filter]
          rcases hj with rfl | rfl <;> exact ⟨Finset.mem_univ _, by simp [hcw, h0]⟩
        exact (by decide : 2 ≤ ({(0 : Fin 4), 1} : Finset (Fin 4)).card).trans
          (Finset.card_le_card hsub)
      · have hsub : ({(2 : Fin 4), 3} : Finset (Fin 4)) ⊆
            Finset.univ.filter fun j : Fin 4 => (x ᵥ* I.toMatrix) j ≠ 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rw [Finset.mem_filter]
          rcases hj with rfl | rfl <;> exact ⟨Finset.mem_univ _, by simp [hcw, h1]⟩
        exact (by decide : 2 ≤ ({(2 : Fin 4), 3} : Finset (Fin 4)).card).trans
          (Finset.card_le_card hsub)
    refine ⟨I, by decide, by decide, (mem_no_GapMWC).mpr ⟨hwf, hne, by norm_num, ?_⟩⟩
    have : (2 : ℝ) ≤ (I.minDist : ℝ) := by exact_mod_cast hmin_ge
    dsimp only [I]; linarith

end Papers.arxiv_2606_19545
