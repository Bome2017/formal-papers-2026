module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.ExactWeight
public import Papers.arxiv_2601_03243.GateSimulation
public import Papers.arxiv_2601_03243.QNCwfGates
import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Collapse of Constant-Depth Quantum Threshold and Fanout Circuit Classes

This module proves Corollaries `cor:exact_qtc0` and `cor:qtc0_exact_intro` of `arXiv:2601.03243`,
combining `GateSimulation.lean` (`qacwf_subset_qtc`) and `QNCwfGates.lean` with clean exact
simulation of `thresholdGate m k` in constant-depth `O(m^3)`-size $\mathsf{QNC}_{\mathrm{wf}}$
(`qtc_subset_qncwf`), establishing:
$\mathsf{EQTC}^0 = \mathsf{EQNC}^0_{\mathrm{wf}} = \mathsf{EQAC}^0_{\mathrm{wf}}$ and
$\mathsf{BQTC}^0 = \mathsf{BQNC}^0_{\mathrm{wf}} = \mathsf{BQAC}^0_{\mathrm{wf}}$.

## Main results

* `Papers.arxiv_2601_03243.qtc_subset_qncwf`: $\mathsf{EQTC}^0 \subseteq
  \mathsf{EQNC}^0_{\mathrm{wf}}$ and $\mathsf{BQTC}^0 \subseteq
  \mathsf{BQNC}^0_{\mathrm{wf}}$.
* `Papers.arxiv_2601_03243.cor_exact_qtc0`: Corollary `cor:exact_qtc0`.
* `Papers.arxiv_2601_03243.cor_qtc0_exact_intro`: Corollary `cor:qtc0_exact_intro`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Two-qubit controlled phase circuit over `QNCwfGateSet` (single 2-qubit gate). -/
private theorem qncwf_cphase (θ : ℝ) :
    ∃ CP : LayeredCircuit 2,
      CP.IsOver QNCwfGateSet ∧ CP.depth ≤ 4 ∧ CP.gateCount ≤ 5 ∧
      ∀ y : Fin 2 → Bool,
        CP.eval (ket y) = (if y 0 && y 1 then Complex.exp (θ * Complex.I) else 1) • ket y := by
  let d : (Fin 2 → Bool) → ℂ := fun y => if y 0 && y 1 then Complex.exp (θ * Complex.I) else 1
  have hd : ∀ y, star (d y) * d y = 1 := fun y => by
    dsimp only [d]; split_ifs
    · rw [RCLike.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp
  let U : Gate 2 := ⟨Matrix.diagonal d, Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext x y; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hxy
    · subst hxy; exact hd x
    · rfl)⟩
  let g : PlacedGate 2 := ⟨2, U, Function.Embedding.refl _⟩
  refine ⟨LayeredCircuit.ofGate g,
    LayeredCircuit.isOver_ofGate (QNCGateSet_subset_QNCwfGateSet (two_mem_QNCGateSet U)),
    by simp, by simp, fun y => ?_⟩
  rw [LayeredCircuit.eval_ofGate]
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hagr : ∀ j : Fin 2, (¬∃ i : Fin 2, (Function.Embedding.refl (Fin 2)) i = j) → z j = y j :=
    fun j hj => absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left hagr]
  simp only [g, U, Matrix.diagonal_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ket_apply]
  change (if z = y then d z else 0) = d y * if z = y then 1 else 0
  split_ifs with hzy
  · subst hzy; ring
  · ring

/-- Clean fanout circuit of any degree `t` in `QNC_wf` (depth `≤ 1`, gate count `≤ 1`). -/
private theorem qncwf_clean_fanout (t : ℕ) :
    ∃ CF : LayeredCircuit (t + 1 + 0),
      CF.IsOver QNCwfGateSet ∧ CF.depth ≤ 1 ∧ CF.gateCount ≤ 1 ∧ CleanFanout CF := by
  cases t with
  | zero =>
    refine ⟨LayeredCircuit.empty 1, LayeredCircuit.isOver_empty _, by simp, by simp, ?_⟩
    rw [cleanFanout_iff]; intro b y
    simp only [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty]
    congr 2; funext i; refine Fin.cases rfl (fun j => Fin.elim0 j) i
  | succ t =>
    refine ⟨LayeredCircuit.ofGate (placedFanoutGate (k := t + 1) (Function.Embedding.refl _)),
      LayeredCircuit.isOver_ofGate (placedFanoutGate_mem_QNCwfGateSet (by omega) _),
      by simp, by simp, ?_⟩
    rw [cleanFanout_iff]; intro b y
    rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedFanoutGate_eval_ket]
    congr 1; funext q
    have h0 : (joinBits (Fin.cons b y) (zeroStr 0)) 0 = b := by
      rw [show (0 : Fin ((t + 1) + 1 + 0)) = Fin.castAdd 0 0 from rfl, joinBits_castAdd,
        Fin.cons_zero]
    simp only [Function.Embedding.refl_apply]
    rw [h0]
    refine Fin.cases ?_ (fun i => ?_) q
    · have hno : ¬∃ s : Fin (t + 1), s.succ = (0 : Fin ((t + 1) + 1 + 0)) := fun ⟨s, hs⟩ =>
        Fin.succ_ne_zero s hs
      rw [ite_eq_right hno]
      have h0' : (0 : Fin ((t + 1) + 1 + 0)) = Fin.castAdd 0 0 := rfl
      rw [h0', joinBits_castAdd, joinBits_castAdd, Fin.cons_zero, Fin.cons_zero]
    · have hex : ∃ s : Fin (t + 1), s.succ = i.succ := ⟨i, rfl⟩
      rw [ite_eq_left hex]
      have hi' : (i.succ : Fin ((t + 1) + 1 + 0)) = Fin.castAdd 0 i.succ := rfl
      rw [hi', joinBits_castAdd, joinBits_castAdd, Fin.cons_succ, Fin.cons_succ]

/-- Reindex a clean `QNC_wf` circuit computing `Th_{≥ k}` on `m + a + 1` wires to a
`CleanSimulatesGate (thresholdGate m k)` circuit on `(m + 1) + a` wires. -/
private theorem qncwf_sim_of_clean {m k a : ℕ} (C : LayeredCircuit (m + a + 1))
    (hCB : C.IsOver QNCwfGateSet) (hC : CleanComputes C (Cslib.threshold m k)) :
    ∃ Sim : LayeredCircuit ((m + 1) + a),
      Sim.IsOver QNCwfGateSet ∧ Sim.depth = C.depth ∧ Sim.gateCount = C.gateCount ∧
      CleanSimulatesGate (thresholdGate m k) Sim := by
  let σ : Fin (m + a + 1) ≃ Fin ((m + 1) + a) :=
    { toFun := fun i =>
        if h1 : i.1 < m then ⟨i.1, by omega⟩
        else if h2 : i.1 < m + a then ⟨i.1 + 1, by omega⟩
        else ⟨m, by omega⟩
      invFun := fun j =>
        if h1 : j.1 < m then ⟨j.1, by omega⟩
        else if h2 : j.1 = m then Fin.last (m + a)
        else ⟨j.1 - 1, by omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        by_cases h1 : i.1 < m
        · simp [h1]
        · by_cases h2 : i.1 < m + a
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(i.1 + 1 < m) := by omega
            have hb : ¬(i.1 + 1 = m) := by omega
            simp only [ha, hb, ↓reduceDIte]; omega
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(m < m) := by omega
            simp only [ha, ↓reduceDIte, Fin.val_last]; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        by_cases h1 : j.1 < m
        · simp [h1]
        · by_cases h2 : j.1 = m
          · simp only [h2, ↓reduceDIte]
            have ha : ¬(m + a < m) := by omega
            simp [ha]
          · simp only [h1, h2, ↓reduceDIte]
            have ha : ¬(j.1 - 1 < m) := by omega
            have hb : j.1 - 1 < m + a := by omega
            simp only [ha, hb, ↓reduceDIte]; omega }
  let e : Fin (m + a + 1) ↪ Fin ((m + 1) + a) := σ.toEmbedding
  have he_apply : ∀ i : Fin (m + a + 1), e i =
      if h1 : i.1 < m then ⟨i.1, by omega⟩
      else if h2 : i.1 < m + a then ⟨i.1 + 1, by omega⟩
      else ⟨m, by omega⟩ := fun _ => rfl
  have hinv_apply : ∀ j : Fin ((m + 1) + a), σ.symm j =
      if h1 : j.1 < m then ⟨j.1, by omega⟩
      else if h2 : j.1 = m then Fin.last (m + a)
      else ⟨j.1 - 1, by omega⟩ := fun _ => rfl
  refine ⟨C.mapWires e, LayeredCircuit.isOver_mapWires e hCB,
    LayeredCircuit.depth_mapWires _ _, LayeredCircuit.gateCount_mapWires _ _,
    cleanSimulatesGate_iff.mpr fun x => ?_⟩
  let xIn : BitString m := fun i => x i.castSucc
  let b : Bool := x (Fin.last m)
  have hcomp : joinBits x (zeroStr a) ∘ e =
      Function.update (initBasis (a := a) xIn) (Fin.last (m + a)) b := by
    funext i; rw [Function.comp_apply, he_apply]
    by_cases h1 : i.1 < m
    · have hi' : (⟨i.1, by omega⟩ : Fin ((m + 1) + a)) = Fin.castAdd a ⟨i.1, by omega⟩ := rfl
      have hneL : i ≠ Fin.last (m + a) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      rw [dite_eq_left h1, Function.update_of_ne hneL, initBasis_apply, dite_eq_left h1,
        hi', joinBits_castAdd]; rfl
    · by_cases h2 : i.1 < m + a
      · have hi' : (⟨i.1 + 1, by omega⟩ : Fin ((m + 1) + a)) =
            Fin.natAdd (m + 1) ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp; omega)
        have hneL : i ≠ Fin.last (m + a) := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [dite_eq_right h1, dite_eq_left h2, Function.update_of_ne hneL, initBasis_apply,
          dite_eq_right h1, hi', joinBits_natAdd]; simp
      · have hiL : i = Fin.last (m + a) := Fin.ext (by simp; omega)
        have hi' : (⟨m, by omega⟩ : Fin ((m + 1) + a)) = Fin.castAdd a (Fin.last m) := rfl
        rw [dite_eq_right h1, dite_eq_right h2, hi', joinBits_castAdd]
        rw [hiL, Function.update_self]
  have hk : ket (joinBits x (zeroStr a)) =
      embedState e (joinBits x (zeroStr a))
        (ket (Function.update (initBasis (a := a) xIn) (Fin.last (m + a)) b)) := by
    rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e _)]
  rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
    (cleanComputes_iff C _).mp hC xIn b, embedState_ket]
  have hthr : unitaryEquiv (thresholdGate m k) (ket x) =
      ket (Function.update x (Fin.last m) (b ^^ Cslib.threshold m k xIn)) :=
    unitaryEquiv_thresholdGate_ket x
  rw [hthr, tensorState_ket]
  congr 1; funext q
  have hmem : e (σ.symm q) = q := σ.apply_symm_apply q
  rw [← hmem, glue_apply_emb]
  by_cases h1 : q.1 < m
  · have hq' : q = Fin.castAdd a ⟨q.1, by omega⟩ := Fin.ext rfl
    have hneL : (⟨q.1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hinv : σ.symm q = ⟨q.1, by omega⟩ := by rw [hinv_apply, dite_eq_left h1]
    have hneL' : σ.symm q ≠ Fin.last (m + a) := fun h => by
      have := congrArg Fin.val h; rw [hinv] at this; simp at this; omega
    rw [Function.update_of_ne hneL', hmem, hinv, initBasis_apply, dite_eq_left h1]
    conv_rhs => rw [hq']
    rw [joinBits_castAdd, Function.update_of_ne hneL]; rfl
  · by_cases h2 : q.1 = m
    · have hq' : q = Fin.castAdd a (Fin.last m) := Fin.ext (by simp [h2])
      have hinv : σ.symm q = Fin.last (m + a) := by
        rw [hinv_apply, dite_eq_right h1, dite_eq_left h2]
      rw [hmem, hinv, Function.update_self, hq', joinBits_castAdd, Function.update_self]
    · have hq' : q = Fin.natAdd (m + 1) ⟨q.1 - (m + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      have hinv : σ.symm q = ⟨q.1 - 1, by omega⟩ := by
        rw [hinv_apply, dite_eq_right h1, dite_eq_right h2]
      have hneL' : σ.symm q ≠ Fin.last (m + a) := fun h => by
        have := congrArg Fin.val h; rw [hinv] at this; simp at this; omega
      rw [Function.update_of_ne hneL', hmem, hinv, initBasis_apply,
        dite_eq_right (by dsimp only; omega)]
      conv_rhs => rw [hq']
      rw [joinBits_natAdd, zeroStr_apply]

/-- Clean exact-weight circuit `EX_j` in `QNC_wf` of depth `≤ 33` and `O(m^2)` size. -/
private theorem qncwf_clean_ex {m j : ℕ} (hm1 : 1 ≤ m) (hj : j ≤ m) :
    ∃ (aEX : ℕ) (CEX : LayeredCircuit (m + aEX + 1)),
      CEX.IsOver QNCwfGateSet ∧ CEX.depth ≤ 33 ∧
      aEX ≤ 10 * (m + 1) ^ 2 + 20 ∧ CEX.gateCount ≤ 120 * (m + 1) ^ 2 + 120 ∧
      CleanComputes CEX (exactWeightFn m j) := by
  let r : ℕ := Nat.log 2 m
  have h2r_le : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2r1_le : 2 ^ (r + 1) ≤ 2 * m := by rw [pow_succ]; omega
  have hr_le : r ≤ m := Nat.log_le_self 2 m
  obtain ⟨aAnd, C_and, hAndB, hAndD, haAnd, hAndG, hAndC⟩ := qncwf_clean_and (r + 1) (by omega)
  obtain ⟨CF_R, hFRB, hFRd, hFRg, hFR⟩ := qncwf_clean_fanout r
  obtain ⟨CF_M, hFMB, hFMd, hFMg, hFM⟩ := qncwf_clean_fanout (m - 1)
  obtain ⟨CEX, hCB, hCd, hCg, hCc⟩ := exactWeight_of_fanout
    (fun U => QNCGateSet_subset_QNCwfGateSet (single_mem_QNCGateSet U))
    qncwf_cphase
    gateSetInvClosed_QNCwf hm1 hj CF_R hFRB hFR CF_M hFMB hFM C_and hAndB hAndC
  have h2r2 : 2 ^ (r + 1 + 1) ≤ 4 * m := by rw [pow_succ]; omega
  refine ⟨m * r + m * 0 + (r + 1) * (m + 0) + aAnd, CEX, hCB, by omega, ?_, ?_, hCc⟩
  · have h1 : aAnd ≤ (r + 3) * (4 * m) := haAnd.trans (Nat.mul_le_mul_left _ h2r2)
    nlinarith
  · have h1a : 6 * (r + 1 + 1) * 2 ^ (r + 1 + 1) ≤ 6 * (r + 1 + 1) * (4 * m) :=
      Nat.mul_le_mul_left _ h2r2
    have h1b : 9 * 2 ^ (r + 1 + 1) ≤ 9 * (4 * m) := Nat.mul_le_mul_left _ h2r2
    have h1 : C_and.gateCount ≤ 6 * (r + 2) * (4 * m) + 9 * (4 * m) + 2 := by
      have heq : 6 * (r + 1 + 1) * (4 * m) = 6 * (r + 2) * (4 * m) := by ring
      omega
    nlinarith

/-- Parallel fanout in `QNC_wf` copying `m` input bits `L` times into the first `m + m * (L - 1)`
wires while preserving wire `Fin.last (m + aTot)` and zeroing the remaining ancillas. -/
private theorem qncwf_parallel_fanout {m L aTot : ℕ} (hm1 : 1 ≤ m) (hL1 : 1 ≤ L)
    (haTot : m * (L - 1) ≤ aTot) :
    ∃ CFan : LayeredCircuit (m + aTot + 1),
      CFan.IsOver QNCwfGateSet ∧ CFan.depth ≤ 1 ∧ CFan.gateCount ≤ m ∧
      ∀ (x : BitString m) (c : Bool),
        CFan.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c)) =
          ket (fun q : Fin (m + aTot + 1) =>
            if _h1 : q.1 < m + m * (L - 1) then x ⟨q.1 % m, Nat.mod_lt _ hm1⟩
            else if q = Fin.last (m + aTot) then c else false) := by
  let N : ℕ := m + aTot + 1
  by_cases hL1' : L = 1
  · refine ⟨LayeredCircuit.empty (m + aTot + 1), LayeredCircuit.isOver_empty _,
      by simp, by simp, ?_⟩
    intro x c
    simp only [LayeredCircuit.eval_empty, hL1', Nat.sub_self, mul_zero, add_zero]
    congr 1; funext q
    by_cases h1 : q.1 < m
    · have hneL : q ≠ Fin.last (m + aTot) := fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
      simp [Function.update_of_ne hneL, initBasis_apply, h1, Nat.mod_eq_of_lt h1]
    · by_cases hL : q = Fin.last (m + aTot)
      · subst hL; simp
      · rw [dite_eq_right h1, Function.update_of_ne hL, ite_eq_right hL, initBasis_apply,
          dite_eq_right h1]
  · have hL2 : 1 ≤ L - 1 := by omega
    let eFan (i : Fin m) : Fin ((L - 1) + 1) ↪ Fin N :=
      ⟨fun s =>
        if hs0 : s.1 = 0 then ⟨i.1, by dsimp only [N]; omega⟩
        else ⟨m + (s.1 - 1) * m + i.1, by
          have : s.1 - 1 + 1 ≤ L - 1 := by omega
          dsimp only [N]; nlinarith [i.2, haTot]⟩,
       fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        split_ifs at hv with ha hb hb
        · exact Fin.ext (by omega)
        · dsimp only at hv; omega
        · dsimp only at hv; omega
        · dsimp only at hv
          have hq := congrArg (· / m) (show m * (a.1 - 1) + i.1 = m * (b.1 - 1) + i.1 by
            rw [mul_comm m (a.1 - 1), mul_comm m (b.1 - 1)]; omega)
          rw [Nat.mul_add_div hm1, Nat.mul_add_div hm1, Nat.div_eq_of_lt i.2] at hq
          exact Fin.ext (by omega)⟩
    have heFan_apply : ∀ (i : Fin m) (s : Fin ((L - 1) + 1)),
        eFan i s = if hs0 : s.1 = 0 then ⟨i.1, by dsimp only [N]; omega⟩
          else ⟨m + (s.1 - 1) * m + i.1, by
            have : s.1 - 1 + 1 ≤ L - 1 := by omega
            dsimp only [N]; nlinarith [i.2, haTot]⟩ := fun _ _ => rfl
    have hFd : ((List.finRange m).map fun i =>
        (LayeredCircuit.ofGate (placedFanoutGate (k := L - 1)
          (Function.Embedding.refl _))).mapWires (eFan i)).Pairwise
        (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
      rw [List.pairwise_map]
      exact (List.nodup_finRange m).imp fun {i₁ i₂} hi =>
        LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
          have hv := congrArg Fin.val heq
          rw [heFan_apply, heFan_apply] at hv
          split_ifs at hv with ha hb hb
          · dsimp only at hv; exact hi (Fin.ext hv)
          · dsimp only at hv; omega
          · dsimp only at hv; omega
          · dsimp only at hv
            have hmod := congrArg (· % m)
              (show (a.1 - 1) * m + i₁.1 = (b.1 - 1) * m + i₂.1 by omega)
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
            exact hi (Fin.ext hmod)) _ _
    let CFan : LayeredCircuit N :=
      LayeredCircuit.parallel ((List.finRange m).map fun i =>
        (LayeredCircuit.ofGate (placedFanoutGate (k := L - 1)
          (Function.Embedding.refl _))).mapWires (eFan i)) hFd
    refine ⟨CFan,
      LayeredCircuit.isOver_parallel _ hFd fun D hD => by
        rcases List.mem_map.mp hD with ⟨_, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _
          (LayeredCircuit.isOver_ofGate (placedFanoutGate_mem_QNCwfGateSet hL2 _)),
      LayeredCircuit.depth_parallel_le _ hFd fun D hD => by
        rcases List.mem_map.mp hD with ⟨_, _, rfl⟩; simp, ?_, ?_⟩
    · rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun i =>
          (LayeredCircuit.ofGate (placedFanoutGate (k := L - 1)
            (Function.Embedding.refl _))).mapWires (eFan i))) =
          (List.finRange m).map fun _ => 1 := List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp
    · intro x c
      let initC : Fin N → Bool :=
        Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c
      dsimp only [CFan]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ m),
          (LayeredCircuit.concat (((List.finRange m).take l).map fun i =>
            (LayeredCircuit.ofGate (placedFanoutGate (k := L - 1)
              (Function.Embedding.refl _))).mapWires (eFan i))).eval (ket initC) =
          ket (fun q : Fin N =>
            if q.1 < m + m * (L - 1) ∧ q.1 % m < l then x ⟨q.1 % m, Nat.mod_lt _ hm1⟩
            else initC q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange m).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            LayeredCircuit.eval_concat_append, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          let i₀ : Fin m := ⟨l, hl⟩
          have hget : (List.finRange m)[l]'hlt = i₀ := by simp [i₀]
          rw [hget]
          let y0 : Fin N → Bool := fun q =>
            if q.1 < m + m * (L - 1) ∧ q.1 % m < l then x ⟨q.1 % m, Nat.mod_lt _ hm1⟩
            else initC q
          have hcomp : y0 ∘ eFan i₀ = Fin.cons (x i₀) (zeroStr (L - 1)) := by
            funext s; refine Fin.cases ?_ (fun j => ?_) s
            · rw [Function.comp_apply, heFan_apply,
                dite_eq_left (by simp : (0 : Fin ((L - 1) + 1)).1 = 0), Fin.cons_zero]
              dsimp only [y0, i₀]
              have hnot : ¬(l < m + m * (L - 1) ∧ l % m < l) := by
                rw [Nat.mod_eq_of_lt hl]; omega
              have hneL : (⟨l, by dsimp only [N]; omega⟩ : Fin N) ≠
                  Fin.last (m + aTot) := fun h => by
                have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
              rw [ite_eq_right hnot]; dsimp only [initC]
              rw [Function.update_of_ne hneL, initBasis_apply]
              dsimp only; rw [dite_eq_left (by omega)]
            · rw [Function.comp_apply, heFan_apply,
                dite_eq_right (by simp : (j.succ : ℕ) ≠ 0), Fin.cons_succ, zeroStr_apply]
              dsimp only [y0, i₀]
              have hsub : j.succ.1 - 1 = j.1 := Nat.add_sub_cancel j.1 1
              have hmod : (m + (j.succ.1 - 1) * m + l) % m = l := by
                rw [hsub, show m + j.1 * m + l = (1 + j.1) * m + l by ring,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
              have hnot : ¬(m + (j.succ.1 - 1) * m + l < m + m * (L - 1) ∧
                  (m + (j.succ.1 - 1) * m + l) % m < l) := by rw [hmod]; omega
              have hmulj := Nat.mul_le_mul_left m (show j.1 + 1 ≤ L - 1 by exact j.2)
              rw [mul_add, mul_one] at hmulj
              have hneL : (⟨m + (j.succ.1 - 1) * m + l,
                  by rw [hsub, mul_comm j.1 m]; dsimp only [N]; omega⟩ : Fin N) ≠
                  Fin.last (m + aTot) := fun h => by
                have := congrArg Fin.val h; simp only [Fin.val_last] at this
                rw [hsub, mul_comm j.1 m] at this; omega
              rw [ite_eq_right hnot]; dsimp only [initC]
              rw [Function.update_of_ne hneL, initBasis_apply,
                dite_eq_right (by dsimp only; omega)]
          have hk : ket y0 = embedState (eFan i₀) y0
              (ket (Fin.cons (x i₀) (zeroStr (L - 1)))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eFan i₀) y0)]
          change ((LayeredCircuit.ofGate (placedFanoutGate (k := L - 1)
            (Function.Embedding.refl _))).mapWires (eFan i₀)).eval (ket y0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_ofGate,
            placedFanoutGate_eval_ket, embedState_ket]
          congr 1; funext q
          by_cases hmem : ∃ s : Fin ((L - 1) + 1), eFan i₀ s = q
          · obtain ⟨s, rfl⟩ := hmem
            rw [glue_apply_emb]
            refine Fin.cases ?_ (fun j => ?_) s
            · have hno : ¬∃ t : Fin (L - 1), t.succ = (0 : Fin ((L - 1) + 1)) := fun ⟨t, ht⟩ =>
                Fin.succ_ne_zero t ht
              simp only [Function.Embedding.refl_apply]
              rw [ite_eq_right hno, Fin.cons_zero]
              have hv : (eFan i₀ 0 : ℕ) = l := by
                rw [heFan_apply, dite_eq_left (by simp : (0 : Fin ((L - 1) + 1)).1 = 0)]
              have hcond : (eFan i₀ 0 : ℕ) < m + m * (L - 1) ∧
                (eFan i₀ 0 : ℕ) % m < l + 1 := by
                rw [hv, Nat.mod_eq_of_lt hl]; omega
              rw [ite_eq_left hcond]; congr 1
              exact Fin.ext (by dsimp only [i₀]; rw [hv, Nat.mod_eq_of_lt hl])
            · have hex : ∃ t : Fin (L - 1), t.succ = j.succ := ⟨j, rfl⟩
              simp only [Function.Embedding.refl_apply]
              rw [ite_eq_left hex]
              simp only [Fin.cons_succ, Fin.cons_zero, zeroStr_apply, Bool.false_xor]
              have hv : (eFan i₀ j.succ : ℕ) = m + j.1 * m + l := by
                rw [heFan_apply, dite_eq_right (by simp : (j.succ : ℕ) ≠ 0)]
                simp only [i₀, Fin.val_succ, Nat.add_sub_cancel]
              have hmod : (eFan i₀ j.succ : ℕ) % m = l := by
                rw [hv, show m + j.1 * m + l = (1 + j.1) * m + l by ring,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
              have hlt' : (eFan i₀ j.succ : ℕ) < m + m * (L - 1) := by
                rw [hv]
                have hmulj := Nat.mul_le_mul_left m (show j.1 + 1 ≤ L - 1 by exact j.2)
                rw [mul_add, mul_one, mul_comm m j.1] at hmulj; omega
              have hcond : (eFan i₀ j.succ : ℕ) < m + m * (L - 1) ∧
                  (eFan i₀ j.succ : ℕ) % m < l + 1 := by rw [hmod]; omega
              rw [ite_eq_left hcond]; congr 1; apply Fin.ext; exact hmod.symm
          · rw [glue_of_not (eFan i₀) _ _ (forall_not_of_not_exists hmem)]
            have hne_mod : q.1 < m + m * (L - 1) → q.1 % m ≠ l := fun hq hqm => by
              apply hmem
              by_cases hqm' : q.1 < m
              · refine ⟨0, Fin.ext ?_⟩
                rw [heFan_apply, dite_eq_left (by simp : (0 : Fin ((L - 1) + 1)).1 = 0)]
                dsimp only [i₀]
                rw [Nat.mod_eq_of_lt hqm'] at hqm; exact hqm.symm
              · let c := q.1 / m
                have hc1 : 1 ≤ c := Nat.div_pos (by omega) hm1
                have hc2 : c < (L - 1) + 1 :=
                  Nat.div_lt_of_lt_mul (show q.1 < m * ((L - 1) + 1) by nlinarith)
                refine ⟨⟨c, hc2⟩, Fin.ext ?_⟩
                have hnz : ¬(c = 0) := by omega
                rw [heFan_apply, dite_eq_right hnz]
                dsimp only [i₀]
                have hdm : m * c + q.1 % m = q.1 := Nat.div_add_mod q.1 m
                have hmul : m + (c - 1) * m = m * c := by
                  rw [Nat.sub_mul, one_mul, mul_comm c m]
                  have : m ≤ m * c := Nat.le_mul_of_pos_right m hc1
                  omega
                omega
            dsimp only [y0]
            have hiff : (q.1 < m + m * (L - 1) ∧ q.1 % m < l) ↔
                (q.1 < m + m * (L - 1) ∧ q.1 % m < l + 1) :=
              ⟨fun ⟨a, b⟩ => ⟨a, by omega⟩, fun ⟨a, b⟩ => ⟨a, by have := hne_mod a; omega⟩⟩
            rw [if_congr hiff rfl rfl]
      have h := hstep m le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases h1 : q.1 < m + m * (L - 1)
      · simp [h1, Nat.mod_lt _ hm1]
      · rw [ite_eq_right (fun hc => h1 hc.1), dite_eq_right h1]
        by_cases hL : q = Fin.last (m + aTot)
        · subst hL; simp [initC]
        · simp [initC, initBasis_apply, show ¬(q.1 < m) by omega, hL]

/-- Clean exact simulation of `thresholdGate m k` in $\mathsf{QNC}_{\mathrm{wf}}$ of constant
depth `≤ 79` and polynomial ancilla and gate counts `O(m^3)`. -/
private theorem qncwf_sim_threshold (m k : ℕ) :
    ∃ (a : ℕ) (Sim : LayeredCircuit ((m + 1) + a)),
      Sim.IsOver QNCwfGateSet ∧ Sim.depth ≤ 79 ∧
      a ≤ 200 * (m + 1) ^ 3 + 200 ∧ Sim.gateCount ≤ 1000 * (m + 1) ^ 3 + 1000 ∧
      CleanSimulatesGate (thresholdGate m k) Sim := by
  by_cases hk0 : k = 0
  · subst hk0
    have hc : CleanComputes (a := 0) (LayeredCircuit.ofGate (placedNot (Fin.last (m + 0))))
        (Cslib.threshold m 0) := by
      rw [cleanComputes_iff]; intro x b
      rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedNot_eval_ket,
        Function.update_self, Function.update_idem]
      simp [Cslib.threshold_apply]
    obtain ⟨Sim, hSB, hSd, hSg, hSc⟩ := qncwf_sim_of_clean _
      (LayeredCircuit.isOver_ofGate
        (QNCGateSet_subset_QNCwfGateSet (placedNot_mem_QNCGateSet _))) hc
    exact ⟨0, Sim, hSB, by simp at hSd; omega, by omega, by simp at hSg; omega, hSc⟩
  · by_cases hkm : m < k
    · have hc : CleanComputes (a := 0) (LayeredCircuit.empty (m + 0 + 1))
          (Cslib.threshold m k) := by
        rw [cleanComputes_iff]; intro x b
        have hf : Cslib.threshold m k x = false := by
          rw [Cslib.threshold_apply, decide_eq_false_iff_not]; have := weight_le_length x; omega
        simp [hf, LayeredCircuit.run_eq_eval_ket]
      obtain ⟨Sim, hSB, hSd, hSg, hSc⟩ := qncwf_sim_of_clean _ (LayeredCircuit.isOver_empty _) hc
      exact ⟨0, Sim, hSB, by simp at hSd; omega, by omega, by simp at hSg; omega, hSc⟩
    · have hm1 : 1 ≤ m := by omega
      have hk_le : k ≤ m := by omega
      -- Combine `EX_j` for `j ∈ [k, m]` via fanout + parallel `EX_j` + `qncwf_clean_parity`!
      let L : ℕ := m - k + 1
      have hL1 : 1 ≤ L := by omega
      have hEX_j : ∀ j : Fin L,
          ∃ (aj : ℕ) (Cj : LayeredCircuit (m + aj + 1)),
            Cj.IsOver QNCwfGateSet ∧ Cj.depth ≤ 33 ∧ aj ≤ 10 * (m + 1) ^ 2 + 20 ∧
            Cj.gateCount ≤ 120 * (m + 1) ^ 2 + 120 ∧ CleanComputes Cj (exactWeightFn m (k + j.1)) :=
        fun j => qncwf_clean_ex hm1 (by dsimp only [L] at j; omega)
      choose aJ CJ hCJB hCJd hCJa hCJg hCJc using hEX_j
      let aMax : ℕ := 10 * (m + 1) ^ 2 + 20
      let aTot : ℕ := m * (L - 1) + L * aMax + L
      let N : ℕ := m + aTot + 1
      -- Wire layout:
      -- `0..m-1` = input `x` (copy 0)
      -- `m + (j - 1) * m + i` = copy `j ≥ 1` of `x_i` (`1 ≤ j < L`)
      -- `m + m * (L - 1) + j * aMax + t` = ancillas of `CJ j`
      -- `m + m * (L - 1) + L * aMax + j` = output `o_j` of `CJ j`
      -- `Fin.last (m + aTot)` = target `b`
      let copyPos (j : Fin L) (i : Fin m) : Fin N :=
        if hj0 : j.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
        else ⟨m + (j.1 - 1) * m + i.1, by
          have : j.1 - 1 + 1 ≤ L - 1 := by omega
          dsimp only [N, aTot]; nlinarith [i.2]⟩
      have hcopyPos_lt : ∀ (j : Fin L) (i : Fin m), (copyPos j i : ℕ) < m + m * (L - 1) := by
        intro j i; dsimp only [copyPos]; split_ifs with hj0
        · dsimp only; omega
        · dsimp only
          have h1 := Nat.mul_le_mul_right m (show j.1 - 1 + 1 ≤ L - 1 by omega)
          rw [add_mul, one_mul, mul_comm (L - 1) m] at h1; omega
      let eChild (j : Fin L) : Fin (m + aJ j + 1) ↪ Fin N :=
        ⟨fun s =>
          if h1 : s.1 < m then copyPos j ⟨s.1, h1⟩
          else if h2 : s.1 < m + aJ j then
            ⟨m + m * (L - 1) + j.1 * aMax + (s.1 - m), by
              have hmul := Nat.mul_le_mul_right aMax (show j.1 + 1 ≤ L by exact j.2)
              rw [add_mul, one_mul] at hmul
              have ha := hCJa j; dsimp only [N, aTot, aMax] at *; omega⟩
          else ⟨m + m * (L - 1) + L * aMax + j.1, by dsimp only [N, aTot]; omega⟩,
         fun a b h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          have ha_le : aJ j ≤ aMax := hCJa j
          have hmul := Nat.mul_le_mul_right aMax (show j.1 + 1 ≤ L by exact j.2)
          rw [add_mul, one_mul] at hmul
          by_cases ha1 : a.1 < m
          · rw [dite_eq_left ha1] at hv
            by_cases hb1 : b.1 < m
            · rw [dite_eq_left hb1] at hv
              dsimp only [copyPos] at hv
              split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))
            · rw [dite_eq_right hb1] at hv
              have := hcopyPos_lt j ⟨a.1, ha1⟩
              split_ifs at hv <;> (dsimp only at hv; omega)
          · rw [dite_eq_right ha1] at hv
            by_cases hb1 : b.1 < m
            · rw [dite_eq_left hb1] at hv
              have := hcopyPos_lt j ⟨b.1, hb1⟩
              split_ifs at hv <;> (dsimp only at hv; omega)
            · rw [dite_eq_right hb1] at hv
              by_cases ha2 : a.1 < m + aJ j
              · rw [dite_eq_left ha2] at hv
                by_cases hb2 : b.1 < m + aJ j
                · rw [dite_eq_left hb2] at hv; dsimp only at hv; exact Fin.ext (by omega)
                · rw [dite_eq_right hb2] at hv; dsimp only at hv; omega
              · rw [dite_eq_right ha2] at hv
                by_cases hb2 : b.1 < m + aJ j
                · rw [dite_eq_left hb2] at hv; dsimp only at hv; omega
                · rw [dite_eq_right hb2] at hv; exact Fin.ext (by omega)⟩
      have heChild_apply : ∀ (j : Fin L) (s : Fin (m + aJ j + 1)),
          eChild j s = if h1 : s.1 < m then copyPos j ⟨s.1, h1⟩
            else if h2 : s.1 < m + aJ j then
              ⟨m + m * (L - 1) + j.1 * aMax + (s.1 - m), by
                have hmul := Nat.mul_le_mul_right aMax (show j.1 + 1 ≤ L by exact j.2)
                rw [add_mul, one_mul] at hmul
                have ha := hCJa j; dsimp only [N, aTot, aMax] at *; omega⟩
            else ⟨m + m * (L - 1) + L * aMax + j.1, by dsimp only [N, aTot]; omega⟩ :=
        fun _ _ => rfl
      let eXor : Fin (L + 0 + 1) ↪ Fin N :=
        ⟨fun s =>
          if hs : s.1 < L then ⟨m + m * (L - 1) + L * aMax + s.1, by dsimp only [N, aTot]; omega⟩
          else Fin.last (m + aTot),
         fun a b h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          split_ifs at hv with ha hb hb
          · dsimp only at hv; exact Fin.ext (by omega)
          · simp only [Fin.val_last] at hv; dsimp only [aTot] at hv; omega
          · simp only [Fin.val_last] at hv; dsimp only [aTot] at hv; omega
          · exact Fin.ext (by omega)⟩
      have heXor_apply : ∀ s : Fin (L + 0 + 1),
          eXor s = if hs : s.1 < L then
              ⟨m + m * (L - 1) + L * aMax + s.1, by dsimp only [N, aTot]; omega⟩
            else Fin.last (m + aTot) := fun _ => rfl
      obtain ⟨CFan, hFanB, hFanD, hFanG, hFanEval⟩ :=
        qncwf_parallel_fanout hm1 hL1 (show m * (L - 1) ≤ aTot by dsimp only [aTot]; omega)
      have hChild_disj : ((List.finRange L).map fun j => (CJ j).mapWires (eChild j)).Pairwise
          (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
        rw [List.pairwise_map]
        exact (List.nodup_finRange L).imp fun {j₁ j₂} hj =>
          LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
            have hv := congrArg Fin.val heq
            rw [heChild_apply, heChild_apply] at hv
            have ha1 := hCJa j₁; have ha2 := hCJa j₂
            have hmul1 := Nat.mul_le_mul_right aMax (show j₁.1 + 1 ≤ L by exact j₁.2)
            have hmul2 := Nat.mul_le_mul_right aMax (show j₂.1 + 1 ≤ L by exact j₂.2)
            rw [add_mul, one_mul] at hmul1 hmul2
            by_cases ha1' : a.1 < m
            · rw [dite_eq_left ha1'] at hv
              have hlt1 := hcopyPos_lt j₁ ⟨a.1, ha1'⟩
              by_cases hb1' : b.1 < m
              · rw [dite_eq_left hb1'] at hv
                dsimp only [copyPos] at hv
                split_ifs at hv with h1 h2 h2
                · exact hj (Fin.ext (by omega))
                · dsimp only at hv; omega
                · dsimp only at hv; omega
                · dsimp only at hv
                  have hq := congrArg (· / m)
                    (show m * (j₁.1 - 1) + a.1 = m * (j₂.1 - 1) + b.1 by
                      rw [mul_comm m (j₁.1 - 1), mul_comm m (j₂.1 - 1)]; omega)
                  rw [Nat.mul_add_div hm1, Nat.mul_add_div hm1, Nat.div_eq_of_lt ha1',
                    Nat.div_eq_of_lt hb1'] at hq
                  exact hj (Fin.ext (by omega))
              · rw [dite_eq_right hb1'] at hv
                split_ifs at hv <;> (dsimp only at hv; omega)
            · rw [dite_eq_right ha1'] at hv
              by_cases hb1' : b.1 < m
              · rw [dite_eq_left hb1'] at hv
                have hlt2 := hcopyPos_lt j₂ ⟨b.1, hb1'⟩
                split_ifs at hv <;> (dsimp only at hv; omega)
              · rw [dite_eq_right hb1'] at hv
                split_ifs at hv with ha2' hb2' hb2'
                · dsimp only at hv
                  have haMax_pos : 0 < aMax := by dsimp only [aMax]; omega
                  have hq := congrArg (· / aMax)
                    (show aMax * j₁.1 + (a.1 - m) = aMax * j₂.1 + (b.1 - m) by
                      rw [mul_comm aMax j₁.1, mul_comm aMax j₂.1]; omega)
                  rw [Nat.mul_add_div haMax_pos, Nat.mul_add_div haMax_pos,
                    Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hq
                  exact hj (Fin.ext hq)
                · dsimp only at hv; omega
                · dsimp only at hv; omega
                · dsimp only at hv; exact hj (Fin.ext (by omega))) _ _
      let ParC : LayeredCircuit N :=
        LayeredCircuit.parallel ((List.finRange L).map fun j => (CJ j).mapWires (eChild j))
          hChild_disj
      obtain ⟨CXor0, hXorB, hXorD, hXorG, hXorC⟩ := qncwf_clean_parity L
      let CXor : LayeredCircuit N := CXor0.mapWires eXor
      let P : LayeredCircuit N := CFan.comp ParC
      let Cthr : LayeredCircuit N := (P.comp CXor).comp P.dagger
      have hParB : ParC.IsOver QNCwfGateSet :=
        LayeredCircuit.isOver_parallel _ hChild_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ (hCJB j)
      have hPB : P.IsOver QNCwfGateSet := LayeredCircuit.isOver_comp hFanB hParB
      have hCthrB : Cthr.IsOver QNCwfGateSet :=
        LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp hPB (LayeredCircuit.isOver_mapWires eXor hXorB))
          (LayeredCircuit.isOver_dagger gateSetInvClosed_QNCwf hPB)
      have hCthrClean : CleanComputes Cthr (Cslib.threshold m k) := by
        rw [cleanComputes_iff]
        intro x b
        let initC (c : Bool) : Fin N → Bool :=
          Function.update (initBasis (a := aTot) x) (Fin.last (m + aTot)) c
        let copied (c : Bool) : Fin N → Bool := fun q =>
          if h1 : q.1 < m + m * (L - 1) then x ⟨q.1 % m, Nat.mod_lt _ hm1⟩
          else if q = Fin.last (m + aTot) then c else false
        let evaled (c : Bool) : Fin N → Bool := fun q =>
          if h2 : m + m * (L - 1) + L * aMax ≤ q.1 ∧ q.1 < m + m * (L - 1) + L * aMax + L then
            exactWeightFn m (k + (q.1 - (m + m * (L - 1) + L * aMax))) x
          else copied c q
        have hParC_eval : ∀ c : Bool, ParC.eval (ket (copied c)) = ket (evaled c) := by
          intro c
          dsimp only [ParC]
          rw [LayeredCircuit.eval_parallel]
          have hstep : ∀ (l : ℕ) (hl : l ≤ L),
              (LayeredCircuit.concat (((List.finRange L).take l).map fun j =>
                (CJ j).mapWires (eChild j))).eval (ket (copied c)) =
              ket (fun q : Fin N =>
                if h2 : m + m * (L - 1) + L * aMax ≤ q.1 ∧ q.1 < m + m * (L - 1) + L * aMax + l then
                  exactWeightFn m (k + (q.1 - (m + m * (L - 1) + L * aMax))) x
                else copied c q) := by
            intro l hl
            induction l with
            | zero =>
              simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
                LayeredCircuit.eval_empty]
              congr 1; funext q; simp
            | succ l ihl =>
              have hlt : l < (List.finRange L).length := by simp; omega
              rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
                LayeredCircuit.eval_concat_append, ihl (by omega)]
              simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
                LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
              let j₀ : Fin L := ⟨l, hl⟩
              have hget : (List.finRange L)[l]'hlt = j₀ := by simp [j₀]
              rw [hget]
              let y0 : Fin N → Bool := fun q =>
                if h2 : m + m * (L - 1) + L * aMax ≤ q.1 ∧ q.1 < m + m * (L - 1) + L * aMax + l then
                  exactWeightFn m (k + (q.1 - (m + m * (L - 1) + L * aMax))) x
                else copied c q
              have hcomp : y0 ∘ eChild j₀ =
                  Function.update (initBasis (a := aJ j₀) x) (Fin.last (m + aJ j₀)) false := by
                funext s; rw [Function.comp_apply, heChild_apply]
                by_cases hs1 : s.1 < m
                · have hneL : s ≠ Fin.last (m + aJ j₀) := fun h => by
                    have := congrArg Fin.val h; simp at this; omega
                  rw [dite_eq_left hs1, Function.update_of_ne hneL, initBasis_apply,
                    dite_eq_left hs1]
                  dsimp only [copyPos, j₀]
                  by_cases h0 : l = 0
                  · rw [dite_eq_left h0]
                    have hnot : ¬(m + m * (L - 1) + L * aMax ≤ s.1 ∧
                        s.1 < m + m * (L - 1) + L * aMax + l) := by omega
                    dsimp only [y0]; rw [dite_eq_right hnot]
                    dsimp only [copied]; rw [dite_eq_left (show s.1 < m + m * (L - 1) by omega)]
                    congr 1; exact Fin.ext (Nat.mod_eq_of_lt hs1)
                  · rw [dite_eq_right h0]
                    have hlt' : m + (l - 1) * m + s.1 < m + m * (L - 1) := by
                      have h1 := Nat.mul_le_mul_right m (show l - 1 + 1 ≤ L - 1 by omega)
                      rw [add_mul, one_mul, mul_comm (L - 1) m] at h1; omega
                    have hnot : ¬(m + m * (L - 1) + L * aMax ≤ m + (l - 1) * m + s.1 ∧
                        m + (l - 1) * m + s.1 < m + m * (L - 1) + L * aMax + l) := by omega
                    dsimp only [y0]; rw [dite_eq_right hnot]
                    dsimp only [copied]; rw [dite_eq_left hlt']
                    congr 1; apply Fin.ext; dsimp only
                    rw [show m + (l - 1) * m + s.1 = (1 + (l - 1)) * m + s.1 by ring,
                      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1]
                · rw [dite_eq_right hs1]
                  have ha_le : aJ j₀ ≤ aMax := hCJa j₀
                  by_cases hs2 : s.1 < m + aJ j₀
                  · have hneL : s ≠ Fin.last (m + aJ j₀) := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    rw [dite_eq_left hs2, Function.update_of_ne hneL, initBasis_apply,
                      dite_eq_right hs1]
                    have hlt_a : m + m * (L - 1) + l * aMax + (s.1 - m) <
                        m + m * (L - 1) + L * aMax := by
                      have hmul := Nat.mul_le_mul_right aMax (show l + 1 ≤ L by exact hl)
                      rw [add_mul, one_mul] at hmul; omega
                    have hneN : (⟨m + m * (L - 1) + l * aMax + (s.1 - m),
                        by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (m + aTot) :=
                          fun h => by
                      have := congrArg Fin.val h; simp only [Fin.val_last] at this
                      dsimp only [aTot] at this; omega
                    dsimp only [j₀, y0]
                    rw [dite_eq_right (by omega)]
                    dsimp only [copied]
                    rw [dite_eq_right (by omega), ite_eq_right hneN]
                  · have hsL : s = Fin.last (m + aJ j₀) := Fin.ext (by simp; omega)
                    rw [dite_eq_right hs2, hsL, Function.update_self]
                    have hneN : (⟨m + m * (L - 1) + L * aMax + l,
                        by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (m + aTot) :=
                          fun h => by
                      have := congrArg Fin.val h; simp only [Fin.val_last] at this
                      dsimp only [aTot] at this; omega
                    dsimp only [j₀, y0]
                    rw [dite_eq_right (by omega)]
                    dsimp only [copied]
                    rw [dite_eq_right (by omega), ite_eq_right hneN]
              have hk : ket y0 = embedState (eChild j₀) y0
                  (ket (Function.update (initBasis (a :=
                    aJ j₀) x) (Fin.last (m + aJ j₀)) false)) := by
                rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eChild j₀) y0)]
              change ((CJ j₀).mapWires (eChild j₀)).eval (ket y0) = _
              rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
                (cleanComputes_iff _ _).mp (hCJc j₀) x false, Bool.false_xor, embedState_ket]
              have heL : eChild j₀ (Fin.last (m + aJ j₀)) =
                  ⟨m + m * (L - 1) + L * aMax + l, by dsimp only [N, aTot]; omega⟩ := by
                rw [heChild_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
              congr 1; funext q
              by_cases hq : q = ⟨m + m * (L - 1) + L * aMax + l, by dsimp only [N, aTot]; omega⟩
              · subst hq
                rw [← heL, glue_apply_emb, Function.update_self, heL]
                dsimp only
                rw [dite_eq_left (by omega)]
                congr 1; dsimp only [j₀]; omega
              · by_cases hmem : ∃ s, eChild j₀ s = q
                · obtain ⟨s, rfl⟩ := hmem
                  have hne : s ≠ Fin.last (m + aJ j₀) := fun h => hq (by rw [← heL, h])
                  rw [glue_apply_emb, Function.update_of_ne hne]
                  have hs := congrFun hcomp s
                  simp only [Function.comp_apply, Function.update_of_ne hne] at hs
                  rw [← hs]
                  have hne_val : (eChild j₀ s : ℕ) ≠ m + m * (L - 1) + L * aMax + l := fun h =>
                    hq (Fin.ext h)
                  dsimp only [y0]
                  by_cases h1 : m + m * (L - 1) + L * aMax ≤ (eChild j₀ s : ℕ) ∧
                      (eChild j₀ s : ℕ) < m + m * (L - 1) + L * aMax + l
                  · rw [dite_eq_left h1, dite_eq_left (by omega)]
                  · rw [dite_eq_right h1, dite_eq_right (by omega)]
                · rw [glue_of_not (eChild j₀) _ _ (forall_not_of_not_exists hmem)]
                  have hne_val : q.1 ≠ m + m * (L - 1) + L * aMax + l := fun h => hq (Fin.ext h)
                  dsimp only [y0]
                  by_cases h1 : m + m * (L - 1) + L * aMax ≤ q.1 ∧
                    q.1 < m + m * (L - 1) + L * aMax + l
                  · rw [dite_eq_left h1, dite_eq_left (by omega)]
                  · rw [dite_eq_right h1, dite_eq_right (by omega)]
          have h := hstep L le_rfl
          rw [List.take_of_length_le (by simp)] at h
          exact h
        have hP_eval : ∀ c : Bool, P.eval (ket (initC c)) = ket (evaled c) := fun c => by
          dsimp only [P, initC]; rw [LayeredCircuit.eval_comp, hFanEval x c]
          exact hParC_eval c
        -- XOR of mutually exclusive `EX_{k + j}(x)` (`j : Fin L`) equals `Th_{≥ k}(x)`!
        let exVec : BitString L := fun j => exactWeightFn m (k + j.1) x
        have hpar_thr : Cslib.parity L exVec = Cslib.threshold m k x := by
          by_cases hwx : k ≤ weight x
          · have hlt : weight x - k < L := by have := weight_le_length x; dsimp only [L]; omega
            let j₀ : Fin L := ⟨weight x - k, hlt⟩
            have hj₀_t : exVec j₀ = true :=
              exactWeightFn_eq_true_iff.mpr (by dsimp [j₀]; omega)
            have hj₀_f : ∀ j : Fin L, j ≠ j₀ → exVec j = false := fun j hne => by
              rw [Bool.eq_false_iff]; intro h
              have := exactWeightFn_eq_true_iff.mp h
              exact hne (Fin.ext (by dsimp [j₀]; omega))
            have hpar1 : Cslib.parity L exVec = true := by
              rw [Cslib.parity]
              have hun : (Finset.univ : Finset (Fin L)) = insert j₀ (Finset.univ.erase j₀) :=
                (Finset.insert_erase (Finset.mem_univ j₀)).symm
              rw [hun, Cslib.parityOn_insert (Finset.notMem_erase j₀ _), hj₀_t]
              have hrest : ∀ S : Finset (Fin L), j₀ ∉ S → Cslib.parityOn S exVec = false := by
                intro S hS; induction S using Finset.induction with
                | empty => exact Cslib.parityOn_empty _
                | @insert a S ha ih =>
                  have hne : a ≠ j₀ := fun h => hS (h ▸ Finset.mem_insert_self _ _)
                  rw [Cslib.parityOn_insert ha, hj₀_f a hne,
                    ih (fun h => hS (Finset.mem_insert_of_mem h))]; rfl
              rw [hrest _ (Finset.notMem_erase j₀ _)]; rfl
            rw [hpar1, Cslib.threshold_apply, decide_eq_true hwx]
          · have hall_f : ∀ j : Fin L, exVec j = false := fun j => by
              rw [Bool.eq_false_iff]; intro h
              have := exactWeightFn_eq_true_iff.mp h; omega
            have hpar0 : Cslib.parity L exVec = false := by
              rw [Cslib.parity]
              have hgen : ∀ S : Finset (Fin L), Cslib.parityOn S exVec = false := by
                intro S; induction S using Finset.induction with
                | empty => exact Cslib.parityOn_empty _
                | @insert a S ha ih => rw [Cslib.parityOn_insert ha, hall_f a, ih]; rfl
              exact hgen Finset.univ
            rw [hpar0, Cslib.threshold_apply, decide_eq_false hwx]
        have hXor_eval : CXor.eval (ket (evaled b)) =
            ket (evaled (b ^^ Cslib.threshold m k x)) := by
          have hcomp : evaled b ∘ eXor =
              Function.update (initBasis (a := 0) exVec) (Fin.last (L + 0)) b := by
            funext s; rw [Function.comp_apply, heXor_apply]
            by_cases hs : s.1 < L
            · have hneL : s ≠ Fin.last (L + 0) := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              rw [dite_eq_left hs, Function.update_of_ne hneL, initBasis_apply, dite_eq_left hs]
              dsimp only [evaled]; rw [dite_eq_left (by omega)]
              dsimp only [exVec]; congr 1; omega
            · have hsL : s = Fin.last (L + 0) := Fin.ext (by simp; omega)
              rw [dite_eq_right hs, hsL, Function.update_self]
              simp [evaled, copied, show ¬(m + aTot < m + m * (L - 1)) by dsimp only [aTot]; omega,
                show ¬(m + m * (L - 1) + L * aMax ≤ m + aTot ∧
                  m + aTot < m + m * (L - 1) + L * aMax + L) by dsimp only [aTot]; omega]
          have hk : ket (evaled b) = embedState eXor (evaled b)
              (ket (Function.update (initBasis (a := 0) exVec) (Fin.last (L + 0)) b)) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eXor (evaled b))]
          rw [hk]
          dsimp only [CXor]
          rw [LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
            (cleanComputes_iff (n := L) (a := 0) CXor0 (Cslib.parity L)).mp hXorC exVec b,
            hpar_thr, embedState_ket]
          have heL : eXor (Fin.last (L + 0)) = Fin.last (m + aTot) := by
            rw [heXor_apply, dite_eq_right (by simp)]
          congr 1; funext q
          by_cases hq : q = Fin.last (m + aTot)
          · subst hq
            rw [← heL, glue_apply_emb, Function.update_self, heL]
            simp [evaled, copied, show ¬(m + aTot < m + m * (L - 1)) by dsimp only [aTot]; omega,
              show ¬(m + m * (L - 1) + L * aMax ≤ m + aTot ∧
                m + aTot < m + m * (L - 1) + L * aMax + L) by dsimp only [aTot]; omega]
          · by_cases hmem : ∃ s, eXor s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last (L + 0) := fun h => hq (by rw [← heL, h])
              rw [glue_apply_emb, Function.update_of_ne hne]
              have hs := congrFun hcomp s
              simp only [Function.comp_apply, Function.update_of_ne hne] at hs
              rw [← hs]; simp [evaled, copied, hq]
            · rw [glue_of_not eXor _ _ (forall_not_of_not_exists hmem)]
              simp [evaled, copied, hq]
        rw [LayeredCircuit.run_eq_eval_ket]
        dsimp only [Cthr]; rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hP_eval b,
          hXor_eval, ← hP_eval, LayeredCircuit.eval_dagger_eval]
      obtain ⟨Sim, hSB, hSd, hSg, hSc⟩ := qncwf_sim_of_clean Cthr hCthrB hCthrClean
      have hParD : ParC.depth ≤ 33 :=
        LayeredCircuit.depth_parallel_le _ hChild_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          rw [LayeredCircuit.depth_mapWires]; exact hCJd j
      have hParG : ParC.gateCount ≤ L * (120 * (m + 1) ^ 2 + 120) := by
        rw [LayeredCircuit.gateCount_parallel, List.map_map]
        calc ((List.finRange L).map (LayeredCircuit.gateCount ∘ fun j =>
              (CJ j).mapWires (eChild j))).sum
            ≤ ((List.finRange L).map fun _ => 120 * (m + 1) ^ 2 + 120).sum :=
              List.sum_le_sum fun j _ => by
                simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hCJg j
          _ = L * (120 * (m + 1) ^ 2 + 120) := by simp
      have hL_le : L ≤ m + 1 := by dsimp only [L]; omega
      refine ⟨aTot, Sim, hSB, ?_, ?_, ?_, hSc⟩
      · rw [hSd]; simp only [Cthr, P, CXor, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
          LayeredCircuit.depth_mapWires]; omega
      · dsimp only [aTot, aMax]
        have h1 : m * (L - 1) ≤ (m + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h2 : L * (10 * (m + 1) ^ 2 + 20) ≤ (m + 1) * (10 * (m + 1) ^ 2 + 20) :=
          Nat.mul_le_mul_right _ hL_le
        have h3 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h4 : (m + 1) * (10 * (m + 1) ^ 2 + 20) = 10 * (m + 1) ^ 3 + 20 * (m + 1) := by ring
        have h5 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by omega) (m + 1)
        omega
      · rw [hSg]
        simp only [Cthr, P, CXor, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
          LayeredCircuit.gateCount_mapWires]
        have h1 : L * (120 * (m + 1) ^ 2 + 120) ≤ (m + 1) * (120 * (m + 1) ^ 2 + 120) :=
          Nat.mul_le_mul_right _ hL_le
        nlinarith

/-- $\mathsf{EQTC}^0 \subseteq \mathsf{EQNC}^0_{\mathrm{wf}}$ and
$\mathsf{BQTC}^0 \subseteq \mathsf{BQNC}^0_{\mathrm{wf}}$. -/
theorem qtc_subset_qncwf : EQTC0 ⊆ EQNC0_wf ∧ BQTC0 ⊆ BQNC0_wf := by
  let aBd (k : ℕ) : ℕ := 200 * (k + 1) ^ 3 + 200
  let gBd (k : ℕ) : ℕ := 1000 * (k + 1) ^ 3 + 1000
  have ha_poly : PolynomiallyBounded aBd :=
    ((PolynomiallyBounded.const 200).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 3)).add
      (PolynomiallyBounded.const 200)
  have hg_poly : PolynomiallyBounded gBd :=
    ((PolynomiallyBounded.const 1000).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 3)).add
      (PolynomiallyBounded.const 1000)
  have ha_mono : Monotone aBd := fun a b hab => by
    dsimp only [aBd]; exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 3)) 200
  have hg_mono : Monotone gBd := fun a b hab => by
    dsimp only [gBd]; exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (by omega) 3)) 1000
  refine simulate_classes_of_gate_sim 79 aBd gBd ha_poly hg_poly ha_mono hg_mono ?_
  rintro ⟨k, U⟩ hU
  rcases mem_QTCGateSet_iff.mp hU with hQNC | ⟨m, t, heq⟩
  · refine ⟨0, LayeredCircuit.ofGate ⟨k, U, Function.Embedding.refl _⟩,
      LayeredCircuit.isOver_ofGate (QNCGateSet_subset_QNCwfGateSet hQNC), by simp, by simp,
      by simp [gBd], cleanSimulatesGate_self U⟩
  · cases heq
    obtain ⟨a, Sim, hSB, hSd, ha, hSg, hSc⟩ := qncwf_sim_threshold m t
    refine ⟨a, Sim, hSB, hSd, ?_, ?_, hSc⟩
    · dsimp only [aBd]; have : (m + 1) ^ 3 ≤ (m + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    · dsimp only [gBd]; have : (m + 1) ^ 3 ≤ (m + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega

/-! ### Headline Corollaries (`cor:exact_qtc0` and `cor:qtc0_exact_intro`) -/

/-- **Corollary `cor:exact_qtc0`** (`arXiv:2601.03243`, §3):
there exists a constant-depth polynomial-size $\mathsf{QTC}$ circuit which exactly prepares a
nekomata, and consequently $\mathsf{BQTC}^0 = \mathsf{BQNC}^0_{\mathrm{wf}}$ and
$\mathsf{EQTC}^0 = \mathsf{EQNC}^0_{\mathrm{wf}}$. -/
theorem cor_exact_qtc0 :
    (∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (m : ℕ) (U : LayeredCircuit (n + m)),
        U.IsOver QTCGateSet ∧ U.depth ≤ d ∧ U.size ≤ s n ∧
        IsNekomata n m (U.run (zeroStr (n + m)))) ∧
    BQTC0 = BQNC0_wf ∧ EQTC0 = EQNC0_wf := by
  have hBQ_sub : BQNC0_wf ⊆ BQTC0 :=
    (boundedQClass_mono QNCwfGateSet_subset_QACwfGateSet).trans qacwf_subset_qtc.2
  have hEQ_sub : EQNC0_wf ⊆ EQTC0 :=
    (exactQClass_mono QNCwfGateSet_subset_QACwfGateSet).trans qacwf_subset_qtc.1
  exact ⟨exact_qtc_nekomata,
    Set.Subset.antisymm qtc_subset_qncwf.2 hBQ_sub,
    Set.Subset.antisymm qtc_subset_qncwf.1 hEQ_sub⟩

/-- **Corollary `cor:qtc0_exact_intro`** (`arXiv:2601.03243`, §1):
parity can be exactly computed by constant-depth polynomial-size $\mathsf{QTC}$ circuits, and
consequently $\mathsf{EQTC}^0 = \mathsf{EQNC}^0_{\mathrm{wf}} = \mathsf{EQAC}^0_{\mathrm{wf}}$
and $\mathsf{BQTC}^0 = \mathsf{BQNC}^0_{\mathrm{wf}} = \mathsf{BQAC}^0_{\mathrm{wf}}$. -/
theorem cor_qtc0_exact_intro :
    (∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
        C.IsOver QTCGateSet ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ CleanComputes C (Cslib.parity n)) ∧
    EQTC0 = EQNC0_wf ∧ EQTC0 = EQAC0wf ∧ BQTC0 = BQNC0_wf ∧ BQTC0 = BQAC0wf := by
  have hEQ_ac : EQTC0 = EQAC0wf :=
    Set.Subset.antisymm
      (qtc_subset_qncwf.1.trans (exactQClass_mono QNCwfGateSet_subset_QACwfGateSet))
      qacwf_subset_qtc.1
  have hBQ_ac : BQTC0 = BQAC0wf :=
    Set.Subset.antisymm
      (qtc_subset_qncwf.2.trans (boundedQClass_mono QNCwfGateSet_subset_QACwfGateSet))
      qacwf_subset_qtc.2
  exact ⟨qtc_clean_parity, cor_exact_qtc0.2.2, hEQ_ac, cor_exact_qtc0.2.1, hBQ_ac⟩

end Papers.arxiv_2601_03243
