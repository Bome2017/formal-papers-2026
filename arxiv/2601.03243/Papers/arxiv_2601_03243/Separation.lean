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

public import Papers.arxiv_2601_03243.CopyLift
public import Papers.arxiv_2601_03243.TC0FanIn
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Circuit.Boolean.Majority
import CslibFrontier.Computability.Circuit.Boolean.Razborov.MiddleSlice
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathsf{TC}^0 \subseteq \mathsf{BQAC}^0 \circ \mathsf{NC}^0$ and Separation from
$\mathsf{AC}^0[p]$

This module proves Theorems `thm:tc0_in_qac0_copy`, `thm:poly_copies`, `cor:tc_0_copy_in_qac0`,
`thm:intro_sep_thm`, and `thm:qac0_sep` of `arXiv:2601.03243`.

## Main definitions

* `Papers.arxiv_2601_03243.majCopyLang`: explicit copy-lifted majority separation language.

## Main results

* `Papers.arxiv_2601_03243.thm_tc0_in_qac0_copy`: Theorem `thm:tc0_in_qac0_copy`.
* `Papers.arxiv_2601_03243.thm_poly_copies`: Theorem `thm:poly_copies`.
* `Papers.arxiv_2601_03243.cor_tc_0_copy_in_qac0`: Corollary `cor:tc_0_copy_in_qac0`.
* `Papers.arxiv_2601_03243.thm_intro_sep_thm`: Theorem `thm:intro_sep_thm`.
* `Papers.arxiv_2601_03243.thm_qac0_sep`: Theorem `thm:qac0_sep`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset


private lemma repeatCopies_eval (m : ℕ) {n : ℕ} (x : BitString n) (q : Fin (m * n)) :
    repeatCopies m x q = x (finProdFinEquiv.symm q).2 := by
  let r : Fin m := (finProdFinEquiv.symm q).1
  let i : Fin n := (finProdFinEquiv.symm q).2
  have hval : i.1 + n * r.1 = q.1 := by
    simpa [finProdFinEquiv, r, i] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have hq : q = ⟨r.1 * n + i.1, by linarith [q.2]⟩ := Fin.ext (by dsimp only; linarith)
  conv_lhs => rw [hq, repeatCopies_apply]

private lemma formula_fanInAtMost_mono {σ : Signature} {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {φ : Formula σ n} (hφ : φ.FanInAtMost k₁) : φ.FanInAtMost k₂ := by
  induction φ with
  | input _ => trivial
  | gate op args ih => exact ⟨hφ.1.trans h, fun i => ih i (hφ.2 i)⟩

/-- Recursive compilation of a `symSignature` formula of depth `≤ k ≤ d` and fan-in `≤ B_F` into a
copy-input `QAC` circuit with exponentially small error `M * exp(-r₀)^(2^(d - k))`. -/
private theorem compile_sym_formula {d dSym cSym kSym n B_F r₀ : ℕ}
    (hBF : 1 ≤ B_F) (hr₀ : 1 ≤ r₀)
    (hSym : ∀ (m r : ℕ) (f : BitString m → Bool),
      BooleanFunction.IsSymmetric f → 1 ≤ r →
      ∃ (a : ℕ) (C : LayeredCircuit (r * (m + 1) ^ 3 * m + a + 1)),
        C.IsOver QACGateSet ∧ C.depth ≤ dSym ∧
        C.size ≤ cSym * ((m + 1) * (r + 1)) ^ kSym ∧
        (∀ x : BitString m, f x = true → acceptProb C (repeatCopies (r * (m + 1) ^ 3) x) = 1) ∧
        (∀ x : BitString m, f x = false →
          acceptProb C (repeatCopies (r * (m + 1) ^ 3) x) ≤ 4 * Real.exp (-(r : ℝ))))
    {k : ℕ} (hkd : k ≤ d) (φ : Formula symSignature n)
    (hφd : φ.depth ≤ k) (hφf : φ.FanInAtMost B_F) :
    let rG : ℕ := 2 ^ d * r₀
    let Kmax : ℕ := rG * (B_F + 1) ^ 4
    let Sbase : ℕ := cSym * ((B_F + 1) * (rG + 1)) ^ kSym + n + 5
    let M : ℝ := 16 * (Kmax : ℝ) + 16
    ∃ (m a : ℕ) (Q : LayeredCircuit (m * n + a + 1)),
      1 ≤ m ∧ m ≤ Kmax ^ k ∧
      Q.IsOver QACGateSet ∧
      Q.depth ≤ k * dSym + 1 ∧
      Q.gateCount ≤ (Kmax + 1) ^ k * Sbase ∧
      a + 1 ≤ (Kmax + 1) ^ k * Sbase ∧
      ∀ x : BitString n,
        1 - M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ (d - k)) ≤
          measureProb (Q.run (initBasis (repeatCopies m x)))
            (lastQubitEvent (m * n) a (φ.eval symInterpretation x)) := by
  intro rG Kmax Sbase M
  have hrG_pos : 1 ≤ rG := Nat.mul_pos (Nat.two_pow_pos d) hr₀
  have hKmax_pos : 1 ≤ Kmax := Nat.mul_pos hrG_pos (Nat.pow_pos (Nat.succ_pos B_F))
  induction k generalizing φ with
  | zero =>
    cases φ with
    | input i =>
      have hne : (⟨i.1, by omega⟩ : Fin (1 * n + 0 + 1)) ≠ Fin.last (1 * n + 0) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      let Q : LayeredCircuit (1 * n + 0 + 1) :=
        LayeredCircuit.ofGate (placedCNOT ⟨i.1, by omega⟩ (Fin.last (1 * n + 0)) hne)
      refine ⟨1, 0, Q, le_rfl, by simp,
        LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ hne),
        by simp [Q], by simp [Q, Sbase], by dsimp only [Sbase]; simp, fun x => ?_⟩
      rw [LayeredCircuit.run_eq_eval_ket]; dsimp only [Q]
      rw [LayeredCircuit.eval_ofGate, placedCNOT_eval_ket, measureProb_ket, ite_eq_left]
      · have hnn : 0 ≤ M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ d) := by dsimp only [M]; positivity
        simp only [Nat.sub_zero]; linarith
      · rw [mem_lastQubitEvent_iff]
        simp only [Function.update_self, initBasis_apply,
          show ¬((Fin.last (1 * n + 0) : ℕ) < 1 * n) by simp,
          ↓reduceDIte, Bool.false_xor, Formula.eval]
        have hi : (⟨i.1, by omega⟩ : Fin (1 * n + 0 + 1)).1 < 1 * n := by dsimp; omega
        rw [dite_eq_left hi]
        have hrep : repeatCopies 1 x ⟨i.1, by omega⟩ = x i := by
          simpa using repeatCopies_apply (m := 1) x 0 i (by simp [i.2])
        exact hrep
    | gate op args =>
      simp [Formula.depth] at hφd
  | succ k ih =>
    cases φ with
    | input i =>
      have hne : (⟨i.1, by omega⟩ : Fin (1 * n + 0 + 1)) ≠ Fin.last (1 * n + 0) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      let Q : LayeredCircuit (1 * n + 0 + 1) :=
        LayeredCircuit.ofGate (placedCNOT ⟨i.1, by omega⟩ (Fin.last (1 * n + 0)) hne)
      refine ⟨1, 0, Q, le_rfl, Nat.one_le_pow _ _ hKmax_pos,
        LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ hne),
        by simp [Q], ?_, ?_, fun x => ?_⟩
      · have h1 : 1 ≤ (Kmax + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ Sbase := by dsimp only [Sbase]; omega
        simp only [Q, LayeredCircuit.gateCount_ofGate]; nlinarith
      · have h1 : 1 ≤ (Kmax + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 1 ≤ Sbase := by dsimp only [Sbase]; omega
        nlinarith
      · rw [LayeredCircuit.run_eq_eval_ket]; dsimp only [Q]
        rw [LayeredCircuit.eval_ofGate, placedCNOT_eval_ket, measureProb_ket, ite_eq_left]
        · have hnn : 0 ≤ M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ (d - (k + 1))) := by
            dsimp only [M]; positivity
          linarith
        · rw [mem_lastQubitEvent_iff]
          simp only [Function.update_self, initBasis_apply,
            show ¬((Fin.last (1 * n + 0) : ℕ) < 1 * n) by simp, ↓reduceDIte, Bool.false_xor,
            Formula.eval]
          have hi : (⟨i.1, by omega⟩ : Fin (1 * n + 0 + 1)).1 < 1 * n := by dsimp; omega
          rw [dite_eq_left hi]
          simpa using repeatCopies_apply (m := 1) x 0 i (by simp [i.2])
    | gate op args =>
      rcases Nat.eq_zero_or_pos op.arity with har0 | har_pos
      · let b0 : Bool := op.table ⟨0, by omega⟩
        let Q : LayeredCircuit (1 * n + 0 + 1) :=
          if b0 then LayeredCircuit.ofGate (placedNot (Fin.last (1 * n + 0)))
          else LayeredCircuit.empty (1 * n + 0 + 1)
        refine ⟨1, 0, Q, le_rfl, Nat.one_le_pow _ _ hKmax_pos, ?_, ?_, ?_, ?_, fun x => ?_⟩
        · dsimp only [Q]; split_ifs
          · exact LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _)
          · exact LayeredCircuit.isOver_empty QACGateSet
        · dsimp only [Q]; split_ifs <;> simp
        · have h1 : 1 ≤ (Kmax + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ Sbase := by dsimp only [Sbase]; omega
          dsimp only [Q]; split_ifs
          · simp only [LayeredCircuit.gateCount_ofGate]; nlinarith
          · simp only [LayeredCircuit.gateCount_empty]; omega
        · have h1 : 1 ≤ (Kmax + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 ≤ Sbase := by dsimp only [Sbase]; omega
          nlinarith
        · have hev : (Formula.gate op args).eval symInterpretation x = b0 := by
            simp only [Formula.eval, symInterpretation_apply, b0]
            congr 1; apply Fin.ext
            have hle := weight_le_length (fun j : Fin op.arity => (args j).eval symInterpretation x)
            omega
          rw [hev]
          have hnn : 0 ≤ M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ (d - (k + 1))) := by
            dsimp only [M]; positivity
          dsimp only [Q]
          cases hb0 : b0 with
          | true =>
            simp only [↓reduceIte, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate,
              placedNot_eval_ket, measureProb_ket]
            rw [ite_eq_left (by simp)]; linarith
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, LayeredCircuit.run_eq_eval_ket,
              LayeredCircuit.eval_empty, measureProb_ket]
            rw [ite_eq_left (by simp)]; linarith
      have har_le : op.arity ≤ B_F := hφf.1
      have harg_d : ∀ i : Fin op.arity, (args i).depth ≤ k := fun i => by
        rw [Formula.depth_gate] at hφd
        have := Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)
        omega
      have harg_f : ∀ i : Fin op.arity, (args i).FanInAtMost B_F := fun i => hφf.2 i
      have hchild : ∀ i : Fin op.arity,
          ∃ (mᵢ aᵢ : ℕ) (Qᵢ : LayeredCircuit (mᵢ * n + aᵢ + 1)),
            1 ≤ mᵢ ∧ mᵢ ≤ Kmax ^ k ∧
            Qᵢ.IsOver QACGateSet ∧ Qᵢ.depth ≤ k * dSym + 1 ∧
            Qᵢ.gateCount ≤ (Kmax + 1) ^ k * Sbase ∧ aᵢ + 1 ≤ (Kmax + 1) ^ k * Sbase ∧
            ∀ x : BitString n,
              1 - M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ (d - k)) ≤
                measureProb (Qᵢ.run (initBasis (repeatCopies mᵢ x)))
                  (lastQubitEvent (mᵢ * n) aᵢ ((args i).eval symInterpretation x)) :=
        fun i => ih (by omega) (args i) (harg_d i) (harg_f i)
      choose mC aC QC hmC_pos hmC_le hQCB hQCd hQCg hQCa hQCprob using hchild
      have hop_sym : BooleanFunction.IsSymmetric (symInterpretation op) := fun u v huv => by
        simp only [symInterpretation_apply]; congr 1; exact Fin.ext huv
      obtain ⟨aOp, Qop, hQopB, hQopD, hQopS, hQopComp, hQopSound⟩ :=
        hSym op.arity rG (symInterpretation op) hop_sym hrG_pos
      let tOp : ℕ := rG * (op.arity + 1) ^ 3
      let K : ℕ := tOp * op.arity
      let childIdx (p : Fin K) : Fin op.arity := (finProdFinEquiv.symm p).2
      have hK_le : K ≤ Kmax := by
        dsimp only [K, tOp, Kmax]
        have h1 : (op.arity + 1) ^ 3 * op.arity ≤ (B_F + 1) ^ 4 := by
          have ha1 : (op.arity + 1) ^ 3 ≤ (B_F + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have ha2 : op.arity ≤ B_F + 1 := by omega
          calc (op.arity + 1) ^ 3 * op.arity
              ≤ (B_F + 1) ^ 3 * (B_F + 1) := Nat.mul_le_mul ha1 ha2
            _ = (B_F + 1) ^ 4 := by ring
        rw [mul_assoc]; exact Nat.mul_le_mul_left rG h1
      have hK_pos : 1 ≤ K := Nat.mul_pos (Nat.mul_pos hrG_pos (pow_pos (by omega) 3)) har_pos
      obtain ⟨Ctop, hTopB, hTopD, hTopG, hTopProb, _⟩ :=
        compose_disjoint_children (K := K) (aQ := aOp)
          (fun p => mC (childIdx p) * n) (fun p => aC (childIdx p))
          (fun p => QC (childIdx p)) (fun p => hQCB (childIdx p)) Qop hQopB
      let mTot : ℕ := ∑ p : Fin K, mC (childIdx p)
      have hinTot_eq : (∑ p : Fin K, mC (childIdx p) * n) = mTot * n := by
        dsimp only [mTot]; rw [Finset.sum_mul]
      let aTot := (∑ p : Fin K, (aC (childIdx p) + 1)) + aOp
      have hNeq : (∑ p : Fin K, mC (childIdx p) * n) + aTot + 1 = mTot * n + aTot + 1 := by omega
      let eCast : Fin ((∑ p : Fin K, mC (childIdx p) * n) + aTot + 1) ↪
          Fin (mTot * n + aTot + 1) := (finCongr hNeq).toEmbedding
      let Qfin : LayeredCircuit (mTot * n + aTot + 1) := Ctop.mapWires eCast
      have hmTot_pos : 1 ≤ mTot := by
        dsimp only [mTot]
        have hp0 : (⟨0, hK_pos⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
        exact le_trans (hmC_pos (childIdx ⟨0, hK_pos⟩))
          (Finset.single_le_sum (f := fun p => mC (childIdx p)) (fun _ _ => Nat.zero_le _) hp0)
      have hmTot_le : mTot ≤ Kmax ^ (k + 1) := by
        dsimp only [mTot]
        calc ∑ p : Fin K, mC (childIdx p)
            ≤ ∑ _p : Fin K, Kmax ^ k := Finset.sum_le_sum fun p _ => hmC_le (childIdx p)
          _ = K * Kmax ^ k := by simp
          _ ≤ Kmax * Kmax ^ k := Nat.mul_le_mul_right _ hK_le
          _ = Kmax ^ (k + 1) := by rw [pow_succ']
      have hQopS_le : Qop.size ≤ Sbase := by
        have h1 : cSym * ((op.arity + 1) * (rG + 1)) ^ kSym ≤
            cSym * ((B_F + 1) * (rG + 1)) ^ kSym :=
          Nat.mul_le_mul_left cSym (Nat.pow_le_pow_left
            (Nat.mul_le_mul_right (rG + 1) (by omega)) kSym)
        dsimp only [Sbase]; omega
      have hQopG : Qop.gateCount ≤ Sbase :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hQopS_le
      have hQopA1 : aOp + 1 ≤ Sbase :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hQopS_le
      refine ⟨mTot, aTot, Qfin, hmTot_pos, hmTot_le,
        LayeredCircuit.isOver_mapWires _ hTopB, ?_, ?_, ?_, ?_⟩
      · simp only [Qfin, LayeredCircuit.depth_mapWires]
        have hsup : (Finset.univ.sup fun p : Fin K => (QC (childIdx p)).depth) ≤ k * dSym + 1 :=
          Finset.sup_le fun p _ => hQCd (childIdx p)
        have : (k + 1) * dSym + 1 = k * dSym + 1 + dSym := by ring
        omega
      · simp only [Qfin, LayeredCircuit.gateCount_mapWires, hTopG]
        have hsum : ∑ p : Fin K, (QC (childIdx p)).gateCount ≤ K * ((Kmax + 1) ^ k * Sbase) := by
          calc ∑ p : Fin K, (QC (childIdx p)).gateCount
              ≤ ∑ _p : Fin K, ((Kmax + 1) ^ k * Sbase) :=
                Finset.sum_le_sum fun p _ => hQCg (childIdx p)
            _ = K * ((Kmax + 1) ^ k * Sbase) := by simp
        have h1 : 1 ≤ (Kmax + 1) ^ k := Nat.one_le_pow _ _ (by omega)
        have h2 : K * ((Kmax + 1) ^ k * Sbase) + Sbase ≤ (Kmax + 1) ^ (k + 1) * Sbase := by
          have hmul : (Kmax + 1) ^ (k + 1) * Sbase =
              Kmax * ((Kmax + 1) ^ k * Sbase) + (Kmax + 1) ^ k * Sbase := by rw [pow_succ']; ring
          have ha : K * ((Kmax + 1) ^ k * Sbase) ≤ Kmax * ((Kmax + 1) ^ k * Sbase) :=
            Nat.mul_le_mul_right _ hK_le
          have hb : Sbase ≤ (Kmax + 1) ^ k * Sbase := Nat.le_mul_of_pos_left _ h1
          omega
        omega
      · dsimp only [aTot]
        have hsum : ∑ p : Fin K, (aC (childIdx p) + 1) ≤ K * ((Kmax + 1) ^ k * Sbase) := by
          calc ∑ p : Fin K, (aC (childIdx p) + 1)
              ≤ ∑ _p : Fin K, ((Kmax + 1) ^ k * Sbase) := Finset.sum_le_sum fun p _ => hQCa _
            _ = K * ((Kmax + 1) ^ k * Sbase) := by simp
        have h1 : 1 ≤ (Kmax + 1) ^ k := Nat.one_le_pow _ _ (by omega)
        have h2 : K * ((Kmax + 1) ^ k * Sbase) + Sbase ≤ (Kmax + 1) ^ (k + 1) * Sbase := by
          have hmul : (Kmax + 1) ^ (k + 1) * Sbase =
              Kmax * ((Kmax + 1) ^ k * Sbase) + (Kmax + 1) ^ k * Sbase := by rw [pow_succ']; ring
          have ha : K * ((Kmax + 1) ^ k * Sbase) ≤ Kmax * ((Kmax + 1) ^ k * Sbase) :=
            Nat.mul_le_mul_right _ hK_le
          have hb : Sbase ≤ (Kmax + 1) ^ k * Sbase := Nat.le_mul_of_pos_left _ h1
          omega
        omega
      · intro x
        let xRaw : BitString (∑ p : Fin K, mC (childIdx p) * n) :=
          fun i => repeatCopies mTot x ⟨i.1, by omega⟩
        have hrun_cast : Qfin.run (initBasis (repeatCopies mTot x)) =
            embedState eCast (zeroStr _) (Ctop.run (initBasis xRaw)) := by
          have hk : ket (initBasis (a := aTot) (repeatCopies mTot x)) =
              embedState eCast (zeroStr _) (ket (initBasis xRaw)) := by
            rw [embedState_ket]; congr 1; funext q
            obtain ⟨i, rfl⟩ : ∃ i, eCast i = q := ⟨(finCongr hNeq).symm q, by simp [eCast]⟩
            rw [glue_apply_emb]; simp only [initBasis_apply, eCast, Equiv.coe_toEmbedding,
              finCongr_apply, Fin.val_cast]
            split_ifs with h1 h2
            · rfl
            · omega
            · omega
            · rfl
          rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
            LayeredCircuit.run_eq_eval_ket]
        have hprob_eq : measureProb (Qfin.run (initBasis (repeatCopies mTot x)))
              (lastQubitEvent (mTot * n) aTot ((Formula.gate op args).eval symInterpretation x)) =
            measureProb (Ctop.run (initBasis xRaw))
              (lastQubitEvent (∑ p : Fin K, mC (childIdx p) * n) aTot
                ((Formula.gate op args).eval symInterpretation x)) := by
          rw [hrun_cast, measureProb, measureProb]
          refine Finset.sum_bij (fun z _ => z ∘ eCast)
            (fun z hz => by
              simp only [mem_lastQubitEvent_iff] at hz ⊢
              have heL : eCast (Fin.last ((∑ p : Fin K, mC (childIdx p) * n) + aTot)) =
                  Fin.last (mTot * n + aTot) := Fin.ext (by simp [eCast])
              rw [Function.comp_apply, heL]; exact hz)
            (fun z₁ _ z₂ _ h => funext fun q => by
              have := congrFun h ((finCongr hNeq).symm q); simpa [eCast] using this)
            (fun w hw => ⟨w ∘ (finCongr hNeq).symm, by
                simp only [mem_lastQubitEvent_iff] at hw ⊢
                have heL : (finCongr hNeq).symm (Fin.last (mTot * n + aTot)) =
                    Fin.last ((∑ p : Fin K, mC (childIdx p) * n) + aTot) := Fin.ext (by simp)
                rw [Function.comp_apply, heL]; exact hw,
              funext fun i => by simp [eCast]⟩)
            (fun z _ => by
              have hag : AgreeOff eCast z (zeroStr _) := fun q hq =>
                absurd (by simp [eCast]) (hq ((finCongr hNeq).symm q))
              simp [embedState_apply, hag])
        rw [hprob_eq]
        let argVals : BitString op.arity := fun i => (args i).eval symInterpretation x
        let y : BitString K := repeatCopies tOp argVals
        let εC : Fin K → ℝ := fun _ => M * (Real.exp (-(r₀ : ℝ))) ^ (2 ^ (d - k))
        let εQ : ℝ := 4 * Real.exp (-(rG : ℝ))
        have hCprob : ∀ p : Fin K,
            1 - εC p ≤ measureProb
              ((QC (childIdx p)).run (initBasis fun i : Fin (mC (childIdx p) * n) =>
                xRaw ⟨prefixSum (fun q => mC (childIdx q) * n) p.1 + i.1, by
                  have h1 := prefixSum_mono (fun q => mC (childIdx q) * n) (show p.1 + 1 ≤
                    K from p.2)
                  rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
              (lastQubitEvent (mC (childIdx p) * n) (aC (childIdx p)) (y p)) := fun p => by
          have hpref : prefixSum (fun q => mC (childIdx q) * n) p.1 =
              prefixSum (fun q => mC (childIdx q)) p.1 * n := by
            have hgen : ∀ l ≤ K, prefixSum (fun q => mC (childIdx q) * n) l =
                prefixSum (fun q => mC (childIdx q)) l * n := fun l hl => by
              induction l with
              | zero => simp [prefixSum_zero]
              | succ l ih =>
                rw [prefixSum_succ (fun q => mC (childIdx q) * n) ⟨l, by omega⟩,
                  prefixSum_succ (fun q => mC (childIdx q)) ⟨l, by omega⟩, ih (by omega), add_mul]
            exact hgen p.1 p.2.le
          have hblk : (fun i : Fin (mC (childIdx p) * n) =>
                xRaw ⟨prefixSum (fun q => mC (childIdx q) * n) p.1 + i.1, by
                  have h1 := prefixSum_mono (fun q => mC (childIdx q) * n) (show p.1 + 1 ≤
                    K from p.2)
                  rw [prefixSum_succ, prefixSum_full] at h1; omega⟩) =
              repeatCopies (mC (childIdx p)) x := funext fun i => by
            dsimp only [xRaw]
            have hbound : prefixSum (fun q => mC (childIdx q) * n) p.1 + mC (childIdx p) * n ≤
                mTot * n := by
              have h2 := prefixSum_mono (fun q => mC (childIdx q) * n) (show p.1 + 1 ≤ K from p.2)
              rw [prefixSum_succ, prefixSum_full, hinTot_eq] at h2; exact h2
            have h1 : (⟨prefixSum (fun q => mC (childIdx q) * n) p.1 + i.1, by omega⟩ :
                  Fin (mTot * n)) =
                ⟨prefixSum (fun q => mC (childIdx q)) p.1 * n + i.1, by
                  rw [← hpref]; omega⟩ :=
              Fin.ext (by dsimp; rw [hpref])
            rw [h1, repeatCopies_block]
          have hy : y p = (args (childIdx p)).eval symInterpretation x := by
            dsimp only [y, argVals, childIdx]; rw [repeatCopies_eval]
          rw [hblk, hy]
          exact hQCprob (childIdx p) x
        have hQprob : 1 - εQ ≤ measureProb (Qop.run (initBasis y))
            (lastQubitEvent K aOp ((Formula.gate op args).eval symInterpretation x)) := by
          change 1 - εQ ≤ measureProb (Qop.run (initBasis (repeatCopies tOp argVals)))
            (lastQubitEvent K aOp (symInterpretation op argVals))
          cases hval : symInterpretation op argVals with
          | true =>
            have hc := hQopComp argVals hval
            rw [acceptProb_eq_measureProb] at hc
            have hεQ : 0 ≤ εQ := by dsimp only [εQ]; positivity
            linarith
          | false =>
            rw [rejectProb_eq_one_sub_acceptProb]
            linarith [hQopSound argVals hval]
        have hmain := hTopProb xRaw y ((Formula.gate op args).eval symInterpretation x) εC εQ
          (fun _ => by dsimp only [εC, M]; positivity) (by dsimp only [εQ]; positivity)
          hCprob hQprob
        -- Bound `4 * √(∑ εC + εQ) ≤ M * δ₀ ^ (2 ^ (d - (k + 1)))`!
        let δ₀ : ℝ := Real.exp (-(r₀ : ℝ))
        have hδ₀_nn : 0 ≤ δ₀ := (Real.exp_pos _).le
        have hδ₀_le1 : δ₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) r₀])
        have hpow_le : Real.exp (-(rG : ℝ)) ≤ δ₀ ^ (2 ^ (d - k)) := by
          have hrG_eq : Real.exp (-(rG : ℝ)) = δ₀ ^ (2 ^ d) := by
            dsimp only [δ₀, rG]
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [hrG_eq]
          exact pow_le_pow_of_le_one hδ₀_nn hδ₀_le1
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hhalf : δ₀ ^ (2 ^ (d - k)) = (δ₀ ^ (2 ^ (d - (k + 1)))) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
          congr 2; omega
        have hsum_le : (∑ p : Fin K, εC p) + εQ ≤
            ((Kmax : ℝ) * M + 4) * (δ₀ ^ (2 ^ (d - (k + 1)))) ^ 2 := by
          have hS1 : ∑ p : Fin K, εC p = (K : ℝ) * M * δ₀ ^ (2 ^ (d - k)) := by
            dsimp only [εC, δ₀]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
          have hKle : (K : ℝ) ≤ Kmax := by exact_mod_cast hK_le
          have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
          rw [hS1, ← hhalf]
          dsimp only [εQ]
          have h1 : (K : ℝ) * M * δ₀ ^ (2 ^ (d - k)) ≤ (Kmax : ℝ) * M * δ₀ ^ (2 ^ (d - k)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hM_nn) (pow_nonneg hδ₀_nn _)
          linarith
        have h4sqrt : 4 * Real.sqrt ((∑ p : Fin K, εC p) + εQ) ≤
            M * δ₀ ^ (2 ^ (d - (k + 1))) := by
          have h1 : Real.sqrt ((∑ p : Fin K, εC p) + εQ) ≤
              Real.sqrt (((Kmax : ℝ) * M + 4) * (δ₀ ^ (2 ^ (d - (k + 1)))) ^ 2) :=
            Real.sqrt_le_sqrt hsum_le
          rw [Real.sqrt_mul (by dsimp only [M]; positivity),
            Real.sqrt_sq (pow_nonneg hδ₀_nn _)] at h1
          have h2 : 4 * Real.sqrt ((Kmax : ℝ) * M + 4) ≤ M := by
            have hM16 : (16 : ℝ) ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) Kmax]
            have hsq : (4 * Real.sqrt ((Kmax : ℝ) * M + 4)) ^ 2 ≤ M ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by dsimp only [M]; positivity)]
              dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) Kmax]
            nlinarith [Real.sqrt_nonneg ((Kmax : ℝ) * M + 4)]
          calc 4 * Real.sqrt ((∑ p : Fin K, εC p) + εQ)
              ≤ 4 * (Real.sqrt ((Kmax : ℝ) * M + 4) * δ₀ ^ (2 ^ (d - (k + 1)))) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ = (4 * Real.sqrt ((Kmax : ℝ) * M + 4)) * δ₀ ^ (2 ^ (d - (k + 1))) := by ring
            _ ≤ M * δ₀ ^ (2 ^ (d - (k + 1))) :=
                mul_le_mul_of_nonneg_right h2 (pow_nonneg hδ₀_nn _)
        linarith

/-- **Theorem `thm:tc0_in_qac0_copy`** (`arXiv:2601.03243`, §4.2):
any language decided by constant-depth, polynomial-size, polynomial-fan-in circuits of symmetric
gates can be decided by a constant-depth polynomial-size `QAC` circuit given polynomially many
identical copies of the input, with error at most `exp (-p n)` for any polynomially bounded `p`. -/
theorem thm_tc0_in_qac0_copy {L : Language Bool}
    (d : ℕ) (s F : ℕ → ℕ) (hF : PolynomiallyBounded F)
    (hC : ∀ n, ∃ C : Circuits.Circuit symSignature n 1,
      C.Computes symInterpretation (Circuits.single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.FanInAtMost (F n))
    (p : ℕ → ℕ) (hp : PolynomiallyBounded p) :
    ∃ (dQ : ℕ) (m sQ : ℕ → ℕ),
      PolynomiallyBounded m ∧ PolynomiallyBounded sQ ∧
      ∀ n, 1 ≤ m n ∧
        ∃ (a : ℕ) (Q : LayeredCircuit (m n * n + a + 1)),
          Q.IsOver QACGateSet ∧ Q.depth ≤ dQ ∧ Q.size ≤ sQ n ∧
          ∀ x : BitString n,
            1 - Real.exp (-(p n : ℝ)) ≤
              measureProb (Q.run (initBasis (repeatCopies (m n) x)))
                (lastQubitEvent (m n * n) a (L.slice n x)) := by
  obtain ⟨dSym, sSym, _, ⟨cSym, kSym, hsSym_bd⟩, hSym_raw⟩ := thm_qac0_copy_sym
  have hSym : ∀ (m r : ℕ) (f : BitString m → Bool),
      BooleanFunction.IsSymmetric f → 1 ≤ r →
      ∃ (a : ℕ) (C : LayeredCircuit (r * (m + 1) ^ 3 * m + a + 1)),
        C.IsOver QACGateSet ∧ C.depth ≤ dSym ∧
        C.size ≤ cSym * ((m + 1) * (r + 1)) ^ kSym ∧
        (∀ x : BitString m, f x = true → acceptProb C (repeatCopies (r * (m + 1) ^ 3) x) = 1) ∧
        (∀ x : BitString m, f x = false →
          acceptProb C (repeatCopies (r * (m + 1) ^ 3) x) ≤ 4 * Real.exp (-(r : ℝ))) := by
    intro m r f hsym hr
    obtain ⟨a, C, hB, hD, hS, hComp, hSnd⟩ := hSym_raw m r f hsym hr
    exact ⟨a, C, hB, hD, hS.trans (hsSym_bd m r), hComp, hSnd⟩
  let BF (n : ℕ) : ℕ := max (F n) 1
  let r₀ (n : ℕ) : ℕ := 2 * (p n + d + 4 * (Nat.log 2 (BF n + 1) + 1) + 12)
  let rG (n : ℕ) : ℕ := 2 ^ d * r₀ n
  let Kmax (n : ℕ) : ℕ := rG n * (BF n + 1) ^ 4
  let Sbase (n : ℕ) : ℕ := cSym * ((BF n + 1) * (rG n + 1)) ^ kSym + n + 5
  have hBF_poly : PolynomiallyBounded BF := by
    refine PolynomiallyBounded.mono (hF.add (PolynomiallyBounded.const 1))
      (Filter.Eventually.of_forall fun n => ?_)
    dsimp only [BF]; omega
  have hr₀_poly : PolynomiallyBounded r₀ := by
    refine PolynomiallyBounded.mono
      ((PolynomiallyBounded.const 2).mul
        (((hp.add (PolynomiallyBounded.const d)).add
          ((PolynomiallyBounded.const 4).mul
            ((hBF_poly.add (PolynomiallyBounded.const 1)).add (PolynomiallyBounded.const 1)))).add
          (PolynomiallyBounded.const 12))) (Filter.Eventually.of_forall fun n => ?_)
    have hlog := Nat.log_le_self 2 (BF n + 1)
    dsimp only [r₀]; omega
  have hrG_poly : PolynomiallyBounded rG := (PolynomiallyBounded.const (2 ^ d)).mul hr₀_poly
  have hKmax_poly : PolynomiallyBounded Kmax :=
    hrG_poly.mul ((hBF_poly.add (PolynomiallyBounded.const 1)).pow 4)
  have hSbase_poly : PolynomiallyBounded Sbase :=
    (((PolynomiallyBounded.const cSym).mul
      (((hBF_poly.add (PolynomiallyBounded.const 1)).mul
        (hrG_poly.add (PolynomiallyBounded.const 1))).pow kSym)).add
      PolynomiallyBounded.id).add (PolynomiallyBounded.const 5)
  have hBuild : ∀ n : ℕ,
      ∃ (m a : ℕ) (Q : LayeredCircuit (m * n + a + 1)),
        1 ≤ m ∧ m ≤ Kmax n ^ d ∧
        Q.IsOver QACGateSet ∧ Q.depth ≤ d * dSym + 1 ∧
        Q.size ≤ 2 * (Kmax n + 1) ^ d * Sbase n + Kmax n ^ d * n + 1 ∧
        ∀ x : BitString n,
          1 - Real.exp (-(p n : ℝ)) ≤
            measureProb (Q.run (initBasis (repeatCopies m x)))
              (lastQubitEvent (m * n) a (L.slice n x)) := by
    intro n
    obtain ⟨C, hComp, hCd, _, hCf⟩ := hC n
    let φ := C.toFormula 0
    have hφd : φ.depth ≤ d := (C.depth_toFormula_le 0).trans hCd
    have hφf : φ.FanInAtMost (BF n) :=
      formula_fanInAtMost_mono (le_max_left _ _) (C.fanInAtMost_toFormula 0 hCf)
    have hr₀_pos : 1 ≤ r₀ n := by dsimp only [r₀]; omega
    obtain ⟨m, a, Q, hm_pos, hm_le, hQB, hQd, hQg, hQa, hQprob⟩ :=
      compile_sym_formula (d := d) (le_max_right (F n) 1) hr₀_pos hSym le_rfl φ hφd hφf
    refine ⟨m, a, Q, hm_pos, hm_le, hQB, hQd, ?_, fun x => ?_⟩
    · rw [LayeredCircuit.size_eq_gateCount_add]
      have h1 : m * n ≤ Kmax n ^ d * n := Nat.mul_le_mul_right n hm_le
      have h2 : 2 * (Kmax n + 1) ^ d * Sbase n =
          (Kmax n + 1) ^ d * Sbase n + (Kmax n + 1) ^ d * Sbase n := by ring
      dsimp only [Kmax, Sbase, rG, BF] at h1 h2 ⊢
      omega
    · have hev : φ.eval symInterpretation x = L.slice n x := by
        dsimp only [φ]; rw [Circuit.eval_toFormula]; exact congrFun (hComp x) 0
      rw [← hev]
      have hpr := hQprob x
      simp only [Nat.sub_self, pow_zero, pow_one] at hpr
      -- Show `(16 * Kmax n + 16) * exp (-r₀ n) ≤ exp (-p n)`.
      have herr : (16 * (Kmax n : ℝ) + 16) * Real.exp (-(r₀ n : ℝ)) ≤ Real.exp (-(p n : ℝ)) := by
        have hr₀_half : (r₀ n : ℝ) * Real.exp (-((r₀ n : ℝ) / 2)) ≤ 2 := by
          have h1 : 1 + (r₀ n : ℝ) / 2 ≤ Real.exp ((r₀ n : ℝ) / 2) :=
            by linarith [Real.add_one_le_exp ((r₀ n : ℝ) / 2)]
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith
        have hM_le : 16 * (Kmax n : ℝ) + 16 ≤
            (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 5) * (r₀ n : ℝ) := by
          have hBF_pow : BF n + 1 < 2 ^ (Nat.log 2 (BF n + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) (BF n + 1)
          have h4 : (BF n + 1) ^ 4 ≤ (2 ^ (Nat.log 2 (BF n + 1) + 1)) ^ 4 :=
            Nat.pow_le_pow_left hBF_pow.le 4
          rw [← pow_mul, mul_comm _ 4] at h4
          have hK_nat : Kmax n + 1 ≤ 2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 1) * r₀ n := by
            dsimp only [Kmax, rG]
            have h1 : 2 ^ d * r₀ n * (BF n + 1) ^ 4 ≤
                2 ^ d * r₀ n * 2 ^ (4 * (Nat.log 2 (BF n + 1) + 1)) :=
              Nat.mul_le_mul_left _ h4
            have h2 : 2 ^ d * r₀ n * 2 ^ (4 * (Nat.log 2 (BF n + 1) + 1)) =
                2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1)) * r₀ n := by rw [pow_add]; ring
            have h3 : 1 ≤ 2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1)) * r₀ n :=
              Nat.mul_pos (Nat.two_pow_pos _) hr₀_pos
            have h4' : 2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 1) * r₀ n =
                2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1)) * r₀ n +
                2 ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1)) * r₀ n := by rw [pow_succ]; ring
            omega
          have hK_real : (Kmax n : ℝ) + 1 ≤
              (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 1) * (r₀ n : ℝ) := by
            exact_mod_cast hK_nat
          have h16 : (16 : ℝ) * (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 1) =
              (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 5) := by
            have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [this, ← pow_add]; congr 1; omega
          nlinarith
        have h2e : ∀ t : ℕ, (2 : ℝ) ^ t ≤ Real.exp (t : ℝ) := fun t => by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) he t
            _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have hsplit : Real.exp (-(r₀ n : ℝ)) =
            Real.exp (-((r₀ n : ℝ) / 2)) * Real.exp (-((r₀ n : ℝ) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have htail : (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 6) *
            Real.exp (-((r₀ n : ℝ) / 2)) ≤ Real.exp (-(p n : ℝ)) := by
          calc (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 6) *
                Real.exp (-((r₀ n : ℝ) / 2))
              ≤ Real.exp ((d + 4 * (Nat.log 2 (BF n + 1) + 1) + 6 : ℕ) : ℝ) *
                Real.exp (-((r₀ n : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right (h2e _) (Real.exp_pos _).le
            _ = Real.exp (((d + 4 * (Nat.log 2 (BF n + 1) + 1) + 6 : ℕ) : ℝ) +
                (-((r₀ n : ℝ) / 2))) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(p n : ℝ)) := by
                apply Real.exp_le_exp.mpr
                dsimp only [r₀]; push_cast; linarith
        calc (16 * (Kmax n : ℝ) + 16) * Real.exp (-(r₀ n : ℝ))
            ≤ ((2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 5) * (r₀ n : ℝ)) *
                (Real.exp (-((r₀ n : ℝ) / 2)) * Real.exp (-((r₀ n : ℝ) / 2))) := by
              rw [hsplit]; exact mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 5) *
                ((r₀ n : ℝ) * Real.exp (-((r₀ n : ℝ) / 2))) * Real.exp (-((r₀ n : ℝ) / 2)) := by
              ring
          _ ≤ (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 5) * 2 *
                Real.exp (-((r₀ n : ℝ) / 2)) := by
              gcongr
          _ = (2 : ℝ) ^ (d + 4 * (Nat.log 2 (BF n + 1) + 1) + 6) *
                Real.exp (-((r₀ n : ℝ) / 2)) := by rw [← pow_succ]
          _ ≤ Real.exp (-(p n : ℝ)) := htail
      linarith
  choose m a Q hm_pos hm_le hQB hQd hQs hQprob using hBuild
  refine ⟨d * dSym + 1, m, fun n => 2 * (Kmax n + 1) ^ d * Sbase n + Kmax n ^ d * n + 1,
    PolynomiallyBounded.mono (hKmax_poly.pow d) (Filter.Eventually.of_forall hm_le),
    ((((PolynomiallyBounded.const 2).mul
      ((hKmax_poly.add (PolynomiallyBounded.const 1)).pow d)).mul hSbase_poly).add
      ((hKmax_poly.pow d).mul PolynomiallyBounded.id)).add (PolynomiallyBounded.const 1),
    fun n => ⟨hm_pos n, a n, Q n, hQB n, hQd n, hQs n, hQprob n⟩⟩

/-- **Theorem `thm:poly_copies`** (`arXiv:2601.03243`, §1):
$\mathsf{TC}^0 \subseteq \mathsf{BQAC}^0 \circ \mathsf{NC}^0$. Every language in
`Cslib.Circuits.Boolean.TC0` is decided by a constant-depth polynomial-size `QAC` circuit applied
to the output of a depth-`0` `NC⁰` copying circuit. -/
theorem thm_poly_copies : TC0 ⊆ BQAC0_comp_NC0 := by
  intro L hL
  obtain ⟨d, s, F, _, hF_poly, hC⟩ := TC0_subset_constDepth_polyFanIn_sym hL
  obtain ⟨dQ, m, sQ, hm_poly, hsQ_poly, hQ⟩ :=
    thm_tc0_in_qac0_copy d s F hF_poly hC (fun _ => 2) (PolynomiallyBounded.const 2)
  rw [mem_BQAC0_comp_NC0_iff]
  refine ⟨0, dQ, fun n => m n * n, fun _ => 0, sQ,
    hm_poly.mul PolynomiallyBounded.id, PolynomiallyBounded.const 0, hsQ_poly, fun n => ?_⟩
  obtain ⟨_, a, Q, hQB, hQd, hQs, hQprob⟩ := hQ n
  let P : Circuits.Circuit Boolean.signature n (m n * n) :=
    Circuits.Circuit.wiring Boolean.signature fun q => (finProdFinEquiv.symm q).2
  refine ⟨P, a, Q, by simp [P], by simp [P], hQB, hQd, hQs, fun x => ?_⟩
  have hPev : P.eval Boolean.interpretation x = repeatCopies (m n) x := by
    funext q; rw [repeatCopies_eval]; simp [P, Circuits.Circuit.eval_wiring]
  rw [hPev]
  have hprob := hQprob x
  have hexp2 : Real.exp (-(2 : ℝ)) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  norm_num at hprob
  linarith

/-- **Corollary `cor:tc_0_copy_in_qac0`** (`arXiv:2601.03243`, §4.2):
for any language decided by constant-depth, polynomial-size, polynomial-fan-in `symSignature`
circuits (in particular any language in $\mathsf{TC}^0$) and any polynomially bounded `p`, there
exists a polynomially bounded copy count `m n ≥ 1` such that `copyLift (L.slice n) (m n)` is
decided by constant-depth polynomial-size `QAC` circuits with error at most `exp (-p n)`. -/
theorem cor_tc_0_copy_in_qac0 {L : Language Bool}
    (d : ℕ) (s F : ℕ → ℕ) (hF : PolynomiallyBounded F)
    (hC : ∀ n, ∃ C : Circuits.Circuit symSignature n 1,
      C.Computes symInterpretation (Circuits.single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n ∧ C.FanInAtMost (F n))
    (p : ℕ → ℕ) (hp : PolynomiallyBounded p) :
    ∃ (dQ : ℕ) (m sQ : ℕ → ℕ),
      PolynomiallyBounded m ∧ PolynomiallyBounded sQ ∧
      ∀ n, 1 ≤ m n ∧
        ∃ (a : ℕ) (C : LayeredCircuit (m n * n + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ dQ ∧ C.size ≤ sQ n ∧
          DecidesWithError C (copyLift (L.slice n) (m n)) (Real.exp (-(p n : ℝ))) := by
  obtain ⟨dQ, m, sQ, hm_poly, hsQ_poly, hQ⟩ := thm_tc0_in_qac0_copy d s F hF hC p hp
  let sTop (n : ℕ) : ℕ := sQ n + n * (2 * m n + 7) + 4
  have hsTop_poly : PolynomiallyBounded sTop :=
    (hsQ_poly.add (PolynomiallyBounded.id.mul
      (((PolynomiallyBounded.const 2).mul hm_poly).add (PolynomiallyBounded.const 7)))).add
      (PolynomiallyBounded.const 4)
  refine ⟨dQ + 8, m, sTop, hm_poly, hsTop_poly, fun n => ?_⟩
  obtain ⟨hm, aQ, Q, hQB, hQd, hQs, hQprob⟩ := hQ n
  obtain ⟨a, C, hCB, hCd, hCa, hCg, hDec⟩ :=
    lem_copy_lift hm (Real.exp_pos _).le Q hQB hQprob
  refine ⟨hm, a, C, hCB, by omega, ?_, hDec⟩
  rw [LayeredCircuit.size_eq_gateCount_add] at hQs ⊢
  dsimp only [sTop]; nlinarith

/-! ### Part 5: Explicit Separation Language and `AC⁰[p]` / `AC⁰` / `ACC⁰` Separations -/

/-- Explicit copy-lifted majority language witnessing `thm:intro_sep_thm` and `thm:qac0_sep`:
at slice lengths `N = 3 * (n + 1)^4 * n`, it equals `copyLift (majority n) (3 * (n + 1)^4)`;
at all other lengths it is empty. -/
def majCopyLang : Language Bool :=
  {w | ∃ n : ℕ, ∃ h : w.length = 3 * (n + 1) ^ 4 * n,
    copyLift (majority n) (3 * (n + 1) ^ 4) (fun i => w[i.1]'(by omega)) = true}

private theorem majCopyLen_strictMono : StrictMono (fun n : ℕ => 3 * (n + 1) ^ 4 * n) := by
  intro a b hab
  have h1 : (a + 1) ^ 4 < (b + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h2 : (a + 1) ^ 4 * a ≤ (b + 1) ^ 4 * a := Nat.mul_le_mul_right a h1.le
  have h3 : (b + 1) ^ 4 * a < (b + 1) ^ 4 * b :=
    Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (Nat.succ_pos b))
  have h4 : (a + 1) ^ 4 * a < (b + 1) ^ 4 * b := lt_of_le_of_lt h2 h3
  dsimp only
  rw [mul_assoc, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h4 (by norm_num)

private theorem majCopyLang_slice_eq (n : ℕ) :
    majCopyLang.slice (3 * (n + 1) ^ 4 * n) = copyLift (majority n) (3 * (n + 1) ^ 4) := by
  funext z
  apply Bool.eq_iff_iff.mpr
  rw [Language.slice_eq_true_iff]
  change (∃ k : ℕ, ∃ h : (List.ofFn z).length = 3 * (k + 1) ^ 4 * k,
      copyLift (majority k) (3 * (k + 1) ^ 4) (fun i => (List.ofFn z)[i.1]'(by omega)) = true) ↔
    copyLift (majority n) (3 * (n + 1) ^ 4) z = true
  constructor
  · rintro ⟨k, hk, hval⟩
    rw [List.length_ofFn] at hk
    have hkn : k = n := majCopyLen_strictMono.injective hk.symm
    subst hkn
    simpa [List.getElem_ofFn] using hval
  · intro hval
    refine ⟨n, by simp, ?_⟩
    simpa [List.getElem_ofFn] using hval

private theorem majCopyLang_slice_ne {N : ℕ} (hN : ∀ n : ℕ, N ≠ 3 * (n + 1) ^ 4 * n) :
    majCopyLang.slice N = fun _ => false := by
  funext z
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [Language.slice_eq_true_iff] at ht
  rcases ht with ⟨n, hn, _⟩
  rw [List.length_ofFn] at hn
  exact hN n hn

/-- Upper bound half of `thm_intro_sep_thm`: `majCopyLang` has constant-depth polynomial-size `QAC`
circuits with completeness `1` and soundness `≤ min (1 / 3) (4 * exp (-N^{1/5}))`. -/
private theorem majCopyLang_qac0_upper :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ N : ℕ, ∃ (a : ℕ) (C : LayeredCircuit (N + a + 1)),
        C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ s N ∧
        HasCompletenessSoundness C (majCopyLang.slice N) 1
          (min (1 / 3) (4 * Real.exp (-((N : ℝ) ^ (1 / 5 : ℝ))))) := by
  obtain ⟨dSym, sSym, _, ⟨cSym, kSym, hsSym_bd⟩, hSym⟩ := thm_qac0_copy_sym
  let sUp (N : ℕ) : ℕ :=
    cSym * ((N + 1) * (3 * (N + 1) + 1)) ^ kSym + N * (6 * (N + 1) ^ 4 + 7) + N + 10
  have hsUp_poly : PolynomiallyBounded sUp := by
    dsimp only [sUp]
    have h1 : PolynomiallyBounded (fun N => (N + 1) * (3 * (N + 1) + 1)) :=
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).mul
        (((PolynomiallyBounded.const 3).mul
          (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).add
          (PolynomiallyBounded.const 1))
    have h2 : PolynomiallyBounded (fun N => N * (6 * (N + 1) ^ 4 + 7)) :=
      PolynomiallyBounded.id.mul
        (((PolynomiallyBounded.const 6).mul
          ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 4)).add
          (PolynomiallyBounded.const 7))
    exact ((((PolynomiallyBounded.const cSym).mul (h1.pow kSym)).add h2).add
      PolynomiallyBounded.id).add (PolynomiallyBounded.const 10)
  refine ⟨dSym + 8, sUp, hsUp_poly, fun N => ?_⟩
  by_cases hex : ∃ n : ℕ, N = 3 * (n + 1) ^ 4 * n
  · obtain ⟨n, rfl⟩ := hex
    have hmaj_sym : BooleanFunction.IsSymmetric (majority n) := fun u v huv => by
      simp only [majority, threshold_apply, huv]
    let r : ℕ := 3 * (n + 1)
    have hr : 1 ≤ r := by dsimp only [r]; omega
    have hm_eq : r * (n + 1) ^ 3 = 3 * (n + 1) ^ 4 := by dsimp only [r]; ring
    obtain ⟨aQ, Q, hQB, hQd, hQs, hQcomp, hQsnd⟩ := hSym n r (majority n) hmaj_sym hr
    have hm_pos : 1 ≤ r * (n + 1) ^ 3 := Nat.mul_pos hr (pow_pos (by omega) 3)
    obtain ⟨a, C0, hCB, hCd, hCa, hCg, hAcc⟩ := lem_copy_lift_exact hm_pos Q hQB
    have hNeq : r * (n + 1) ^ 3 * n + a + 1 = 3 * (n + 1) ^ 4 * n + a + 1 := by rw [hm_eq]
    let eC : Fin (r * (n + 1) ^ 3 * n + a + 1) ↪ Fin (3 * (n + 1) ^ 4 * n + a + 1) :=
      (finCongr hNeq).toEmbedding
    let C : LayeredCircuit (3 * (n + 1) ^ 4 * n + a + 1) := C0.mapWires eC
    have hn_le_N : n ≤ 3 * (n + 1) ^ 4 * n := by
      have : 1 ≤ 3 * (n + 1) ^ 4 := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos n))
      exact Nat.le_mul_of_pos_left n this
    refine ⟨a, C, LayeredCircuit.isOver_mapWires _ hCB, by simp [C]; omega, ?_, ?_⟩
    · have hQs_bd : Q.size ≤ cSym * ((n + 1) * (r + 1)) ^ kSym := hQs.trans (hsSym_bd n r)
      have hmono : cSym * ((n + 1) * (r + 1)) ^ kSym ≤
          cSym * ((3 * (n + 1) ^ 4 * n + 1) * (3 * (3 * (n + 1) ^ 4 * n + 1) + 1)) ^ kSym := by
        refine Nat.mul_le_mul_left cSym (Nat.pow_le_pow_left (Nat.mul_le_mul ?_ ?_) kSym)
        · omega
        · dsimp only [r]; omega
      have hCg' : C0.gateCount ≤ Q.gateCount + n * (2 * (3 * (n + 1) ^ 4) + 6) + 2 := by
        have : n * (2 * (r * (n + 1) ^ 3) + 6) = n * (2 * (3 * (n + 1) ^ 4) + 6) := by rw [hm_eq]
        omega
      have hC0sz : C0.size ≤ Q.size + n * (2 * (3 * (n + 1) ^ 4) + 7) + 4 := by
        rw [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.size_eq_gateCount_add]
        have : n * (2 * (3 * (n + 1) ^ 4) + 7) = n * (2 * (3 * (n + 1) ^ 4) + 6) + n := by ring
        omega
      have hCsz : C.size = C0.size := by
        simp only [LayeredCircuit.size_eq_gateCount_add, C,
          LayeredCircuit.gateCount_mapWires]; omega
      have hn_mul : n * (2 * (3 * (n + 1) ^ 4) + 7) ≤
          (3 * (n + 1) ^ 4 * n) * (6 * (3 * (n + 1) ^ 4 * n + 1) ^ 4 + 7) := by
        have hpow : (n + 1) ^ 4 ≤ (3 * (n + 1) ^ 4 * n + 1) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        exact Nat.mul_le_mul hn_le_N (by omega)
      rw [hCsz]; dsimp only [sUp]; omega
    · rw [hasCompletenessSoundness_iff, majCopyLang_slice_eq]
      have hAccC : ∀ z : BitString (3 * (n + 1) ^ 4 * n),
          acceptProb C z = acceptProb C0 (fun i => z ⟨i.1, by omega⟩) := fun z => by
        let z0 : BitString (r * (n + 1) ^ 3 * n) := fun i => z ⟨i.1, by omega⟩
        have hrun : C.run (initBasis z) = embedState eC (zeroStr _) (C0.run (initBasis z0)) := by
          have hk : ket (initBasis (a :=
            a) z) = embedState eC (zeroStr _) (ket (initBasis z0)) := by
            rw [embedState_ket]; congr 1; funext q
            obtain ⟨i, rfl⟩ : ∃ i, eC i = q := ⟨(finCongr hNeq).symm q, by simp [eC]⟩
            rw [glue_apply_emb]; simp only [initBasis_apply, eC, Equiv.coe_toEmbedding,
              finCongr_apply, Fin.val_cast]
            split_ifs with h1 h2
            · rfl
            · omega
            · omega
            · rfl
          rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
            LayeredCircuit.run_eq_eval_ket]
        rw [acceptProb_eq_measureProb, acceptProb_eq_measureProb, hrun, measureProb, measureProb]
        refine Finset.sum_bij (fun w _ => w ∘ eC)
          (fun w hw => by
            simp only [mem_lastQubitEvent_iff] at hw ⊢
            have heL : eC (Fin.last (r * (n + 1) ^ 3 * n + a)) =
                Fin.last (3 * (n + 1) ^ 4 * n + a) := Fin.ext (by simp [eC])
            rw [Function.comp_apply, heL]; exact hw)
          (fun w₁ _ w₂ _ h => funext fun q => by
            have := congrFun h ((finCongr hNeq).symm q); simpa [eC] using this)
          (fun u hu => ⟨u ∘ (finCongr hNeq).symm, by
              simp only [mem_lastQubitEvent_iff] at hu ⊢
              have heL : (finCongr hNeq).symm (Fin.last (3 * (n + 1) ^ 4 * n + a)) =
                  Fin.last (r * (n + 1) ^ 3 * n + a) := Fin.ext (by simp)
              rw [Function.comp_apply, heL]; exact hu,
            funext fun i => by simp [eC]⟩)
          (fun w _ => by
            have hag : AgreeOff eC w (zeroStr _) := fun q hq =>
              absurd (by simp [eC]) (hq ((finCongr hNeq).symm q))
            simp [embedState_apply, hag, z0])
      have hsound_le : 4 * Real.exp (-(r : ℝ)) ≤
          min (1 / 3) (4 * Real.exp (-(((3 * (n + 1) ^ 4 * n : ℕ) : ℝ) ^ (1 / 5 : ℝ)))) := by
        refine le_min ?_ ?_
        · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
            dsimp only [r]; exact_mod_cast (by omega : 3 ≤ 3 * (n + 1))
          have h1 : Real.exp (-(r : ℝ)) ≤ (Real.exp 3)⁻¹ := by
            rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
          have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he3 : (12 : ℝ) ≤ Real.exp 3 := by
            have h3 : (27 / 10 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
              pow_le_pow_left₀ (by norm_num) he1.le 3
            have hpow : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [hpow] at h3; norm_num at h3; linarith
          have hinv : (Real.exp 3)⁻¹ ≤ (12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he3
          linarith
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have hN_le_r5 : ((3 * (n + 1) ^ 4 * n : ℕ) : ℝ) ≤ (r : ℝ) ^ (5 : ℝ) := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hnat : 3 * (n + 1) ^ 4 * n ≤ r ^ 5 := by
              dsimp only [r]
              have h1 : 3 * (n + 1) ^ 4 * n ≤ 3 * (n + 1) ^ 5 := by
                rw [pow_succ, mul_assoc]
                exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left ((n + 1) ^ 4) (by omega))
              have h2 : 3 * (n + 1) ^ 5 ≤ 3 ^ 5 * (n + 1) ^ 5 :=
                Nat.mul_le_mul_right _ (by norm_num)
              rw [mul_pow]; omega
            exact_mod_cast hnat
          have hrpow : ((3 * (n + 1) ^ 4 * n : ℕ) : ℝ) ^ (1 / 5 : ℝ) ≤ (r : ℝ) := by
            calc ((3 * (n + 1) ^ 4 * n : ℕ) : ℝ) ^ (1 / 5 : ℝ)
                ≤ ((r : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le_r5 (by norm_num)
              _ = (r : ℝ) ^ ((5 : ℝ) * (1 / 5 : ℝ)) :=
                  (Real.rpow_mul (Nat.cast_nonneg r) 5 (1 / 5)).symm
              _ = (r : ℝ) := by norm_num
          linarith
      have hrep_of_eq : ∀ z0 : BitString (r * (n + 1) ^ 3 * n),
          (∀ j : Fin (r * (n + 1) ^ 3),
            (fun i : Fin n => z0 ⟨j.1 * n + i.1, by have := j.2; nlinarith [i.2]⟩) =
            (fun i : Fin n => z0 ⟨0 * n + i.1, by have := hm_pos; nlinarith [i.2]⟩)) →
          z0 = repeatCopies (r * (n + 1) ^ 3)
            (fun i : Fin n => z0 ⟨0 * n + i.1, by have := hm_pos; nlinarith [i.2]⟩) := by
        intro z0 hall0; funext q
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Fin.elim0 q
        · let j : Fin (r * (n + 1) ^ 3) :=
            ⟨q.1 / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.2 (mul_comm _ _))⟩
          let i : Fin n := ⟨q.1 % n, Nat.mod_lt q.1 hn⟩
          have hdm : j.1 * n + i.1 = q.1 := by
            dsimp only [j, i]; rw [mul_comm]; exact Nat.div_add_mod q.1 n
          have hq : q = ⟨j.1 * n + i.1, by omega⟩ := Fin.ext hdm.symm
          rw [hq, repeatCopies_apply]; exact congrFun (hall0 j) i
      constructor
      · intro z hz
        let z0 : BitString (r * (n + 1) ^ 3 * n) := fun i => z ⟨i.1, by omega⟩
        have hzAcc := hAcc z0; dsimp only at hzAcc
        rw [hAccC z, ← hzAcc]
        have hlift := hz
        rw [copyLift_eq_ite (show 0 < 3 * (n + 1) ^ 4 by positivity)] at hlift
        by_cases hall : ∀ j : Fin (3 * (n + 1) ^ 4),
            (fun i : Fin n => z ⟨j.1 * n + i.1, by have := j.2; nlinarith [i.2]⟩) =
            (fun i : Fin n => z ⟨0 * n + i.1, by have := i.2; omega⟩)
        · rw [ite_eq_left hall] at hlift
          have hall0 : ∀ j : Fin (r * (n + 1) ^ 3),
              (fun i : Fin n => z0 ⟨j.1 * n + i.1, by have := j.2; nlinarith [i.2]⟩) =
              (fun i : Fin n => z0 ⟨0 * n + i.1, by have := i.2; omega⟩) :=
            fun j => hall ⟨j.1, by omega⟩
          rw [ite_eq_left hall0, hrep_of_eq z0 hall0, hQcomp _ hlift]
        · rw [ite_eq_right hall] at hlift; simp at hlift
      · intro z hz
        let z0 : BitString (r * (n + 1) ^ 3 * n) := fun i => z ⟨i.1, by omega⟩
        have hzAcc := hAcc z0; dsimp only at hzAcc
        rw [hAccC z, ← hzAcc]
        split_ifs with hall0
        · have hall : ∀ j : Fin (3 * (n + 1) ^ 4),
              (fun i : Fin n => z ⟨j.1 * n + i.1, by have := j.2; nlinarith [i.2]⟩) =
              (fun i : Fin n => z ⟨0 * n + i.1, by have := i.2; omega⟩) :=
            fun j => hall0 ⟨j.1, by omega⟩
          have hmajF : majority n
              (fun i : Fin n => z0 ⟨0 * n + i.1, by have := i.2; omega⟩) =
              false := by
            rw [copyLift_eq_ite (show 0 < 3 * (n + 1) ^ 4 by positivity), ite_eq_left hall] at hz
            exact hz
          rw [hrep_of_eq z0 hall0]
          exact (hQsnd _ hmajF).trans hsound_le
        · exact le_min (by norm_num) (by positivity)
  · push Not at hex
    let C : LayeredCircuit (N + 0 + 1) := LayeredCircuit.empty (N + 0 + 1)
    refine ⟨0, C, LayeredCircuit.isOver_empty QACGateSet, by simp [C], ?_, ?_⟩
    · simp only [LayeredCircuit.size_eq_gateCount_add, C,
        LayeredCircuit.gateCount_empty, sUp]; omega
    · rw [hasCompletenessSoundness_iff, majCopyLang_slice_ne hex]
      refine ⟨fun _ h => by simp at h, fun z _ => ?_⟩
      rw [acceptProb_eq_measureProb, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty,
        measureProb_ket, ite_eq_right (by simp)]
      exact le_min (by norm_num) (by positivity)

/-- Lower bound half of `thm_intro_sep_thm`: exponential `AC⁰[p]` lower bound for `majCopyLang`
for every prime `p` and constant depth `d`. -/
private theorem majCopyLang_ac0mod_lower (p : ℕ) (hp : p.Prime) (d : ℕ) :
    ∃ α : ℝ, 0 < α ∧
      ∀ M₀ : ℕ, ∃ N ≥ M₀, ∀ C : Circuits.Circuit Unbounded.extSignature N 1,
        C.Computes (Unbounded.extInterpretation (modGate p))
          (Circuits.single (majCopyLang.slice N)) →
        C.depth ≤ d → (2 : ℝ) ^ ((N : ℝ) ^ α) ≤ (C.size : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let D : ℕ := d + 4
  let E : ℕ := 20 * (D + 1)
  let α : ℝ := 1 / (E : ℝ)
  have hE_pos : 0 < E := by dsimp only [E]; omega
  refine ⟨α, by dsimp only [α]; positivity, fun M₀ => ?_⟩
  let mOf (ℓ : ℕ) : ℕ :=
    if p = 2 then 100 * (ℓ ^ D + 1) ^ 2 else 100 * (((p - 1) * ℓ) ^ D + 1) ^ 2
  let nOf (ℓ : ℕ) : ℕ := mOf ℓ + (mOf ℓ + 2)
  let NOf (ℓ : ℕ) : ℕ := 3 * (nOf ℓ + 1) ^ 4 * nOf ℓ
  have hm_poly : PolynomiallyBounded mOf := by
    dsimp only [mOf]
    split_ifs
    · exact (PolynomiallyBounded.const 100).mul
        (((PolynomiallyBounded.id.pow D).add (PolynomiallyBounded.const 1)).pow 2)
    · exact (PolynomiallyBounded.const 100).mul
        (((((PolynomiallyBounded.const (p - 1)).mul PolynomiallyBounded.id).pow D).add
          (PolynomiallyBounded.const 1)).pow 2)
  have hN_le_poly : ∃ C₀ : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → NOf ℓ ≤ C₀ * ℓ ^ (10 * D) := by
    have hm_le : ∃ cm : ℕ, ∀ ℓ : ℕ, 1 ≤ ℓ → mOf ℓ ≤ cm * ℓ ^ (2 * D) := by
      refine ⟨400 * (p + 1) ^ (2 * D), fun ℓ hℓ => ?_⟩
      have h1 : 1 ≤ ℓ ^ D := Nat.one_le_pow _ _ hℓ
      dsimp only [mOf]
      split_ifs
      · have h2 : (ℓ ^ D + 1) ^ 2 ≤ 4 * ℓ ^ (2 * D) := by
          rw [mul_comm 2 D, pow_mul]; nlinarith
        have h3 : 1 ≤ (p + 1) ^ (2 * D) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · have h2 : (((p - 1) * ℓ) ^ D + 1) ^ 2 ≤ 4 * ((p + 1) ^ (2 * D) * ℓ ^ (2 * D)) := by
          have ha : ((p - 1) * ℓ) ^ D ≤ (p + 1) ^ D * ℓ ^ D := by
            rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) D)
          have hb : 1 ≤ (p + 1) ^ D * ℓ ^ D := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) h1
          have hc : (((p - 1) * ℓ) ^ D + 1) ^ 2 ≤ (2 * ((p + 1) ^ D * ℓ ^ D)) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have hd : (2 * ((p + 1) ^ D * ℓ ^ D)) ^ 2 = 4 * ((p + 1) ^ (2 * D) * ℓ ^ (2 * D)) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm D 2]; ring
          omega
        nlinarith
    obtain ⟨cm, hcm⟩ := hm_le
    refine ⟨3 * (3 * cm + 4) ^ 5, fun ℓ hℓ => ?_⟩
    have h1 : 1 ≤ ℓ ^ (2 * D) := Nat.one_le_pow _ _ hℓ
    have hm := hcm ℓ hℓ
    have hn1 : nOf ℓ + 1 ≤ (3 * cm + 4) * ℓ ^ (2 * D) := by
      dsimp only [nOf]; nlinarith
    have h5 : (nOf ℓ + 1) ^ 5 ≤ ((3 * cm + 4) * ℓ ^ (2 * D)) ^ 5 := Nat.pow_le_pow_left hn1 5
    rw [mul_pow, ← pow_mul, show 2 * D * 5 = 10 * D by ring] at h5
    have hN5 : NOf ℓ ≤ 3 * (nOf ℓ + 1) ^ 5 := by
      dsimp only [NOf]; rw [pow_succ (nOf ℓ + 1) 4, mul_assoc]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (by omega))
    nlinarith
  obtain ⟨C₀, hC₀⟩ := hN_le_poly
  let Pov (ℓ : ℕ) : ℕ := 50 * (mOf (2 * ℓ) + 2) ^ 2 + 1
  have hPov_poly : PolynomiallyBounded Pov :=
    ((PolynomiallyBounded.const 50).mul
      (((hm_poly.comp ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id)).add
        (PolynomiallyBounded.const 2)).pow 2)).add (PolynomiallyBounded.const 1)
  obtain ⟨k0, hk0_lt, hk0_ge⟩ :=
    (hPov_poly.eventually_lt_two_pow.and
      (Filter.eventually_ge_atTop (max (max C₀ M₀) 10))).exists
  let ℓ : ℕ := 2 * k0
  have hℓ_pos : 1 ≤ ℓ := by dsimp only [ℓ]; omega
  have hN_ge_M0 : M₀ ≤ NOf ℓ := by
    have hm_ge : 1 ≤ mOf ℓ := by
      dsimp only [mOf]; split_ifs <;>
        exact Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos _))
    have hk0_le_ℓ : k0 ≤ ℓ := by dsimp only [ℓ]; omega
    have hn_ge : k0 ≤ nOf ℓ := by
      dsimp only [nOf, mOf]
      have h1 : ℓ ≤ ℓ ^ D := le_self_pow₀ hℓ_pos (by dsimp only [D]; omega)
      have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
      split_ifs
      · nlinarith
      · have h3 : ℓ ≤ ((p - 1) * ℓ) ^ D :=
          le_trans (Nat.le_mul_of_pos_left ℓ h2)
            (le_self_pow₀ (by nlinarith) (by dsimp only [D]; omega))
        nlinarith
    have hN_ge : nOf ℓ ≤ NOf ℓ := by
      dsimp only [NOf]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hN_le_k0E : NOf ℓ ≤ k0 ^ E := by
    have h1 := hC₀ ℓ hℓ_pos
    have h2 : ℓ ^ (10 * D) = 2 ^ (10 * D) * k0 ^ (10 * D) := by dsimp only [ℓ]; rw [mul_pow]
    have h3 : C₀ * 2 ^ (10 * D) ≤ k0 ^ (10 * D + 20) := by
      have hC_le : C₀ ≤ k0 := by omega
      have h2_le : 2 ^ (10 * D) ≤ k0 ^ (10 * D) := Nat.pow_le_pow_left (by omega) _
      have hk1 : k0 ≤ k0 ^ 20 := le_self_pow₀ (by omega) (by norm_num)
      calc C₀ * 2 ^ (10 * D)
          ≤ k0 * k0 ^ (10 * D) := Nat.mul_le_mul hC_le h2_le
        _ ≤ k0 ^ 20 * k0 ^ (10 * D) := Nat.mul_le_mul_right _ hk1
        _ = k0 ^ (10 * D + 20) := by rw [← pow_add, add_comm]
    have hE_eq : E = 10 * D + (10 * D + 20) := by dsimp only [E]; omega
    calc NOf ℓ ≤ C₀ * ℓ ^ (10 * D) := h1
      _ = C₀ * (2 ^ (10 * D) * k0 ^ (10 * D)) := by rw [h2]
      _ = (C₀ * 2 ^ (10 * D)) * k0 ^ (10 * D) := by ring
      _ ≤ k0 ^ (10 * D + 20) * k0 ^ (10 * D) := Nat.mul_le_mul_right _ h3
      _ = k0 ^ E := by rw [← pow_add, add_comm (10 * D + 20), ← hE_eq]
  refine ⟨NOf ℓ, hN_ge_M0, fun C hComp hCd => ?_⟩
  let W : Circuits.Circuit Unbounded.extSignature (nOf ℓ) (NOf ℓ) :=
    Circuits.Circuit.wiring Unbounded.extSignature
      fun q => ((finProdFinEquiv (m := 3 * (nOf ℓ + 1) ^ 4) (n := nOf ℓ)).symm q).2
  let Cmaj : Circuits.Circuit Unbounded.extSignature (nOf ℓ) 1 := C.comp W
  have hCmaj_comp : Cmaj.Computes (Unbounded.extInterpretation (modGate p))
      (Circuits.single (majority (nOf ℓ))) := by
    intro x
    dsimp only [Cmaj]
    rw [Circuits.Circuit.eval_comp, hComp, majCopyLang_slice_eq]
    have hW : W.eval (Unbounded.extInterpretation (modGate p)) x =
        repeatCopies (3 * (nOf ℓ + 1) ^ 4) x := by
      funext q; rw [repeatCopies_eval]; simp [W, Circuits.Circuit.eval_wiring]
    rw [hW]
    funext o; rw [Subsingleton.elim o 0]
    simp only [Circuits.single_apply]
    exact copyLift_eq_of_eq (by positivity) (majority (nOf ℓ)) _ x
      (fun r i => repeatCopies_apply x r i _)
  have hCmaj_d : Cmaj.depth ≤ d :=
    (Circuits.Circuit.depth_comp_le C W).trans (by simp [W]; omega)
  have hCmaj_s : Cmaj.size = C.size := by simp [Cmaj, W]
  have h2k0_le_sz : 2 ^ k0 ≤ C.size := by
    have hPov_lt : 50 * (mOf ℓ + 2) ^ 2 + 1 < 2 ^ k0 := by simpa [Pov, ℓ] using hk0_lt
    by_cases hp2 : p = 2
    · subst hp2
      let Cmid := exactlyCircuitOfMajority Unbounded.toExt Cmaj
        (mOf ℓ - Razborov.sliceLevel (mOf ℓ))
      have hCmid_comp : Cmid.Computes (Unbounded.extInterpretation (modGate 2))
          (Circuits.single (Razborov.middleSlice (mOf ℓ))) := by
        intro x; funext o; rw [Subsingleton.elim o 0]
        dsimp only [Cmid]
        rw [eval_exactlyCircuitOfMajority hCmaj_comp (Nat.sub_le _ _),
          Circuits.single_apply]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Razborov.middleSlice_eq_true_iff]
      have hCmid_d : Cmid.depth ≤ D :=
        (depth_exactlyCircuitOfMajority_le _).trans (by dsimp only [D]; omega)
      have htrade := Razborov.two_mul_two_pow_le_size_of_mem_rankTest_sliceLevel hℓ_pos
        (by dsimp only [mOf]; simp) (Razborov.middleSlice_mem_rankTest (mOf ℓ)) hCmid_comp hCmid_d
      have hCmid_s : Cmid.size = 2 * (2 + C.size) + 2 := by
        rw [size_exactlyCircuitOfMajority, hCmaj_s]
      rw [hCmid_s] at htrade
      have h2pow : 2 ^ ℓ = 2 ^ k0 * 2 ^ k0 := by dsimp only [ℓ]; rw [two_mul, pow_add]
      rw [h2pow] at htrade
      by_contra hlt; push Not at hlt
      have h1 : 5 * (mOf ℓ + 1) * (2 * (2 + C.size) + 2) ≤
          (50 * (mOf ℓ + 2) ^ 2 + 1) * (C.size + 1) := by nlinarith
      have h2 : (50 * (mOf ℓ + 2) ^ 2 + 1) * (C.size + 1) ≤ 2 ^ k0 * 2 ^ k0 :=
        Nat.mul_le_mul hPov_lt.le hlt
      have hpos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
      rw [← h2pow] at h2
      omega
    · let Cpar := modCircuitOfMajority Unbounded.toExt 2 Cmaj
      have hCpar_comp : Cpar.Computes (Unbounded.extInterpretation (modGate p))
          (Circuits.single (parity (mOf ℓ))) := by
        rw [← modGate_two_eq_parity]
        exact computes_modCircuitOfMajority hCmaj_comp 2
      have hCpar_d : Cpar.depth ≤ D :=
        (depth_modCircuitOfMajority_le 2).trans (by dsimp only [D]; omega)
      have hCpar_s : Cpar.size ≤ 1 + (mOf ℓ + 1) * (2 * (2 + C.size) + 2) := by
        rw [← hCmaj_s]; exact size_modCircuitOfMajority_le 2
      have hm_cond : 100 * (((p - 1) * ℓ) ^ Cpar.depth + 1) ^ 2 ≤ mOf ℓ + 1 := by
        have hpow : ((p - 1) * ℓ) ^ Cpar.depth ≤ ((p - 1) * ℓ) ^ D :=
          Nat.pow_le_pow_right (Nat.mul_pos (by have := hp.two_le; omega) hℓ_pos) hCpar_d
        have hsq : (((p - 1) * ℓ) ^ Cpar.depth + 1) ^ 2 ≤ (((p - 1) * ℓ) ^ D + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hm_eq : mOf ℓ = 100 * (((p - 1) * ℓ) ^ D + 1) ^ 2 := by
          dsimp only [mOf]; exact ite_eq_right hp2
        omega
      have htrade := Smolensky.two_mul_two_pow_le_size_of_computes_parity hp2 hCpar_comp hℓ_pos
        hm_cond
      have h2pow : 2 ^ ℓ = 2 ^ k0 * 2 ^ k0 := by dsimp only [ℓ]; rw [two_mul, pow_add]
      rw [h2pow] at htrade
      by_contra hlt; push Not at hlt
      have h1 : 5 * Cpar.size ≤ (50 * (mOf ℓ + 2) ^ 2 + 1) * (C.size + 1) := by nlinarith
      have h2 : (50 * (mOf ℓ + 2) ^ 2 + 1) * (C.size + 1) ≤ 2 ^ k0 * 2 ^ k0 :=
        Nat.mul_le_mul hPov_lt.le hlt
      have hpos : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
      rw [← h2pow] at h2
      omega
  have hNa_le : ((NOf ℓ : ℝ) ^ α) ≤ (k0 : ℝ) := by
    have hN_real : (NOf ℓ : ℝ) ≤ (k0 : ℝ) ^ (E : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hN_le_k0E
    calc (NOf ℓ : ℝ) ^ α
        ≤ ((k0 : ℝ) ^ (E : ℝ)) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _) hN_real (by
          dsimp only [α]; positivity)
      _ = (k0 : ℝ) ^ ((E : ℝ) * α) := (Real.rpow_mul (Nat.cast_nonneg k0) (E : ℝ) α).symm
      _ = (k0 : ℝ) := by
          have hE_ne : (E : ℝ) ≠ 0 := by exact_mod_cast hE_pos.ne'
          dsimp only [α]; rw [mul_one_div_cancel hE_ne, Real.rpow_one]
  calc (2 : ℝ) ^ ((NOf ℓ : ℝ) ^ α)
      ≤ (2 : ℝ) ^ (k0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hNa_le
    _ = ((2 ^ k0 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (C.size : ℝ) := by exact_mod_cast h2k0_le_sz

/-- **Theorem `thm:intro_sep_thm`** (`arXiv:2601.03243`, §1):
there exists a single explicit language `L` (`majCopyLang`) such that:
1. `L ∈ BQAC0`, with constant-depth polynomial-size `QAC` circuits achieving **perfect completeness
   `1`** and **soundness `≤ 4 * exp (-N^{1/5})`** on every input length `N`;
2. for every prime `p` and every constant depth `d`, `L` requires `AC⁰[p]` circuits of exponential
   size `≥ 2 ^ (N ^ α)` (`α > 0`) on infinitely many input lengths `N`, so `L ∉ AC0Mod p`;
3. consequently `¬(BQAC0 ⊆ AC0Mod p)` for every prime `p`. -/
theorem thm_intro_sep_thm :
    ∃ L : Language Bool,
      L ∈ BQAC0 ∧
      (∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ N, ∃ (a : ℕ) (C : LayeredCircuit (N + a + 1)),
          C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ s N ∧
          HasCompletenessSoundness C (L.slice N) 1 (4 * Real.exp (-((N : ℝ) ^ (1 / 5 : ℝ))))) ∧
      (∀ p : ℕ, p.Prime →
        (∀ d : ℕ, ∃ α : ℝ, 0 < α ∧
          ∀ M₀ : ℕ, ∃ N ≥ M₀, ∀ C : Circuits.Circuit Unbounded.extSignature N 1,
            C.Computes (Unbounded.extInterpretation (modGate p)) (Circuits.single (L.slice N)) →
            C.depth ≤ d → (2 : ℝ) ^ ((N : ℝ) ^ α) ≤ (C.size : ℝ)) ∧
        L ∉ AC0Mod p) ∧
      (∀ p : ℕ, p.Prime → ¬(BQAC0 ⊆ AC0Mod p)) := by
  obtain ⟨dUp, sUp, hsUp_poly, hQAC_up⟩ := majCopyLang_qac0_upper
  have hNotMem : ∀ p : ℕ, p.Prime → majCopyLang ∉ AC0Mod p := by
    intro p hp hmem
    rw [AC0Mod, ConstDepth.mem_iff] at hmem
    obtain ⟨d, sz, hsz_poly, hC⟩ := hmem
    obtain ⟨α, hα_pos, hExp⟩ := majCopyLang_ac0mod_lower p hp d
    obtain ⟨c, k, hsz_bd⟩ := polynomiallyBounded_iff_le.mp hsz_poly
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / α)
    have hK_pos : 1 ≤ K := by
      have : (0 : ℝ) < 1 / α := by positivity
      have : (0 : ℝ) < K := lt_trans this hK
      exact Nat.cast_pos.mp this
    let Ppoly (t : ℕ) : ℕ := c * ((t + 1) ^ K + 1) ^ k + 1
    have hP_poly : PolynomiallyBounded Ppoly :=
      ((PolynomiallyBounded.const c).mul
        ((((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow K).add
          (PolynomiallyBounded.const 1)).pow k)).add (PolynomiallyBounded.const 1)
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hP_poly.eventually_lt_two_pow
    let M₀ : ℕ := (t₀ + 1) ^ K + 1
    obtain ⟨N, hNM₀, hNlb⟩ := hExp M₀
    obtain ⟨C, hCc, hCd, hCs⟩ := hC N
    have h2pow := hNlb C hCc hCd
    let t : ℕ := Nat.floor ((N : ℝ) ^ α)
    have h1_le_Kα : (1 : ℝ) ≤ (K : ℝ) * α := by
      have := (div_lt_iff₀ hα_pos).mp hK; linarith
    have ht_ge : t₀ ≤ t := by
      apply Nat.le_floor
      have h1 : ((t₀ : ℝ) + 1) ≤ ((N : ℝ)) ^ (1 / (K : ℝ)) := by
        have hN_gt : ((t₀ + 1 : ℕ) : ℝ) ^ (K : ℝ) ≤ (N : ℝ) := by
          rw [Real.rpow_natCast]
          have : (t₀ + 1) ^ K ≤ N := by dsimp only [M₀] at hNM₀; omega
          exact_mod_cast this
        calc (t₀ : ℝ) + 1 = (((t₀ + 1 : ℕ) : ℝ) ^ (K : ℝ)) ^ (1 / (K : ℝ)) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by positivity),
                Real.rpow_one]; push_cast; rfl
          _ ≤ (N : ℝ) ^ (1 / (K : ℝ)) := Real.rpow_le_rpow (by positivity) hN_gt (by positivity)
      have h2 : (1 / (K : ℝ)) ≤ α := (div_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by linarith)
      have hN1 : (1 : ℝ) ≤ N := by
        have : 1 ≤ N := by dsimp only [M₀] at hNM₀; omega
        exact_mod_cast this
      have h3 : (N : ℝ) ^ (1 / (K : ℝ)) ≤ (N : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hN1 h2
      linarith
    have hN_le_t1K : N ≤ (t + 1) ^ K := by
      have hlt : (N : ℝ) ^ α < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have hN1 : (1 : ℝ) ≤ N := by
        have : 1 ≤ N := by dsimp only [M₀] at hNM₀; omega
        exact_mod_cast this
      have h1 : (N : ℝ) ≤ ((N : ℝ) ^ α) ^ (K : ℝ) := by
        rw [← Real.rpow_mul (by positivity)]
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h2 : ((N : ℝ) ^ α) ^ (K : ℝ) ≤ ((t : ℝ) + 1) ^ (K : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlt.le (by positivity)
      have h3 : (N : ℝ) ≤ (((t + 1) ^ K : ℕ) : ℝ) := by
        have := h1.trans h2
        rw [Real.rpow_natCast] at this
        simpa [Nat.cast_pow, Nat.cast_add] using this
      exact_mod_cast h3
    have hsz_lt : C.size < 2 ^ t := by
      have h1 : C.size ≤ c * (N + 1) ^ k := hCs.trans (hsz_bd N)
      have h2 : c * (N + 1) ^ k ≤ Ppoly t := by
        dsimp only [Ppoly]
        have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : N + 1 ≤ (t + 1) ^ K + 1) k)
        omega
      have h3 : Ppoly t < 2 ^ t := ht₀ t ht_ge
      omega
    have h2t_le : ((2 ^ t : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) ^ α) := by
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have hC_lt : (C.size : ℝ) < (2 ^ t : ℕ) := by exact_mod_cast hsz_lt
    linarith
  have hBQAC0 : majCopyLang ∈ BQAC0 := by
    rw [mem_boundedQClass_iff]
    refine ⟨dUp, sUp, hsUp_poly, fun N => ?_⟩
    obtain ⟨a, C, hB, hD, hS, hCS⟩ := hQAC_up N
    rw [hasCompletenessSoundness_iff] at hCS
    refine ⟨a, C, hB, hD, hS, ?_⟩
    rw [decidesWithError_iff_completeness_soundness, hasCompletenessSoundness_iff]
    exact ⟨fun x hx => le_trans (by norm_num) (hCS.1 x hx),
      fun x hx => (hCS.2 x hx).trans (min_le_left _ _)⟩
  refine ⟨majCopyLang, hBQAC0,
    ⟨dUp, sUp, hsUp_poly, fun N => by
      obtain ⟨a, C, hB, hD, hS, hCS⟩ := hQAC_up N
      rw [hasCompletenessSoundness_iff] at hCS
      exact ⟨a, C, hB, hD, hS, (hasCompletenessSoundness_iff _ _ _ _).mpr
        ⟨hCS.1, fun x hx => (hCS.2 x hx).trans (min_le_right _ _)⟩⟩⟩,
    fun p hp => ⟨fun d => majCopyLang_ac0mod_lower p hp d, hNotMem p hp⟩,
    fun p hp hsub => hNotMem p hp (hsub hBQAC0)⟩

/-- **Theorem `thm:qac0_sep`** (`arXiv:2601.03243`, §4.2):
1. $\mathsf{BQAC}^0 \not\subseteq \mathsf{AC}^0[p]$ for every prime $p$;
2. $\mathsf{BQAC}^0 \not\subseteq \mathsf{AC}^0$;
3. if $\mathsf{ACC}^0 \ne \mathsf{TC}^0$, then $\mathsf{BQAC}^0 \not\subseteq \mathsf{ACC}^0$. -/
theorem thm_qac0_sep :
    (∀ p : ℕ, p.Prime → ¬(BQAC0 ⊆ AC0Mod p)) ∧
    ¬(BQAC0 ⊆ AC0) ∧
    (ACC0 ≠ TC0 → ¬(BQAC0 ⊆ ACC0)) := by
  obtain ⟨_, _, _, _, hNotSub⟩ := thm_intro_sep_thm
  refine ⟨hNotSub, fun hAC0 => hNotSub 2 Nat.prime_two (hAC0.trans (AC0_subset_AC0Mod 2)), ?_⟩
  intro hne hSub
  -- Since `ACC0 ⊆ TC0` and `ACC0 ≠ TC0`, pick `L ∈ TC0 \ ACC0`.
  have hex : ∃ L : Language Bool, L ∈ TC0 ∧ L ∉ ACC0 := by
    by_contra hall; push Not at hall
    exact hne (Set.Subset.antisymm ACC0_subset_TC0 hall)
  obtain ⟨L, hLTC0, hLnACC0⟩ := hex
  obtain ⟨d, s, F, _, hF_poly, hC⟩ := TC0_subset_constDepth_polyFanIn_sym hLTC0
  obtain ⟨dQ, m, sQ, hm_poly, hsQ_poly, hQ⟩ :=
    cor_tc_0_copy_in_qac0 d s F hF_poly hC (fun _ => 2) (PolynomiallyBounded.const 2)
  -- Make `m' n := (range (n + 1)).sup m + n + 1` monotone, poly-bounded, `≥ m n`, so `m' n * n`
  -- is strictly increasing on `ℕ`!
  let m' (n : ℕ) : ℕ := (Finset.range (n + 1)).sup m + n + 1
  have hm_le_m' : ∀ n, m n ≤ m' n := fun n => by
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hsup : m n ≤ (Finset.range (n + 1)).sup m := Finset.le_sup (f := m) hmem
    dsimp only [m']; omega
  have hm'_mono : Monotone m' := fun a b hab => by
    have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) := Finset.range_mono (by omega)
    have hsup := Finset.sup_mono (f := m) hsub
    dsimp only [m']; omega
  have hm'_poly : PolynomiallyBounded m' := by
    obtain ⟨c, k, hbd⟩ := polynomiallyBounded_iff_le.mp hm_poly
    refine polynomiallyBounded_iff_le.mpr ⟨c + 2, k + 1, fun n => ?_⟩
    have hsup : (Finset.range (n + 1)).sup m ≤ c * (n + 1) ^ k :=
      Finset.sup_le fun i hi => by
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hbd i).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
    have hpow1 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : n + 1 ≤ (n + 1) ^ (k + 1) := le_self_pow₀ (by omega) (by omega)
    dsimp only [m']; nlinarith
  have hlen_strict : StrictMono (fun n : ℕ => m' n * n) := fun a b hab => by
    have h1 : m' a ≤ m' b := hm'_mono hab.le
    have h2 : 1 ≤ m' b := by dsimp only [m']; omega
    nlinarith
  -- Define the lifted language `L_lift`: at length `m' n * n`, `copyLift (L.slice n) (m' n)`.
  let Llift : Language Bool :=
    {w | ∃ n : ℕ, ∃ h : w.length = m' n * n,
      copyLift (L.slice n) (m' n) (fun i => w[i.1]'(by omega)) = true}
  have hLlift_slice_eq : ∀ n : ℕ, Llift.slice (m' n * n) = copyLift (L.slice n) (m' n) :=
    fun n => by
    funext z; apply Bool.eq_iff_iff.mpr; rw [Language.slice_eq_true_iff]
    constructor
    · rintro ⟨k, hk, hv⟩
      rw [List.length_ofFn] at hk
      have hkn : k = n := hlen_strict.injective hk.symm
      subst hkn; simpa [List.getElem_ofFn] using hv
    · intro hv; exact ⟨n, by simp, by simpa [List.getElem_ofFn] using hv⟩
  have hLlift_slice_ne : ∀ {N : ℕ}, (∀ n, N ≠ m' n * n) → Llift.slice N = fun _ => false := by
    intro N hN; funext z; apply Bool.eq_false_iff.mpr; intro ht
    rw [Language.slice_eq_true_iff] at ht
    rcases ht with ⟨n, hn, _⟩; rw [List.length_ofFn] at hn; exact hN n hn
  -- Show `Llift ∈ BQAC0`: pad `m n` copies up to `m' n` copies by checking equality on all `m' n`!
  have hLlift_BQAC0 : Llift ∈ BQAC0 := by
    rw [mem_boundedQClass_iff]
    obtain ⟨cQ, kQ, hQbd⟩ := polynomiallyBounded_iff_le.mp hsQ_poly
    let sB (N : ℕ) : ℕ := cQ * (N + 1) ^ kQ + N * (2 * m' N + 7) + N + 10
    have hsB_poly : PolynomiallyBounded sB :=
      ((((PolynomiallyBounded.const cQ).mul
        ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow kQ)).add
        (PolynomiallyBounded.id.mul
          (((PolynomiallyBounded.const 2).mul hm'_poly).add (PolynomiallyBounded.const 7)))).add
        PolynomiallyBounded.id).add (PolynomiallyBounded.const 10)
    refine ⟨dQ + 8, sB, hsB_poly, fun N => ?_⟩
    by_cases hex : ∃ n : ℕ, N = m' n * n
    · obtain ⟨n, rfl⟩ := hex
      obtain ⟨hm, aQ, Q, hQB, hQd, hQs, hQdec⟩ := hQ n
      -- Embed `Q` (on first `m n * n` inputs) into `m' n * n` inputs, then apply `lem_copy_lift`!
      have hm_le : m n * n ≤ m' n * n := Nat.mul_le_mul_right n (hm_le_m' n)
      let eP : Fin (m n * n + aQ + 1) ↪ Fin (m' n * n + aQ + 1) :=
        ⟨fun s => if hs : s.1 < m n * n then ⟨s.1, by omega⟩
          else ⟨m' n * n + (s.1 - m n * n), by omega⟩,
         fun s₁ s₂ h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          by_cases h1 : s₁.1 < m n * n <;> by_cases h2 : s₂.1 < m n * n <;>
            simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
      have heP_apply : ∀ s : Fin (m n * n + aQ + 1), eP s =
          if hs : s.1 < m n * n then ⟨s.1, by omega⟩
          else ⟨m' n * n + (s.1 - m n * n), by omega⟩ := fun _ => rfl
      let Qpad : LayeredCircuit (m' n * n + aQ + 1) := Q.mapWires eP
      have hQpad_err : ∀ x : BitString n,
          1 - (1 / 3 : ℝ) ≤ measureProb (Qpad.run (initBasis (repeatCopies (m' n) x)))
            (lastQubitEvent (m' n * n) aQ (L.slice n x)) := by
        intro x
        have hcomp : initBasis (a := aQ) (repeatCopies (m' n) x) ∘ eP =
            initBasis (a := aQ) (repeatCopies (m n) x) := by
          funext s
          rw [Function.comp_apply, heP_apply]
          by_cases hs : s.1 < m n * n
          · rw [dite_eq_left hs, initBasis_apply, initBasis_apply,
              dite_eq_left (by dsimp only; omega), dite_eq_left hs]
            have h1 := repeatCopies_block (m₁ := m n) (m₂ := m' n) x 0 ⟨s.1, hs⟩ (by simp; omega)
            simpa using h1
          · rw [dite_eq_right hs, initBasis_apply, initBasis_apply,
              dite_eq_right (by dsimp; omega), dite_eq_right hs]
        have hrun : Qpad.run (initBasis (repeatCopies (m' n) x)) =
            embedState eP (initBasis (repeatCopies (m' n) x))
              (Q.run (initBasis (repeatCopies (m n) x))) := by
          have hk : ket (initBasis (a := aQ) (repeatCopies (m' n) x)) =
              embedState eP (initBasis (repeatCopies (m' n) x))
                (ket (initBasis (repeatCopies (m n) x))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eP _)]
          rw [LayeredCircuit.run_eq_eval_ket, hk, LayeredCircuit.eval_mapWires_embedState,
            LayeredCircuit.run_eq_eval_ket]
        have hmeas_eq : measureProb (Qpad.run (initBasis (repeatCopies (m' n) x)))
              (lastQubitEvent (m' n * n) aQ (L.slice n x)) =
            measureProb (Q.run (initBasis (repeatCopies (m n) x)))
              (lastQubitEvent (m n * n) aQ (L.slice n x)) := by
          rw [hrun, measureProb, measureProb]
          have hsub : ∑ z ∈ lastQubitEvent (m' n * n) aQ (L.slice n x),
                ‖(embedState eP (initBasis (repeatCopies (m' n) x))
                  (Q.run (initBasis (repeatCopies (m n) x)))).ofLp z‖ ^ 2 =
              ∑ z ∈ (lastQubitEvent (m' n * n) aQ (L.slice n x)).filter
                (fun z => AgreeOff eP z (initBasis (repeatCopies (m' n) x))),
                ‖(embedState eP (initBasis (repeatCopies (m' n) x))
                  (Q.run (initBasis (repeatCopies (m n) x)))).ofLp z‖ ^ 2 := by
            rw [← Finset.sum_subset (Finset.filter_subset
              (fun z => AgreeOff eP z (initBasis (repeatCopies (m' n) x)))
              (lastQubitEvent (m' n * n) aQ (L.slice n x)))]
            intro z hz hnot
            have hna : ¬AgreeOff eP z (initBasis (repeatCopies (m' n) x)) := fun hag =>
              hnot (Finset.mem_filter.mpr ⟨hz, hag⟩)
            simp [embedState_apply, hna]
          rw [hsub]
          have heL : eP (Fin.last (m n * n + aQ)) = Fin.last (m' n * n + aQ) := by
            rw [heP_apply, dite_eq_right (by simp)]
            exact Fin.ext (by simp)
          refine Finset.sum_bij (fun z _ => z ∘ eP)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Function.comp_apply, heL]
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩)
            (fun z₁ hz₁ z₂ hz₂ h => funext fun q => by
              by_cases hmem : ∃ s, eP s = q
              · obtain ⟨s, rfl⟩ := hmem; exact congrFun h s
              · rw [(Finset.mem_filter.mp hz₁).2 q (forall_not_of_not_exists hmem),
                  (Finset.mem_filter.mp hz₂).2 q (forall_not_of_not_exists hmem)])
            (fun w hw => ⟨glue eP w (initBasis (repeatCopies (m' n) x)),
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← heL, glue_apply_emb]; exact (Finset.mem_filter.mp hw).2⟩,
                agreeOff_glue eP w _⟩,
              funext fun s => by rw [Function.comp_apply, glue_apply_emb]⟩)
            (fun z hz => by simp [embedState_apply, (Finset.mem_filter.mp hz).2])
        rw [hmeas_eq]
        have hpr := (decidesWithError_iff Q _ _).mp hQdec (repeatCopies (m n) x)
        rw [copyLift_eq_of_eq hm (L.slice n) _ x (fun r i => repeatCopies_apply x r i _)] at hpr
        have hexp2 : Real.exp (-(2 : ℝ)) ≤ 1 / 3 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
          linarith [Real.add_one_le_exp (2 : ℝ)]
        norm_num at hpr; linarith
      obtain ⟨a, C, hCB, hCd, hCa, hCg, hDec⟩ :=
        lem_copy_lift (by dsimp only [m']; omega) (by norm_num) Qpad
          (LayeredCircuit.isOver_mapWires _ hQB) hQpad_err
      have hn_le : n ≤ m' n * n := Nat.le_mul_of_pos_left n (by dsimp only [m']; omega)
      refine ⟨a, C, hCB, by simp only [Qpad, LayeredCircuit.depth_mapWires] at hCd; omega, ?_, ?_⟩
      · have hQsz_le : Q.size ≤ cQ * (m' n * n + 1) ^ kQ :=
          (hQs.trans (hQbd n)).trans
            (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) kQ))
        rw [LayeredCircuit.size_eq_gateCount_add] at hQsz_le ⊢
        simp only [Qpad, LayeredCircuit.gateCount_mapWires] at hCg
        have hm'm : m' n ≤ m' (m' n * n) := hm'_mono hn_le
        dsimp only [sB]; nlinarith
      · rw [hLlift_slice_eq]; exact hDec
    · push Not at hex
      let C : LayeredCircuit (N + 0 + 1) := LayeredCircuit.empty (N + 0 + 1)
      refine ⟨0, C, LayeredCircuit.isOver_empty QACGateSet, by simp [C],
        by simp [LayeredCircuit.size_eq_gateCount_add, C, sB]; omega,
        (decidesWithError_iff (n := N) (a := 0) C (Llift.slice N) (1 / 3)).mpr fun z => ?_⟩
      rw [hLlift_slice_ne hex, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_empty,
        measureProb_ket, ite_eq_left (by simp)]
      norm_num
  -- Since `Llift ∈ BQAC0 ⊆ ACC0`, `Llift ∈ AC0Mod q` for some `q ≥ 2`, contradicting `L ∉ ACC0`!
  have hLlift_ACC0 : Llift ∈ ACC0 := hSub hLlift_BQAC0
  rw [mem_ACC0_iff] at hLlift_ACC0
  obtain ⟨q, hq2, hLlift_q⟩ := hLlift_ACC0
  apply hLnACC0
  rw [mem_ACC0_iff]
  refine ⟨q, hq2, ?_⟩
  rw [AC0Mod, ConstDepth.mem_iff] at hLlift_q ⊢
  obtain ⟨dq, sq, hsq_poly, hCq⟩ := hLlift_q
  refine ⟨dq, fun n => sq (m' n * n), hsq_poly.comp (hm'_poly.mul PolynomiallyBounded.id),
    fun n => ?_⟩
  obtain ⟨Cq, hCq_comp, hCq_d, hCq_s⟩ := hCq (m' n * n)
  let W : Circuits.Circuit Unbounded.extSignature n (m' n * n) :=
    Circuits.Circuit.wiring Unbounded.extSignature
      fun i => ((finProdFinEquiv (m := m' n) (n := n)).symm i).2
  refine ⟨Cq.comp W, ?_,
    (Circuits.Circuit.depth_comp_le Cq W).trans (by
      simp only [W, Circuits.Circuit.depth_wiring, add_zero]; exact hCq_d),
    by simpa [W] using hCq_s⟩
  intro x
  rw [Circuits.Circuit.eval_comp, hCq_comp, hLlift_slice_eq]
  have hW : W.eval (Unbounded.extInterpretation (modGate q)) x = repeatCopies (m' n) x := by
    funext i; rw [repeatCopies_eval]; simp [W, Circuits.Circuit.eval_wiring]
  rw [hW]
  funext o; rw [Subsingleton.elim o 0]
  simp only [Circuits.single_apply]
  exact copyLift_eq_of_eq (by dsimp only [m']; omega) (L.slice n) _ x
    (fun r i => repeatCopies_apply x r i _)

end Papers.arxiv_2601_03243
