module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2605_27647.QuantumPrograms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete `QProg` Gadgets and Universal Gate Lists

Elementary reversible and quantum `QProg` gadgets and universal Clifford+T+Toffoli `GateList`
circuits.

## Main definitions

* `QProg.prepareBits`, `QProg.prepareMaxMixed`, `QProg.copyBits`, `QProg.selectBit`,
  `QProg.eqBit`, `QProg.andBit`, `QProg.checkAllEq`, `QProg.foldTensor`: concrete polynomial-cost
  `QProg` gadgets with proved computational-basis semantics.
* `ElemGate`, `GateList`: concrete universal Clifford+T+Toffoli+`idle` circuits with exact
  padding `GateList.padIdle`.
-/

public section

namespace Papers.arxiv_2605_27647

open Matrix ComplexOrder
open scoped BigOperators Kronecker NNReal ENNReal
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability

namespace QProg

/-- Prepare a single fixed classical bit `b` from `0` qubits. -/
noncomputable def prepareBit (b : Bool) : QProg 0 1 :=
  if b then (QProg.appendZero 0 1).comp (singleGate StdGate.not 0)
  else QProg.appendZero 0 1

theorem cost_prepareBit_le (b : Bool) : (prepareBit b).cost ≤ 2 := by
  cases b <;> simp [prepareBit]

theorem eval_prepareBit (b : Bool) :
    (prepareBit b).eval.applyState (zeroState 0) = basisState (fun _ : Fin 1 => b) := by
  have h0 : (QProg.appendZero 0 1).eval.applyState (zeroState 0) =
      basisState (fun _ : Fin 1 => false) := by
    rw [eval_appendZero_applyState, zeroState_eq, zeroState_eq, joinState_basisState]
    congr 1; ext i; simp [appendBits_apply]
  cases b
  · simpa [prepareBit] using h0
  · simp only [prepareBit, ↓reduceIte, eval_comp, CPTPChannel.comp_applyState, h0,
      eval_not_basisState]
    congr 1; ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp

/-- Prepare a fixed classical bitstring `x : Fin n → Bool` from `0` qubits. -/
noncomputable def prepareBits : {n : ℕ} → (Fin n → Bool) → QProg 0 n
  | 0, _ => QProg.id 0
  | n + 1, x =>
      (QProg.reindex (finCongr (Nat.zero_add 0).symm)).comp
        ((prepareBits (fun i : Fin n => x (Fin.castSucc i))).tensor
          (prepareBit (x (Fin.last n))))

theorem cost_prepareBits_le {n : ℕ} (x : Fin n → Bool) : (prepareBits x).cost ≤ 2 * n := by
  induction n with
  | zero => simp [prepareBits]
  | succ n ih =>
    simp only [prepareBits, cost_comp, cost_reindex, cost_tensor]
    have h1 := ih (fun i => x (Fin.castSucc i))
    have h2 := cost_prepareBit_le (x (Fin.last n))
    omega

theorem eval_prepareBits {n : ℕ} (x : Fin n → Bool) :
    (prepareBits x).eval.applyState (zeroState 0) = basisState x := by
  induction n with
  | zero =>
    have hx : x = (fun _ => false) := Subsingleton.elim _ _
    subst hx
    simp [prepareBits, zeroState_eq]
  | succ n ih =>
    have h00 : (QProg.reindex (finCongr (Nat.zero_add 0).symm)).eval.applyState (zeroState 0) =
        joinState (zeroState 0) (zeroState 0) := by
      rw [zeroState_eq, eval_reindex_basisState, joinState_basisState]
      congr 1; ext i; exact Fin.elim0 i
    simp only [prepareBits, eval_comp, CPTPChannel.comp_applyState, h00, eval_tensor_joinState,
      ih, eval_prepareBit, joinState_basisState]
    congr 1
    ext i
    rw [appendBits_apply]
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      congr 1
    · have hil : i = Fin.last n := Fin.ext (by simp; omega)
      simp [hil]

/-- Prepare the 1-qubit maximally mixed state `I / 2` from `0` qubits via `H` and dephasing. -/
noncomputable def prepareMaxMixedOne : QProg 0 1 :=
  ((QProg.appendZero 0 1).comp (singleGate StdGate.hadamard 0)).comp (QProg.dephase 1)

theorem cost_prepareMaxMixedOne : prepareMaxMixedOne.cost = 3 := by
  simp [prepareMaxMixedOne]

theorem eval_prepareMaxMixedOne :
    prepareMaxMixedOne.eval.applyState (zeroState 0) = maxMixedQubits 1 := by
  have h0 : (QProg.appendZero 0 1).eval.applyState (zeroState 0) =
      basisState (fun _ : Fin 1 => false) := by
    rw [eval_appendZero_applyState, zeroState_eq, zeroState_eq, joinState_basisState]
    congr 1; ext i; simp [appendBits_apply]
  have hH_eq : (singleGate StdGate.hadamard 0).eval = CPTPChannel.ofUnitary Gate.hadamard := by
    apply CPTPChannel.ext
    ext M a b
    simp only [eval_singleGate, StdGate.toGate_hadamard, CPTPChannel.ofUnitary_toLinearMap]
    have hmat : ((PlacedGate.matrix (n := 1)
        ⟨1, Gate.hadamard, ⟨![0], fun i j _ => Subsingleton.elim i j⟩⟩ :
        unitaryGroup (Fin 1 → Bool) ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      ext y x
      rw [PlacedGate.matrix_apply]
      have hcond : ∀ j : Fin 1, (¬∃ i : Fin 1, (⟨![0], fun i k _ => Subsingleton.elim i k⟩ :
          Fin 1 ↪ Fin 1) i = j) → y j = x j := fun j hj =>
        absurd ⟨0, Subsingleton.elim _ _⟩ hj
      have hcomp : ∀ z : Fin 1 → Bool,
          z ∘ (⟨![0], fun i k _ => Subsingleton.elim i k⟩ : Fin 1 ↪ Fin 1) = z := fun z => by
        ext i; rw [Subsingleton.elim i 0]; rfl
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), hcomp, hcomp]
    rw [hmat]
  apply DensityState.ext
  ext a b
  simp only [prepareMaxMixedOne, eval_comp, CPTPChannel.comp_applyState,
    h0, hH_eq, eval_dephase, CPTPChannel.applyState_mat,
    CPTPChannel.measureAndApply_toLinearMap_apply, CPTPChannel.id_toLinearMap, LinearMap.id_apply,
    classicalDensityBranch_apply, id_eq, CPTPChannel.ofUnitary_toLinearMap, basisState_mat,
    pureState_apply, ket_apply, Matrix.mul_apply, conjTranspose_apply, maxMixedQubits_mat,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp only [ite_true, mul_one]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
      · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
        · simp only [and_self, ↓reduceIte, Gate.hadamard_apply, Bool.and_false, Bool.false_eq_true,
            one_mul, Complex.star_def, map_one, mul_one, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Prepare the `n`-qubit maximally mixed state `I / 2ⁿ` from `0` qubits. -/
noncomputable def prepareMaxMixed : (n : ℕ) → QProg 0 n
  | 0 => QProg.id 0
  | n + 1 =>
      (QProg.reindex (finCongr (Nat.zero_add 0).symm)).comp
        ((prepareMaxMixed n).tensor prepareMaxMixedOne)

theorem cost_prepareMaxMixed (n : ℕ) : (prepareMaxMixed n).cost = 3 * n := by
  induction n with
  | zero => simp [prepareMaxMixed]
  | succ n ih =>
    simp only [prepareMaxMixed, cost_comp, cost_reindex, cost_tensor, ih, cost_prepareMaxMixedOne]
    ring

theorem eval_prepareMaxMixed (n : ℕ) :
    (prepareMaxMixed n).eval.applyState (zeroState 0) = maxMixedQubits n := by
  induction n with
  | zero =>
    apply DensityState.ext; ext a b
    have ha : a = (fun _ => false) := Subsingleton.elim _ _
    have hb : b = (fun _ => false) := Subsingleton.elim _ _
    subst ha; subst hb
    simp [prepareMaxMixed, zeroState_eq, basisState_mat_apply, maxMixedQubits_mat]
  | succ n ih =>
    have h00 : (QProg.reindex (finCongr (Nat.zero_add 0).symm)).eval.applyState (zeroState 0) =
        joinState (zeroState 0) (zeroState 0) := by
      rw [zeroState_eq, eval_reindex_basisState, joinState_basisState]
      congr 1; ext i; exact Fin.elim0 i
    simp only [prepareMaxMixed, eval_comp, CPTPChannel.comp_applyState, h00,
      eval_tensor_joinState, ih, eval_prepareMaxMixedOne]
    apply DensityState.ext
    ext a b
    simp only [joinState_mat, submatrix_apply, kroneckerMap_apply, maxMixedQubits_mat,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, mul_one, pow_succ, mul_inv]
      ring
    · have hne : splitBitsEquiv n 1 a ≠ splitBitsEquiv n 1 b := fun h =>
        hab ((splitBitsEquiv n 1).injective h)
      have hdisj : (splitBitsEquiv n 1 a).1 ≠ (splitBitsEquiv n 1 b).1 ∨
          (splitBitsEquiv n 1 a).2 ≠ (splitBitsEquiv n 1 b).2 := by
        by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
      rcases hdisj with h | h <;> simp [h, hab]

/-- Copy `n` classical bits onto `n` fresh `|0⟩` ancillas using `n` CNOT gates. -/
noncomputable def copyBits (n : ℕ) : QProg n (n + n) :=
  (QProg.appendZero n n).comp
    (seq (List.ofFn fun i : Fin n =>
      cnotGate (Fin.castAdd n i) (Fin.natAdd n i) (by
        intro h
        have := congrArg Fin.val h
        simp [Fin.castAdd, Fin.natAdd] at this
        omega)))

theorem cost_copyBits (n : ℕ) : (copyBits n).cost = 2 * n := by
  simp only [copyBits, cost_comp, cost_appendZero, cost_seq, List.map_ofFn,
    Function.comp_def, cost_cnotGate]
  have hsum : (List.ofFn fun _ : Fin n => (1 : ℕ)).sum = n := by
    rw [List.sum_ofFn]; simp
  rw [hsum]; ring

@[simp]
theorem eval_copyBits_basisState {n : ℕ} (x : Fin n → Bool) :
    (copyBits n).eval.applyState (basisState x) = basisState (appendBits x x) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      (seq (List.ofFn fun i : Fin k =>
        cnotGate (Fin.castAdd n (Fin.castLE hk i)) (Fin.natAdd n (Fin.castLE hk i)) (by
          intro h
          have := congrArg Fin.val h
          simp [Fin.castAdd, Fin.natAdd] at this
          omega))).eval.applyState
        (basisState (appendBits x (fun _ => false))) =
      basisState (appendBits x (fun j : Fin n => if j.val < k then x j else false)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.ofFn_zero, eval_seq_nil, CPTPChannel.id_applyState, Nat.not_lt_zero,
        ↓reduceIte]
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hof : (List.ofFn fun i : Fin (k + 1) =>
          cnotGate (Fin.castAdd n (Fin.castLE hk i)) (Fin.natAdd n (Fin.castLE hk i)) (by
            intro h
            have := congrArg Fin.val h
            simp [Fin.castAdd, Fin.natAdd] at this
            omega)) =
          (List.ofFn fun i : Fin k =>
            cnotGate (Fin.castAdd n (Fin.castLE hk' i)) (Fin.natAdd n (Fin.castLE hk' i)) (by
              intro h
              have := congrArg Fin.val h
              simp [Fin.castAdd, Fin.natAdd] at this
              omega)) ++
          [cnotGate (Fin.castAdd n ⟨k, hk⟩) (Fin.natAdd n ⟨k, hk⟩) (by
            intro h
            have := congrArg Fin.val h
            simp [Fin.castAdd, Fin.natAdd] at this
            omega)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hof, eval_seq_append, CPTPChannel.comp_applyState, ih hk']
      simp only [eval_seq_cons, eval_seq_nil, CPTPChannel.comp_applyState,
        CPTPChannel.id_applyState, eval_cnot_basisState]
      congr 1
      ext j
      by_cases hjlt : j.val < n
      · have hne : j ≠ Fin.natAdd n ⟨k, hk⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [Function.update_of_ne hne, appendBits_apply, appendBits_apply]
        simp [hjlt]
      · by_cases hjk : j.val = n + k
        · have hjeq : j = Fin.natAdd n ⟨k, hk⟩ := Fin.ext (by simp [Fin.natAdd, hjk])
          subst hjeq
          rw [Function.update_self, appendBits_snd, appendBits_fst, appendBits_snd]
          simp
        · have hne : j ≠ Fin.natAdd n ⟨k, hk⟩ := by
            intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
          have hlt : j.val - n < k + 1 ↔ j.val - n < k := by omega
          rw [Function.update_of_ne hne, appendBits_apply, appendBits_apply]
          simp [hjlt, hlt]
  simp only [copyBits, eval_comp, CPTPChannel.comp_applyState, eval_appendZero_applyState,
    zeroState_eq, joinState_basisState]
  have hfull := hstep n le_rfl
  have hlist_eq : (List.ofFn fun i : Fin n =>
      cnotGate (Fin.castAdd n i) (Fin.natAdd n i) (by
        intro h; have := congrArg Fin.val h; simp [Fin.castAdd, Fin.natAdd] at this; omega)) =
      (List.ofFn fun i : Fin n =>
        cnotGate (Fin.castAdd n (Fin.castLE le_rfl i))
          (Fin.natAdd n (Fin.castLE le_rfl i)) (by
            intro h; have := congrArg Fin.val h
            simp [Fin.castAdd, Fin.natAdd] at this; omega)) := rfl
  rw [hlist_eq, hfull]
  congr 1
  ext j
  rw [appendBits_apply, appendBits_apply]
  by_cases hj : j.val < n
  · simp [hj]
  · have hlt : j.val - n < n := by omega
    simp [hj, hlt]

/-- Multiplexer on 1 bit: given `|b, x₀, x₁⟩` (`1 + 2 = 3` qubits), outputs `|if b then x₁ else x₀⟩`
on 1 qubit. -/
noncomputable def selectBit : QProg 3 1 :=
  let c0 : Fin 4 := 0
  let c1 : Fin 4 := 1
  let c2 : Fin 4 := 2
  let c3 : Fin 4 := 3
  let body : QProg 4 4 :=
    ((toffoliGate c0 c2 c3 (by decide) (by decide) (by decide)).comp
      (singleGate StdGate.not c0)).comp
      ((toffoliGate c0 c1 c3 (by decide) (by decide) (by decide)).comp
        (singleGate StdGate.not c0))
  ((QProg.appendZero 3 1).comp body).comp
    ((QProg.swap 3 1).comp (QProg.traceRight 1 3))

theorem cost_selectBit : selectBit.cost = 12 := by
  simp [selectBit]

@[simp]
theorem eval_selectBit_basisState (b x₀ x₁ : Bool) :
    selectBit.eval.applyState (basisState ![b, x₀, x₁]) =
      basisState (fun _ : Fin 1 => if b then x₁ else x₀) := by
  have happ : joinState (basisState ![b, x₀, x₁]) (zeroState 1) =
      basisState ![b, x₀, x₁, false] := by
    rw [zeroState_eq, joinState_basisState]
    congr 1; ext i; fin_cases i <;> simp [appendBits_apply]
  have hres : (selectBit.eval.applyState (basisState ![b, x₀, x₁])) =
      (QProg.traceRight 1 3).eval.applyState
        ((QProg.swap 3 1).eval.applyState (basisState ![b, x₀, x₁, if b then x₁ else x₀])) := by
    simp only [selectBit, eval_comp, CPTPChannel.comp_applyState, eval_appendZero_applyState,
      happ, eval_toffoli_basisState, eval_not_basisState]
    congr 3
    ext i
    fin_cases i <;> cases b <;> cases x₀ <;> cases x₁ <;> rfl
  rw [hres]
  have hsplit : (![b, x₀, x₁, if b then x₁ else x₀] : Fin 4 → Bool) =
      appendBits ![b, x₀, x₁] (fun _ : Fin 1 => if b then x₁ else x₀) := by
    ext i; fin_cases i <;> simp [appendBits_apply]
  rw [hsplit, eval_swap_basisState, ← joinState_basisState, eval_traceRight_joinState]

/-- Equality check on 2 bits: given `|b, y⟩` (`2` qubits), outputs `|b == y⟩` on `1` qubit. -/
noncomputable def eqBit : QProg 2 1 :=
  ((cnotGate 0 1 (by decide)).comp (singleGate StdGate.not 1)).comp
    ((QProg.swap 1 1).comp (QProg.traceRight 1 1))

theorem cost_eqBit : eqBit.cost = 5 := by
  simp [eqBit]

@[simp]
theorem eval_eqBit_basisState (b y : Bool) :
    eqBit.eval.applyState (basisState ![b, y]) = basisState (fun _ : Fin 1 => decide (b = y)) := by
  have hstep : (singleGate StdGate.not 1).eval.applyState
      ((cnotGate 0 1 (by decide)).eval.applyState (basisState ![b, y])) =
      basisState (appendBits (fun _ : Fin 1 => b) (fun _ : Fin 1 => decide (b = y))) := by
    simp only [eval_cnot_basisState, eval_not_basisState]
    congr 1; ext i; fin_cases i <;> cases b <;> cases y <;> simp [appendBits_apply]
  simp only [eqBit, eval_comp, CPTPChannel.comp_applyState, hstep]
  rw [eval_swap_basisState, ← joinState_basisState, eval_traceRight_joinState]

/-- Logical AND of 2 bits: given `|x, y⟩`, outputs `|x && y⟩`. -/
noncomputable def andBit : QProg 2 1 :=
  ((QProg.appendZero 2 1).comp (toffoliGate 0 1 2 (by decide) (by decide) (by decide))).comp
    ((QProg.swap 2 1).comp (QProg.traceRight 1 2))

theorem cost_andBit : andBit.cost = 7 := by
  simp [andBit]

@[simp]
theorem eval_andBit_basisState (x y : Bool) :
    andBit.eval.applyState (basisState ![x, y]) = basisState (fun _ : Fin 1 => x && y) := by
  have happ : joinState (basisState ![x, y]) (zeroState 1) = basisState ![x, y, false] := by
    rw [zeroState_eq, joinState_basisState]; congr 1; ext i; fin_cases i <;> simp [appendBits_apply]
  have hstep : (toffoliGate 0 1 2 (by decide) (by decide) (by decide)).eval.applyState
      (basisState ![x, y, false]) =
      basisState (appendBits ![x, y] (fun _ : Fin 1 => x && y)) := by
    rw [eval_toffoli_basisState]
    congr 1; ext i; fin_cases i <;> cases x <;> cases y <;> simp [appendBits_apply]
  simp only [andBit, eval_comp, CPTPChannel.comp_applyState, eval_appendZero_applyState,
    happ, hstep]
  rw [eval_swap_basisState, ← joinState_basisState, eval_traceRight_joinState]

/-- Helper routing bijection swapping positions 1 and 2 in `Fin ((1 + 1) + (1 + n))`. -/
private def checkAllEqRoute (n : ℕ) : Fin ((1 + 1) + (1 + n)) ≃ Fin (2 + (1 + n)) where
  toFun i :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val = 1 then ⟨2, by omega⟩
    else if i.val = 2 then ⟨1, by omega⟩
    else ⟨i.val, by omega⟩
  invFun i :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val = 1 then ⟨2, by omega⟩
    else if i.val = 2 then ⟨1, by omega⟩
    else ⟨i.val, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · simp [h0, h1, h2]
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · by_cases h2 : i.val = 2
        · simp [h2]
        · simp [h0, h1, h2]

/-- Check whether all `n` bits `y : Fin n → Bool` equal a reference bit `b`: given `|b, y⟩`
(`1 + n` qubits), outputs `|decide (∀ i, y i = b)⟩` on `1` qubit. -/
noncomputable def checkAllEq : (n : ℕ) → QProg (1 + n) 1
  | 0 => (discard 1).comp (prepareBit true)
  | n + 1 =>
      let splitFirst : QProg (1 + (n + 1)) (1 + (1 + n)) :=
        QProg.reindex (finCongr (by omega))
      let dupB : QProg (1 + (1 + n)) ((1 + 1) + (1 + n)) :=
        (copyBits 1).onLeft (1 + n)
      let route : QProg ((1 + 1) + (1 + n)) (2 + (1 + n)) :=
        QProg.reindex (checkAllEqRoute n)
      ((splitFirst.comp dupB).comp route).comp
        (((eqBit.tensor (checkAllEq n)).comp andBit))

theorem cost_checkAllEq_le (n : ℕ) : (checkAllEq n).cost ≤ 3 * (n + 1) ^ 2 + 20 * (n + 1) := by
  induction n with
  | zero =>
    simp [checkAllEq, prepareBit]
  | succ n ih =>
    simp only [checkAllEq, cost_comp, cost_reindex, cost_onLeft, cost_copyBits, cost_tensor,
      cost_eqBit, cost_andBit]
    have h1 : 1 + (n + 1) + 2 * 1 + (1 + 1 + (1 + n)) + (5 + (checkAllEq n).cost + 7) ≤
        3 * (n + 1 + 1) ^ 2 + 20 * (n + 1 + 1) := by
      nlinarith
    exact h1

@[simp]
theorem eval_checkAllEq_basisState {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    (checkAllEq n).eval.applyState (basisState (appendBits (fun _ : Fin 1 => b) y)) =
      basisState (fun _ : Fin 1 => decide (∀ i : Fin n, y i = b)) := by
  induction n with
  | zero =>
    simp only [checkAllEq, eval_comp, CPTPChannel.comp_applyState, eval_discard_applyState,
      eval_prepareBit]
    congr 1
  | succ n ih =>
    let y0 : Bool := y 0
    let ytail : Fin n → Bool := fun i => y i.succ
    have hsplit : (QProg.reindex (finCongr (by omega : 1 + (n + 1) = 1 + (1 + n)))).eval.applyState
        (basisState (appendBits (fun _ : Fin 1 => b) y)) =
        joinState (basisState (fun _ : Fin 1 => b))
          (basisState (appendBits (fun _ : Fin 1 => y0) ytail)) := by
      rw [eval_reindex_basisState, joinState_basisState]
      congr 1; ext i
      rw [bitEquiv_apply, appendBits_apply, appendBits_apply]
      by_cases h0 : i.val = 0
      · simp [h0]
      · have hne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
        by_cases h1 : i.val = 1
        · have hnot0 : ¬(i.val < 1) := by omega
          simp only [hnot0, ↓reduceDIte, appendBits_apply]
          have hsub : i.val - 1 = 0 := by omega
          simp [hsub, hne0, y0]
        · have hnot0 : ¬(i.val < 1) := by omega
          have hnot1 : ¬(i.val - 1 < 1) := by omega
          simp only [hnot0, ↓reduceDIte, appendBits_apply, hnot1]
          have hfin : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) =
              (⟨i.val - 1 - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
          simp [hfin, hne0, ytail]
    have hdup : ((copyBits 1).onLeft (1 + n)).eval.applyState
        (joinState (basisState (fun _ : Fin 1 => b))
          (basisState (appendBits (fun _ : Fin 1 => y0) ytail))) =
        basisState (appendBits (appendBits (fun _ : Fin 1 => b) (fun _ : Fin 1 => b))
          (appendBits (fun _ : Fin 1 => y0) ytail)) := by
      rw [eval_onLeft_joinState, eval_copyBits_basisState, joinState_basisState]
    have hroute : (QProg.reindex (checkAllEqRoute n)).eval.applyState
        (basisState (appendBits (appendBits (fun _ : Fin 1 => b) (fun _ : Fin 1 => b))
          (appendBits (fun _ : Fin 1 => y0) ytail))) =
        joinState (basisState ![b, y0])
          (basisState (appendBits (fun _ : Fin 1 => b) ytail)) := by
      rw [eval_reindex_basisState, joinState_basisState]
      congr 1; ext i
      rw [bitEquiv_apply, appendBits_apply, appendBits_apply]
      by_cases h0 : i.val = 0
      · have hi0 : i = 0 := Fin.ext h0
        subst hi0
        have hsym : ((checkAllEqRoute n).symm 0).val = 0 := by simp [checkAllEqRoute]
        simp [hsym, appendBits_apply]
      · have hne0 : i ≠ 0 := fun h => h0 (congrArg Fin.val h)
        by_cases h1 : i.val = 1
        · have hsym : ((checkAllEqRoute n).symm i).val = 2 := by simp [checkAllEqRoute, hne0, h1]
          simp [hsym, h1, appendBits_apply]
        · by_cases h2 : i.val = 2
          · have hsym : ((checkAllEqRoute n).symm i).val = 1 := by simp [checkAllEqRoute, hne0, h2]
            simp [hsym, h2, appendBits_apply]
          · have hsym : ((checkAllEqRoute n).symm i).val = i.val := by
              simp [checkAllEqRoute, hne0, h1, h2]
            have hn2 : ¬(i.val < 2) := by omega
            have hn3 : ¬(i.val - 2 < 1) := by omega
            simp only [hsym, hn2, ↓reduceDIte, appendBits_apply, hn3]
    have hjoin_and : joinState (basisState (fun _ : Fin 1 => decide (b = y0)))
        (basisState (fun _ : Fin 1 => decide (∀ i : Fin n, ytail i = b))) =
        basisState ![decide (b = y0), decide (∀ i : Fin n, ytail i = b)] := by
      rw [joinState_basisState]; congr 1; ext i; fin_cases i <;> simp [appendBits_apply]
    simp only [checkAllEq, eval_comp, CPTPChannel.comp_applyState]
    rw [hsplit, hdup, hroute, eval_tensor_joinState, eval_eqBit_basisState,
      ih ytail, hjoin_and, eval_andBit_basisState]
    congr 1; ext i
    simp only [Fin.forall_fin_succ]
    by_cases h1 : y 0 = b
    · have h1b : b = y 0 := h1.symm
      by_cases h2 : ∀ j : Fin n, y j.succ = b
      · rw [decide_eq_true h1b, decide_eq_true h2, decide_eq_true ⟨h1, h2⟩]; rfl
      · rw [decide_eq_true h1b, decide_eq_false h2, decide_eq_false (fun hc => h2 hc.2)]; rfl
    · have h1b : b ≠ y 0 := Ne.symm h1
      have hfalse : ¬(y 0 = b ∧ ∀ j : Fin n, y j.succ = b) := fun hc => h1 hc.1
      rw [decide_eq_false h1b, Bool.false_and, decide_eq_false hfalse]

/-- Run `k` programs `P i : QProg m n` in parallel on `k * m` input qubits, producing `k * n`
output qubits. -/
def foldTensor {m n : ℕ} : (k : ℕ) → (Fin k → QProg m n) → QProg (k * m) (k * n)
  | 0, _ => QProg.reindex (finCongr (by simp))
  | k + 1, P =>
      ((QProg.reindex (finCongr (Nat.succ_mul k m))).comp
        ((foldTensor k (fun i => P (Fin.castSucc i))).tensor (P (Fin.last k)))).comp
        (QProg.reindex (finCongr (Nat.succ_mul k n).symm))

/-- Base unfolding of `foldTensor` at `k = 0`. -/
theorem foldTensor_zero {m n : ℕ} (P : Fin 0 → QProg m n) :
    foldTensor 0 P = QProg.reindex (finCongr (by simp)) := by
  rfl

/-- Recursive unfolding of `foldTensor` at `k + 1`. -/
theorem foldTensor_succ {m n : ℕ} (k : ℕ) (P : Fin (k + 1) → QProg m n) :
    foldTensor (k + 1) P =
      ((QProg.reindex (finCongr (Nat.succ_mul k m))).comp
        ((foldTensor k (fun i => P (Fin.castSucc i))).tensor (P (Fin.last k)))).comp
        (QProg.reindex (finCongr (Nat.succ_mul k n).symm)) := by
  rfl

theorem cost_foldTensor {m n : ℕ} (k : ℕ) (P : Fin k → QProg m n) :
    (foldTensor k P).cost ≤ (∑ i : Fin k, (P i).cost) + k * (k * m + k * n) := by
  induction k with
  | zero => simp [foldTensor]
  | succ k ih =>
    simp only [foldTensor, cost_comp, cost_reindex, cost_tensor, Fin.sum_univ_castSucc]
    have hih := ih (fun i => P (Fin.castSucc i))
    have hmul1 : (k + 1) * m = k * m + m := Nat.succ_mul k m
    have hmul2 : (k + 1) * n = k * n + n := Nat.succ_mul k n
    nlinarith

end QProg

/-! ### Concrete Universal Gate Lists (`ElemGate`, `GateList`) -/

/-- Elementary gates over the standard universal Clifford+T+Toffoli gate set plus explicit
`idle` (identity cycle) for uniform padding of circuit descriptions. -/
inductive ElemGate (width : ℕ) : Type
  | idle : ElemGate width
  | not (t : Fin width) : ElemGate width
  | hadamard (t : Fin width) : ElemGate width
  | phaseT (t : Fin width) : ElemGate width
  | phaseTdg (t : Fin width) : ElemGate width
  | cnot (c t : Fin width) (hct : c ≠ t) : ElemGate width
  | toffoli (c₁ c₂ t : Fin width) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
      ElemGate width

namespace ElemGate

/-- Whether an elementary gate is purely classical reversible (`idle`, `not`, `cnot`, `toffoli`). -/
def isClassical {width : ℕ} : ElemGate width → Bool
  | .idle => true
  | .not _ => true
  | .cnot _ _ _ => true
  | .toffoli _ _ _ _ _ _ => true
  | .hadamard _ => false
  | .phaseT _ => false
  | .phaseTdg _ => false

/-- Convert an `ElemGate` into a `QProg width width` of cost at most 1. -/
noncomputable def toQProg {width : ℕ} : ElemGate width → QProg width width
  | .idle => QProg.id width
  | .not t => QProg.singleGate StdGate.not t
  | .hadamard t => QProg.singleGate StdGate.hadamard t
  | .phaseT t => QProg.singleGate StdGate.phaseT t
  | .phaseTdg t => QProg.singleGate StdGate.phaseTdg t
  | .cnot c t hct => QProg.cnotGate c t hct
  | .toffoli c₁ c₂ t h12 h1t h2t => QProg.toffoliGate c₁ c₂ t h12 h1t h2t

theorem cost_toQProg_le {width : ℕ} (g : ElemGate width) : g.toQProg.cost ≤ 1 := by
  cases g <;> simp [toQProg]

end ElemGate

/-- A concrete fixed-size universal quantum circuit of `width` qubits and `size` elementary gate
cycles. -/
structure GateList (width size : ℕ) : Type where
  /-- Sequence of elementary gates applied in order `0, 1, ..., size - 1`. -/
  gates : Fin size → ElemGate width

namespace GateList

/-- Whether every gate in the circuit is classical reversible. -/
def IsClassical {width size : ℕ} (C : GateList width size) : Prop :=
  ∀ i : Fin size, (C.gates i).isClassical = true

/-- Convert a `GateList` into a `QProg width width`. -/
noncomputable def toQProg {width size : ℕ} (C : GateList width size) : QProg width width :=
  QProg.seq (List.ofFn fun i : Fin size => (C.gates i).toQProg)

theorem cost_toQProg_le {width size : ℕ} (C : GateList width size) :
    C.toQProg.cost ≤ size := by
  simp only [toQProg, QProg.cost_seq, List.map_ofFn, List.sum_ofFn]
  calc ∑ i : Fin size, (C.gates i).toQProg.cost
      ≤ ∑ _i : Fin size, 1 := Finset.sum_le_sum fun i _ => (C.gates i).cost_toQProg_le
    _ = size := by simp

/-- Exact unitary semantics of a `GateList` on `width` qubits. -/
noncomputable def eval {width size : ℕ} (C : GateList width size) :
    CPTPChannel (Fin width → Bool) (Fin width → Bool) :=
  C.toQProg.eval

/-- Pad a `GateList` with `extra` trailing `idle` gates, preserving its exact semantics. -/
def padIdle {width size : ℕ} (C : GateList width size) (extra : ℕ) :
    GateList width (size + extra) where
  gates i := if h : i.val < size then C.gates ⟨i.val, h⟩ else .idle

theorem eval_padIdle {width size : ℕ} (C : GateList width size) (extra : ℕ) :
    (C.padIdle extra).eval = C.eval := by
  have hid : ∀ k : ℕ, (QProg.seq (List.replicate k (QProg.id width))).eval = CPTPChannel.id := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, QProg.eval_seq_cons, QProg.eval_id, ih,
        CPTPChannel.comp_id]
  have hlist : (List.ofFn fun i : Fin (size + extra) => ((C.padIdle extra).gates i).toQProg) =
      (List.ofFn fun i : Fin size => (C.gates i).toQProg) ++
        List.replicate extra (QProg.id width) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_replicate]
    by_cases hj : j < size
    · simp [padIdle, hj]
    · simp [padIdle, hj, ElemGate.toQProg]
  simp only [eval, toQProg, hlist, QProg.eval_seq_append, hid, CPTPChannel.id_comp]

end GateList

end Papers.arxiv_2605_27647
