module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09718.Gates

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Controlled Gate Synthesis for SAQNN (`arXiv:2602.09718`)

This module formalizes the controlled-`R_z` decomposition (`main.tex:752, 1282-1312`) and an
explicit `{1-qubit, CNOT}` linear-depth clean-ancilla synthesis of multi-controlled `R_z` + phase
injection layers and multi-qubit Toffoli padding layers used in the circuit depth and width bounds
of Theorem 2 (`main.tex:393-398, 1281-1314`).

## Main definitions

* `toffoliElementaryCircuit`: standard 15-gate `{1-qubit, CNOT}` decomposition of the 3-qubit
  Toffoli gate (6 CNOTs, 9 single-qubit gates).
* `multiCtrlNotGate`, `multiCtrlRotZGate`: multi-controlled-NOT and multi-controlled-`R_z`
  unitaries on `m + 1` qubits.
* `multiCtrlRotZPhaseCircuit`, `paddingElementaryCircuit`: `{1-qubit, CNOT}` circuits on `2 * m`
  qubits (`m` controls, `1` target, `m - 1` clean ancillas) of length `≤ 32 * m + 5` implementing
  one spectrum-selection + phase-injection layer and the padding layer.

## Main results

* `toffoliElementaryCircuit_matrix`: `toffoliElementaryCircuit.matrix = Gate.toffoli`.
* `controlledRotZ_decomp`: exact decomposition of `multiCtrlRotZGate r α` into two
  multi-controlled-NOT gates and two single-qubit `R_z(±α/2)` gates (`main.tex:1282-1312`).
* `multiCtrlRotZPhaseCircuit_eval_ket`, `paddingElementaryCircuit_eval_ket`: exact unitary action
  on all basis states with clean ancillas initialized to `|0⟩`, restoring all ancillas to `|0⟩`.
-/

public section

namespace Papers.arxiv_2602_09718

open Cslib.Quantum
open Matrix Finset

/-! ### Elementary 15-gate synthesis of the 3-qubit Toffoli gate -/

/-- The 13-gate `{1-qubit, CNOT}` circuit implementing the 3-qubit `CCZ` gate
(`diag(1, 1, 1, 1, 1, 1, 1, -1)`). -/
noncomputable def cczElementaryCircuit : Circuit 3 :=
  let tGate := phaseGate (Real.pi / 4)
  let tdGate := phaseGate (-(Real.pi / 4))
  [ placedCnot 1 2 (by decide),
    placedSingle tdGate 2,
    placedCnot 0 2 (by decide),
    placedSingle tGate 2,
    placedCnot 1 2 (by decide),
    placedSingle tdGate 2,
    placedCnot 0 2 (by decide),
    placedSingle tGate 1,
    placedSingle tGate 2,
    placedCnot 0 1 (by decide),
    placedSingle tGate 0,
    placedSingle tdGate 1,
    placedCnot 0 1 (by decide) ]

/-- Standard 15-gate `{1-qubit, CNOT}` decomposition of the 3-qubit Toffoli gate. -/
noncomputable def toffoliElementaryCircuit : Circuit 3 :=
  [placedSingle Gate.hadamard 2] ++ cczElementaryCircuit ++ [placedSingle Gate.hadamard 2]

/-- `toffoliElementaryCircuit` uses only elementary `{1-qubit, CNOT}` gates. -/
theorem toffoliElementaryCircuit_isOver :
    toffoliElementaryCircuit.IsOver elementaryGateSet := by
  intro g hg
  simp only [toffoliElementaryCircuit, cczElementaryCircuit, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
    simp

/-- `toffoliElementaryCircuit` has length `15`. -/
@[simp] theorem length_toffoliElementaryCircuit : toffoliElementaryCircuit.length = 15 := by
  rfl

/-- `toffoliElementaryCircuit` uses `6` CNOT gates. -/
@[simp] theorem cnotCount_toffoliElementaryCircuit : cnotCount toffoliElementaryCircuit = 6 := by
  simp only [toffoliElementaryCircuit, cczElementaryCircuit, List.cons_append, List.nil_append,
    cnotCount_cons_placedSingle, cnotCount_cons_placedCnot, cnotCount_nil]

private lemma update_fin3_1 (a b c d : Bool) : Function.update ![a, b, c] 1 d = ![a, d, c] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma update_fin3_2 (a b c d : Bool) : Function.update ![a, b, c] 2 d = ![a, b, d] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma fin3_val0 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 0 = a := rfl
private lemma fin3_val1 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 1 = b := rfl
private lemma fin3_val2 (a b c : Bool) : (![a, b, c] : Fin 3 → Bool) 2 = c := rfl

private lemma cczElementaryCircuit_eval_ket (x : Fin 3 → Bool) :
    cczElementaryCircuit.eval (ket x) =
      (if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) • ket x := by
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  cases hb0 : x 0 <;> cases hb1 : x 1 <;> cases hb2 : x 2 <;>
    simp only [cczElementaryCircuit, Circuit.eval_cons, Circuit.eval_nil,
      placedCnot_eval_ket, placedSingle_phaseGate_eval_ket, LinearIsometryEquiv.map_smul,
      smul_smul, fin3_val0, fin3_val1, fin3_val2, update_fin3_1, update_fin3_2,
      Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, ← Complex.exp_add]
  all_goals
    first
    | (congr 1; rw [← hpi]; congr 1; push_cast; ring1)
    | (congr 1; rw [← Complex.exp_zero]; congr 1; push_cast; ring1)

/-- `toffoliElementaryCircuit` implements `Gate.toffoli` exactly. -/
theorem toffoliElementaryCircuit_matrix :
    toffoliElementaryCircuit.matrix = Gate.toffoli := by
  apply Subtype.ext; ext y x
  have h1 : (toffoliElementaryCircuit.eval (ket x)).ofLp y =
      toffoliElementaryCircuit.matrix.1 y x := by
    simp [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
  have h2 : (unitaryEquiv Gate.toffoli (ket x)).ofLp y = Gate.toffoli.1 y x := by
    simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
  rw [← h1, ← h2]
  refine congrArg (fun v : Qubits 3 ↦ v.ofLp y) ?_
  have htofeval : unitaryEquiv Gate.toffoli (ket x) =
      ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    ext z
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [Gate.toffoli, Gate.ofInvolutive, Gate.ofPerm_apply, ket_apply, mul_one,
        ↓reduceIte]
      rfl
    · intro b _ hb; simp [ket_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [htofeval]
  simp only [toffoliElementaryCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
  rw [placedSingle_hadamard_eval_ket, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul, cczElementaryCircuit_eval_ket, cczElementaryCircuit_eval_ket]
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Function.update_of_ne h20, Function.update_of_ne h21,
    Function.update_self, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul,
    LinearIsometryEquiv.map_smul, placedSingle_hadamard_eval_ket, placedSingle_hadamard_eval_ket]
  simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte, one_smul]
  have hs : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hneq : Function.update x 2 false ≠ Function.update x 2 true := by
    intro h; have := congrFun h 2; simp at this
  ext z
  have hz : ∀ (b : Bool),
      (ket (Function.update x 2 b)).ofLp z = if z = Function.update x 2 b then 1 else 0 :=
    fun _ ↦ ket_apply _ _
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hz]
  by_cases hzf : z = Function.update x 2 false
  · subst hzf
    cases x 0 <;> cases x 1 <;> cases x 2 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneq, mul_one, mul_zero, add_zero]
    all_goals first | ring1 | linear_combination (2 : ℂ) * hs
  · by_cases hzt : z = Function.update x 2 true
    · subst hzt
      cases x 0 <;> cases x 1 <;> cases x 2 <;>
        simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneq.symm, mul_one, zero_add]
      all_goals first | ring1 | linear_combination (2 : ℂ) * hs
    · cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [hzf, hzt]

/-! ### Controlled-`R_z` decomposition (`main.tex:752, 1282-1312`) -/

/-- Multi-controlled-NOT (`C^m_r X`) gate on `m` control qubits and `1` target qubit, flipping
the target iff the `m` control qubits are in basis state `r`. -/
noncomputable def multiCtrlNotGate {m : ℕ} (r : Fin m → Bool) : Gate (m + 1) :=
  multiplexor (fun c ↦ if c = r then Gate.not else 1)

/-- Controlled-`R_z(α)` gate on `m` control qubits and `1` target qubit, applying `R_z(α)` iff
the `m` control qubits are in basis state `r`. -/
noncomputable def multiCtrlRotZGate {m : ℕ} (r : Fin m → Bool) (α : ℝ) : Gate (m + 1) :=
  multiplexor (fun c ↦ if c = r then rotZ α else 1)

/-- Matrix entry formula for `multiCtrlRotZGate`. -/
theorem multiCtrlRotZGate_apply {m : ℕ} (r : Fin m → Bool) (α : ℝ) (y x : Fin (m + 1) → Bool) :
    (multiCtrlRotZGate r α).1 y x =
      if (splitAddEquiv m 1 y).1 = (splitAddEquiv m 1 x).1 then
        (if (splitAddEquiv m 1 x).1 = r then rotZ α else 1).1
          (splitAddEquiv m 1 y).2 (splitAddEquiv m 1 x).2
      else 0 := by
  exact multiplexor_apply _ y x

/-- **Controlled-`R_z` decomposition** (`main.tex:752, 1282-1312`):
Any `m`-controlled-`R_z(α)` gate decomposes into two single-qubit `R_z(±α/2)` gates on the target
and two `(m + 1)`-qubit multi-controlled-NOT gates. -/
theorem controlledRotZ_decomp {m : ℕ} (r : Fin m → Bool) (α : ℝ) :
    multiCtrlRotZGate r α =
      multiCtrlNotGate r *
        (placedSingle (rotZ (-α / 2)) (Fin.last m)).matrix *
        multiCtrlNotGate r *
        (placedSingle (rotZ (α / 2)) (Fin.last m)).matrix := by
  have hsingle : ∀ θ : ℝ,
      (placedSingle (rotZ θ) (Fin.last m)).matrix =
        multiplexor (fun _ : Fin m → Bool ↦ rotZ θ) := by
    intro θ
    apply Subtype.ext; ext y x
    rw [placedSingle_matrix_apply, multiplexor_apply]
    have hcond : (∀ j : Fin (m + 1), j ≠ Fin.last m → y j = x j) ↔
        (splitAddEquiv m 1 y).1 = (splitAddEquiv m 1 x).1 := by
      constructor
      · intro h; funext i
        rw [splitAddEquiv_apply_fst, splitAddEquiv_apply_fst]
        apply h (Fin.castAdd 1 i)
        intro heq; have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_last] at hv; omega
      · intro h j
        refine Fin.lastCases (fun hj ↦ absurd rfl hj) (fun i _ ↦ ?_) j
        have hi := congrFun h i
        rw [splitAddEquiv_apply_fst, splitAddEquiv_apply_fst] at hi
        exact hi
    have hyb : (splitAddEquiv m 1 y).2 = fun _ ↦ y (Fin.last m) :=
      funext fun a ↦ by fin_cases a; simp [splitAddEquiv_apply_snd]; rfl
    have hxb : (splitAddEquiv m 1 x).2 = fun _ ↦ x (Fin.last m) :=
      funext fun a ↦ by fin_cases a; simp [splitAddEquiv_apply_snd]; rfl
    by_cases htop : (splitAddEquiv m 1 y).1 = (splitAddEquiv m 1 x).1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr htop)),
        ite_eq_left_of_eq_true _ _ (eq_true htop), hyb, hxb]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp htop)),
        ite_eq_right_of_eq_false _ _ (eq_false htop)]
  rw [hsingle (-α / 2), hsingle (α / 2), multiCtrlRotZGate, multiCtrlNotGate,
    multiplexor_mul, multiplexor_mul, multiplexor_mul]
  congr 1; funext c
  by_cases hc : c = r
  · simp only [hc, ↓reduceIte]
    rw [not_mul_rotZ_mul_not, rotZ_mul]
    congr 1; ring
  · simp only [hc, ↓reduceIte, one_mul, mul_one, rotZ_mul]
    have : -α / 2 + α / 2 = 0 := by ring
    rw [this, rotZ_zero]

/-! ### Clean-ancilla linear-depth synthesis of multi-controlled `R_z` + phase layers -/

/-- Auxiliary prefix-AND Toffoli step on `2 * m` qubits (`m ≥ 2`): controls `0 .. m-1`,
target `m`, clean ancillas `m+1 .. 2m-1`. -/
noncomputable def prefixAndToffoliStep (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < m - 1) :
    Circuit (2 * m) :=
  if h0 : j = 0 then
    reindexCircuit
      (wire3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 1, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
      toffoliElementaryCircuit
  else
    reindexCircuit
      (wire3 ⟨m + j, by omega⟩ ⟨j + 1, by omega⟩ ⟨m + 1 + j, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega))
      toffoliElementaryCircuit

/-- Forward cascade of `k` compiled Toffolis computing prefix ANDs into ancillas. -/
noncomputable def prefixAndForwardAux (m : ℕ) (hm : 2 ≤ m) :
    (k : ℕ) → k ≤ m - 1 → Circuit (2 * m)
  | 0, _ => []
  | k + 1, hk =>
    prefixAndForwardAux m hm k (by omega) ++ prefixAndToffoliStep m hm k (by omega)

/-- Reverse cascade of `k` compiled Toffolis uncomputing ancillas back to `|0⟩`. -/
noncomputable def prefixAndReverseAux (m : ℕ) (hm : 2 ≤ m) :
    (k : ℕ) → k ≤ m - 1 → Circuit (2 * m)
  | 0, _ => []
  | k + 1, hk =>
    prefixAndToffoliStep m hm k (by omega) ++ prefixAndReverseAux m hm k (by omega)

/-- Single-qubit `X` gates flipping control qubits `i < m` where `r i = false`. -/
noncomputable def ctrlFlipLayer (m : ℕ) (r : Fin m → Bool) : Circuit (2 * m) :=
  (List.finRange m).flatMap fun i ↦
    if r i then [] else [placedSingle Gate.not ⟨i.val, by omega⟩]

/-- Two-qubit elementary circuit implementing `controlled-(R_z(α))` from control wire `c`
to target wire `t`. -/
noncomputable def ctrlRotZ2Circuit {q : ℕ} (c t : Fin q) (h : c ≠ t) (α : ℝ) : Circuit q :=
  [ placedSingle (rotZ (α / 2)) t,
    placedCnot c t h,
    placedSingle (rotZ (-α / 2)) t,
    placedCnot c t h ]

/-- Complete `{1-qubit, CNOT}` circuit on `2 * m` qubits (`m ≥ 1`) implementing a spectrum
selection + phase injection layer on the clean-ancilla subspace. -/
noncomputable def multiCtrlRotZPhaseCircuit (m : ℕ) (hm : 1 ≤ m) (r : Fin m → Bool)
    (α φ : ℝ) : Circuit (2 * m) :=
  if h2 : 2 ≤ m then
    let flips := ctrlFlipLayer m r
    let fwd := prefixAndForwardAux m h2 (m - 1) le_rfl
    let rev := prefixAndReverseAux m h2 (m - 1) le_rfl
    let anc : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let tgt : Fin (2 * m) := ⟨m, by omega⟩
    let hne : anc ≠ tgt := by intro h; have hv := congrArg Fin.val h; dsimp [anc, tgt] at hv; omega
    flips ++ fwd ++ ctrlRotZ2Circuit anc tgt hne α ++ [placedSingle (phaseGate φ) anc] ++
      rev ++ flips
  else
    let flips := ctrlFlipLayer m r
    let ctrl : Fin (2 * m) := ⟨0, by omega⟩
    let tgt : Fin (2 * m) := ⟨m, by omega⟩
    let hne : ctrl ≠ tgt := by
      intro h; have hv := congrArg Fin.val h; dsimp [ctrl, tgt] at hv; omega
    flips ++ ctrlRotZ2Circuit ctrl tgt hne α ++ [placedSingle (phaseGate φ) ctrl] ++ flips

/-- Complete `{1-qubit, CNOT}` circuit on `2 * m` qubits (`m ≥ 1`) implementing the padding
layer (`main.tex:953`) on the clean-ancilla subspace. -/
noncomputable def paddingElementaryCircuit (m : ℕ) (hm : 1 ≤ m) : Circuit (2 * m) :=
  let r0 : Fin m → Bool := fun _ ↦ false
  if h2 : 2 ≤ m then
    let flips := ctrlFlipLayer m r0
    let fwd := prefixAndForwardAux m h2 (m - 1) le_rfl
    let rev := prefixAndReverseAux m h2 (m - 1) le_rfl
    let anc : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let tgt : Fin (2 * m) := ⟨m, by omega⟩
    let hne : anc ≠ tgt := by intro h; have hv := congrArg Fin.val h; dsimp [anc, tgt] at hv; omega
    flips ++ fwd ++ [placedCnot anc tgt hne] ++ rev ++ flips
  else
    let flips := ctrlFlipLayer m r0
    let ctrl : Fin (2 * m) := ⟨0, by omega⟩
    let tgt : Fin (2 * m) := ⟨m, by omega⟩
    let hne : ctrl ≠ tgt := by
      intro h; have hv := congrArg Fin.val h; dsimp [ctrl, tgt] at hv; omega
    flips ++ [placedCnot ctrl tgt hne] ++ flips

private lemma ctrlFlipLayer_isOver (m : ℕ) (r : Fin m → Bool) :
    (ctrlFlipLayer m r).IsOver elementaryGateSet := by
  intro g hg
  simp only [ctrlFlipLayer, List.mem_flatMap] at hg
  rcases hg with ⟨i, _, hi⟩
  split_ifs at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; simp

private lemma length_ctrlFlipLayer_le (m : ℕ) (r : Fin m → Bool) :
    (ctrlFlipLayer m r).length ≤ m := by
  unfold ctrlFlipLayer
  have h1 : ∀ L : List (Fin m),
      (L.flatMap fun i : Fin m ↦
        if r i then ([] : Circuit (2 * m))
        else [placedSingle Gate.not ⟨i.val, by omega⟩]).length ≤ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : (if r a then ([] : Circuit (2 * m))
          else [placedSingle Gate.not ⟨a.val, by omega⟩]).length ≤ 1 := by
        split_ifs <;> simp
      omega
  simpa using h1 (List.finRange m)

private lemma prefixAndToffoliStep_isOver (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < m - 1) :
    (prefixAndToffoliStep m hm j hj).IsOver elementaryGateSet := by
  unfold prefixAndToffoliStep
  split_ifs <;> exact isOver_reindexCircuit _ toffoliElementaryCircuit_isOver

private lemma length_prefixAndToffoliStep (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < m - 1) :
    (prefixAndToffoliStep m hm j hj).length = 15 := by
  unfold prefixAndToffoliStep
  split_ifs <;> simp

private lemma prefixAndForwardAux_isOver (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1) :
    (prefixAndForwardAux m hm k hk).IsOver elementaryGateSet := by
  induction k with
  | zero => intro g hg; simp [prefixAndForwardAux] at hg
  | succ k ih =>
    exact isOver_append (ih (by omega)) (prefixAndToffoliStep_isOver m hm k (by omega))

private lemma length_prefixAndForwardAux (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1) :
    (prefixAndForwardAux m hm k hk).length = 15 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixAndForwardAux, List.length_append, ih (by omega),
      length_prefixAndToffoliStep]
    omega

private lemma prefixAndReverseAux_isOver (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1) :
    (prefixAndReverseAux m hm k hk).IsOver elementaryGateSet := by
  induction k with
  | zero => intro g hg; simp [prefixAndReverseAux] at hg
  | succ k ih =>
    exact isOver_append (prefixAndToffoliStep_isOver m hm k (by omega)) (ih (by omega))

private lemma length_prefixAndReverseAux (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1) :
    (prefixAndReverseAux m hm k hk).length = 15 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixAndReverseAux, List.length_append, ih (by omega),
      length_prefixAndToffoliStep]
    omega

private lemma ctrlRotZ2Circuit_isOver {q : ℕ} (c t : Fin q) (h : c ≠ t) (α : ℝ) :
    (ctrlRotZ2Circuit c t h α).IsOver elementaryGateSet := by
  intro g hg
  simp only [ctrlRotZ2Circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

/-- `multiCtrlRotZPhaseCircuit` uses only elementary `{1-qubit, CNOT}` gates. -/
theorem multiCtrlRotZPhaseCircuit_isOver (m : ℕ) (hm : 1 ≤ m) (r : Fin m → Bool) (α φ : ℝ) :
    (multiCtrlRotZPhaseCircuit m hm r α φ).IsOver elementaryGateSet := by
  unfold multiCtrlRotZPhaseCircuit
  split_ifs with h2
  · exact isOver_append (isOver_append (isOver_append (isOver_append
      (isOver_append (ctrlFlipLayer_isOver m r) (prefixAndForwardAux_isOver m h2 _ _))
      (ctrlRotZ2Circuit_isOver _ _ _ _))
      (isOver_elementary_placedSingle _ _))
      (prefixAndReverseAux_isOver m h2 _ _))
      (ctrlFlipLayer_isOver m r)
  · exact isOver_append (isOver_append
      (isOver_append (ctrlFlipLayer_isOver m r) (ctrlRotZ2Circuit_isOver _ _ _ _))
      (isOver_elementary_placedSingle _ _))
      (ctrlFlipLayer_isOver m r)

/-- Elementary gate count (hence layered depth) of `multiCtrlRotZPhaseCircuit` is `≤ 32 * m + 5`. -/
theorem length_multiCtrlRotZPhaseCircuit_le (m : ℕ) (hm : 1 ≤ m) (r : Fin m → Bool) (α φ : ℝ) :
    (multiCtrlRotZPhaseCircuit m hm r α φ).length ≤ 32 * m + 5 := by
  unfold multiCtrlRotZPhaseCircuit
  have hfl := length_ctrlFlipLayer_le m r
  split_ifs with h2
  · simp only [List.length_append, length_prefixAndForwardAux, length_prefixAndReverseAux,
      ctrlRotZ2Circuit, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, ctrlRotZ2Circuit, List.length_cons, List.length_nil]
    omega

/-- `paddingElementaryCircuit` uses only elementary `{1-qubit, CNOT}` gates. -/
theorem paddingElementaryCircuit_isOver (m : ℕ) (hm : 1 ≤ m) :
    (paddingElementaryCircuit m hm).IsOver elementaryGateSet := by
  unfold paddingElementaryCircuit
  split_ifs with h2
  · exact isOver_append (isOver_append (isOver_append
      (isOver_append (ctrlFlipLayer_isOver m _) (prefixAndForwardAux_isOver m h2 _ _))
      (isOver_elementary_placedCnot _ _ _))
      (prefixAndReverseAux_isOver m h2 _ _))
      (ctrlFlipLayer_isOver m _)
  · exact isOver_append
      (isOver_append (ctrlFlipLayer_isOver m _) (isOver_elementary_placedCnot _ _ _))
      (ctrlFlipLayer_isOver m _)

/-- Elementary gate count (hence layered depth) of `paddingElementaryCircuit` is `≤ 32 * m + 1`. -/
theorem length_paddingElementaryCircuit_le (m : ℕ) (hm : 1 ≤ m) :
    (paddingElementaryCircuit m hm).length ≤ 32 * m + 1 := by
  unfold paddingElementaryCircuit
  have hfl := length_ctrlFlipLayer_le m (fun _ ↦ false)
  split_ifs with h2
  · simp only [List.length_append, length_prefixAndForwardAux, length_prefixAndReverseAux,
      List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma eval_reindex_toffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin n → Bool) :
    (reindexCircuit (wire3 c₁ c₂ t h12 h1t h2t) toffoliElementaryCircuit).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  have hmat : (reindexCircuit (wire3 c₁ c₂ t h12 h1t h2t) toffoliElementaryCircuit).matrix =
      (placedToffoli c₁ c₂ t h12 h1t h2t).matrix := by
    rw [matrix_reindexCircuit, toffoliElementaryCircuit_matrix, placedToffoli_matrix]
  change unitaryEquiv _ (ket x) = _
  rw [hmat]
  exact placedToffoli_eval_ket c₁ c₂ t h12 h1t h2t x

private lemma ctrlFlipLayer_eval_ket (m : ℕ) (r : Fin m → Bool) (x : Fin (2 * m) → Bool) :
    (ctrlFlipLayer m r).eval (ket x) =
      ket (fun i : Fin (2 * m) ↦
        if hi : i.val < m then (x i == r ⟨i.val, hi⟩) else x i) := by
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      ∀ (y : Fin (2 * m) → Bool),
        Circuit.eval (L.flatMap fun i : Fin m ↦
          if r i then [] else [placedSingle Gate.not ⟨i.val, by omega⟩]) (ket y) =
        ket (fun j : Fin (2 * m) ↦
          if hj : j.val < m then
            if (⟨j.val, hj⟩ : Fin m) ∈ L then (y j == r ⟨j.val, hj⟩) else y j
          else y j) := by
    intro L
    induction L with
    | nil =>
      intro _ y
      simp only [List.flatMap_nil, Circuit.eval_nil, List.not_mem_nil, ↓reduceIte, dite_eq_ite,
        ite_self]
    | cons a L ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨haL, hLnd⟩
      simp only [List.flatMap_cons, Circuit.eval_append]
      by_cases hra : r a = true
      · simp only [hra, ↓reduceIte, Circuit.eval_nil]
        rw [ih hLnd y]
        congr 1; funext j
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte, List.mem_cons]
          by_cases hja : (⟨j.val, hj⟩ : Fin m) = a
          · simp only [hja, haL, true_or, ↓reduceIte, hra]
            cases y j <;> rfl
          · simp [hja]
        · simp [hj]
      · have hraf : r a = false := Bool.eq_false_iff.mpr hra
        simp only [hraf, Bool.false_eq_true, ↓reduceIte, Circuit.eval_cons, Circuit.eval_nil,
          placedSingle_not_eval_ket]
        rw [ih hLnd _]
        congr 1; funext j
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte, List.mem_cons]
          by_cases hja : (⟨j.val, hj⟩ : Fin m) = a
          · have hjeq : j = ⟨a.val, by omega⟩ :=
              Fin.ext (show j.val = a.val from congrArg Fin.val hja)
            simp only [haL, true_or, ↓reduceIte, hraf, hjeq, Function.update_self]
            cases y ⟨a.val, by omega⟩ <;> rfl
          · have hjne : j ≠ ⟨a.val, by omega⟩ := fun h ↦
              hja (Fin.ext (show j.val = a.val from congrArg Fin.val h))
            simp [hja, Function.update_of_ne hjne]
        · have hjne : j ≠ ⟨a.val, by omega⟩ := fun h ↦ by
            have hv : j.val = a.val := congrArg Fin.val h
            omega
          simp [hj, Function.update_of_ne hjne]
  rw [ctrlFlipLayer, hgen (List.finRange m) (List.nodup_finRange m) x]
  congr 1; funext j
  by_cases hj : j.val < m
  · simp [hj, List.mem_finRange]
  · simp [hj]

private def prefixAllTrue (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ) (hk : k < m) : Bool :=
  (List.finRange (k + 1)).all (fun i ↦ y ⟨i.val, by omega⟩)

private lemma prefixAllTrue_zero (m : ℕ) (y : Fin (2 * m) → Bool) (h0 : 0 < m) :
    prefixAllTrue m y 0 h0 = y ⟨0, by omega⟩ := by
  simp [prefixAllTrue, List.finRange_succ]

private lemma prefixAllTrue_succ (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ) (hk : k + 1 < m) :
    prefixAllTrue m y (k + 1) hk = (prefixAllTrue m y k (by omega) && y ⟨k + 1, by omega⟩) := by
  unfold prefixAllTrue
  rw [List.finRange_succ_last, List.all_append]
  simp [List.all_map, Function.comp_def]

private lemma prefixAllTrue_eq_decide (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ) (hk : k < m) :
    prefixAllTrue m y k hk = decide (∀ i : Fin (k + 1), y ⟨i.val, by omega⟩ = true) := by
  apply Bool.eq_iff_iff.mpr
  simp [prefixAllTrue, List.all_eq_true, List.mem_finRange]

private def prefixAncState (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ) (_hk : k ≤ m - 1) :
    Fin (2 * m) → Bool :=
  fun i ↦
    if h1 : m + 1 ≤ i.val ∧ i.val < m + 1 + k then
      prefixAllTrue m y (i.val - m) (by omega)
    else y i

private lemma prefixAncState_eq_of_mem (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ) (hk : k ≤ m - 1)
    (i : Fin (2 * m)) (h : m + 1 ≤ i.val ∧ i.val < m + 1 + k) :
    prefixAncState m y k hk i = prefixAllTrue m y (i.val - m) (by omega) := by
  simp only [prefixAncState, h, and_self, ↓reduceDIte]

private lemma prefixAncState_eq_of_not_mem (m : ℕ) (y : Fin (2 * m) → Bool) (k : ℕ)
    (hk : k ≤ m - 1) (i : Fin (2 * m)) (h : ¬(m + 1 ≤ i.val ∧ i.val < m + 1 + k)) :
    prefixAncState m y k hk i = y i := by
  simp only [prefixAncState, h, ↓reduceDIte]

private lemma prefixAndForwardAux_eval_ket (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1)
    (y : Fin (2 * m) → Bool) (hanc : ∀ i : Fin (2 * m), m + 1 ≤ i.val → y i = false) :
    (prefixAndForwardAux m hm k hk).eval (ket y) = ket (prefixAncState m y k hk) := by
  induction k with
  | zero =>
    simp only [prefixAndForwardAux, Circuit.eval_nil]
    congr 1; funext i
    exact (prefixAncState_eq_of_not_mem m y 0 hk i (by omega)).symm
  | succ k ih =>
    simp only [prefixAndForwardAux, Circuit.eval_append, ih (by omega)]
    unfold prefixAndToffoliStep
    split_ifs with h0
    · subst h0
      rw [eval_reindex_toffoli]
      congr 1; funext i
      by_cases hi : i = ⟨m + 1, by omega⟩
      · subst hi
        rw [Function.update_self,
          prefixAncState_eq_of_not_mem m y 0 (by omega) ⟨m + 1, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_not_mem m y 0 (by omega) ⟨0, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_not_mem m y 0 (by omega) ⟨1, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_mem m y 1 hk ⟨m + 1, by omega⟩ (by dsimp; omega),
          hanc ⟨m + 1, by omega⟩ (by dsimp; omega), Bool.false_xor]
        have heq : prefixAllTrue m y (m + 1 - m) (by omega) =
            prefixAllTrue m y 1 (by omega) := by congr 1; omega
        rw [heq, prefixAllTrue_succ, prefixAllTrue_zero]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ m + 1 := fun h ↦ hi (Fin.ext h)
        rw [prefixAncState_eq_of_not_mem m y 0 (by omega) i (by omega),
          prefixAncState_eq_of_not_mem m y 1 hk i (by omega)]
    · rw [eval_reindex_toffoli]
      congr 1; funext i
      by_cases hi : i = ⟨m + 1 + k, by omega⟩
      · subst hi
        rw [Function.update_self,
          prefixAncState_eq_of_not_mem m y k (by omega) ⟨m + 1 + k, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_mem m y k (by omega) ⟨m + k, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_not_mem m y k (by omega) ⟨k + 1, by omega⟩ (by dsimp; omega),
          prefixAncState_eq_of_mem m y (k + 1) hk ⟨m + 1 + k, by omega⟩ (by dsimp; omega),
          hanc ⟨m + 1 + k, by omega⟩ (by dsimp; omega), Bool.false_xor]
        have heq : prefixAllTrue m y (m + 1 + k - m) (by omega) =
            prefixAllTrue m y (k + 1) (by omega) := by congr 1; omega
        have heq0 : prefixAllTrue m y (m + k - m) (by omega) =
            prefixAllTrue m y k (by omega) := by congr 1; omega
        rw [heq, heq0, prefixAllTrue_succ]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ m + 1 + k := fun h ↦ hi (Fin.ext h)
        by_cases hc : m + 1 ≤ i.val ∧ i.val < m + 1 + k
        · rw [prefixAncState_eq_of_mem m y k (by omega) i hc,
            prefixAncState_eq_of_mem m y (k + 1) hk i (by omega)]
        · rw [prefixAncState_eq_of_not_mem m y k (by omega) i hc,
            prefixAncState_eq_of_not_mem m y (k + 1) hk i (by omega)]

private lemma prefixAndReverseAux_eval_ket (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1)
    (y : Fin (2 * m) → Bool) (hanc : ∀ i : Fin (2 * m), m + 1 ≤ i.val → y i = false) :
    (prefixAndReverseAux m hm k hk).eval (ket (prefixAncState m y k hk)) = ket y := by
  induction k with
  | zero =>
    simp only [prefixAndReverseAux, Circuit.eval_nil]
    congr 1; funext i
    exact prefixAncState_eq_of_not_mem m y 0 hk i (by omega)
  | succ k ih =>
    simp only [prefixAndReverseAux, Circuit.eval_append]
    have hstep : (prefixAndToffoliStep m hm k (by omega)).eval
        (ket (prefixAncState m y (k + 1) hk)) = ket (prefixAncState m y k (by omega)) := by
      unfold prefixAndToffoliStep
      split_ifs with h0
      · subst h0
        rw [eval_reindex_toffoli]
        congr 1; funext i
        by_cases hi : i = ⟨m + 1, by omega⟩
        · subst hi
          rw [Function.update_self,
            prefixAncState_eq_of_mem m y 1 hk ⟨m + 1, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_not_mem m y 1 hk ⟨0, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_not_mem m y 1 hk ⟨1, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_not_mem m y 0 (by omega) ⟨m + 1, by omega⟩ (by dsimp; omega),
            hanc ⟨m + 1, by omega⟩ (by dsimp; omega)]
          have heq : prefixAllTrue m y (m + 1 - m) (by omega) =
              prefixAllTrue m y 1 (by omega) := by congr 1; omega
          rw [heq, prefixAllTrue_succ, prefixAllTrue_zero, Bool.xor_self]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ m + 1 := fun h ↦ hi (Fin.ext h)
          rw [prefixAncState_eq_of_not_mem m y 1 hk i (by omega),
            prefixAncState_eq_of_not_mem m y 0 (by omega) i (by omega)]
      · rw [eval_reindex_toffoli]
        congr 1; funext i
        by_cases hi : i = ⟨m + 1 + k, by omega⟩
        · subst hi
          rw [Function.update_self,
            prefixAncState_eq_of_mem m y (k + 1) hk ⟨m + 1 + k, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_mem m y (k + 1) hk ⟨m + k, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_not_mem m y (k + 1) hk ⟨k + 1, by omega⟩ (by dsimp; omega),
            prefixAncState_eq_of_not_mem m y k (by omega) ⟨m + 1 + k, by omega⟩ (by dsimp; omega),
            hanc ⟨m + 1 + k, by omega⟩ (by dsimp; omega)]
          have heq : prefixAllTrue m y (m + 1 + k - m) (by omega) =
              prefixAllTrue m y (k + 1) (by omega) := by congr 1; omega
          have heq0 : prefixAllTrue m y (m + k - m) (by omega) =
              prefixAllTrue m y k (by omega) := by congr 1; omega
          rw [heq, heq0, prefixAllTrue_succ, Bool.xor_self]
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ m + 1 + k := fun h ↦ hi (Fin.ext h)
          by_cases hc : m + 1 ≤ i.val ∧ i.val < m + 1 + k
          · rw [prefixAncState_eq_of_mem m y (k + 1) hk i (by omega),
              prefixAncState_eq_of_mem m y k (by omega) i hc]
          · rw [prefixAncState_eq_of_not_mem m y (k + 1) hk i (by omega),
              prefixAncState_eq_of_not_mem m y k (by omega) i hc]
    rw [hstep]
    exact ih (by omega)

private lemma ctrlRotZ2Circuit_eval_ket {q : ℕ} (c t : Fin q) (h : c ≠ t) (α : ℝ)
    (x : Fin q → Bool) :
    (ctrlRotZ2Circuit c t h α).eval (ket x) =
      (if x c then (if x t then Complex.exp (Complex.I * (α / 2 : ℝ))
        else Complex.exp (-Complex.I * (α / 2 : ℝ))) else 1) • ket x := by
  simp only [ctrlRotZ2Circuit, Circuit.eval_cons, Circuit.eval_nil, placedSingle_rotZ_eval_ket,
    LinearIsometryEquiv.map_smul, placedCnot_eval_ket, smul_smul, Function.update_self,
    Function.update_of_ne h]
  have hinv : Function.update (Function.update x t (x t ^^ x c)) t
      ((x t ^^ x c) ^^ x c) = x := by
    funext j
    by_cases hjt : j = t
    · subst hjt; simp [Function.update]
    · simp [Function.update, hjt]
  rw [hinv]
  congr 1
  cases x c <;> cases x t <;>
    simp only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_eq_true,
      ↓reduceIte, ← Complex.exp_add]
  · rw [← Complex.exp_zero]; congr 1; push_cast; ring
  · rw [← Complex.exp_zero]; congr 1; push_cast; ring
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Embed an `(m + 1)`-qubit computational basis state `(c, t)` into `2 * m` qubits by padding
the `m - 1` clean ancillas `m + 1 .. 2 * m - 1` with `false`. -/
def padCleanAncilla (m : ℕ) (c : Fin m → Bool) (t : Bool) : Fin (2 * m) → Bool :=
  fun i ↦
    if h1 : i.val < m then c ⟨i.val, h1⟩
    else if i.val = m then t
    else false

/-- Control-register bit (`i < m`) of `padCleanAncilla`. -/
@[simp] theorem padCleanAncilla_ctrl (m : ℕ) (c : Fin m → Bool) (t : Bool)
    (i : Fin (2 * m)) (hi : i.val < m) :
    padCleanAncilla m c t i = c ⟨i.val, hi⟩ := by
  simp only [padCleanAncilla, hi, ↓reduceDIte]

/-- Target-qubit bit (`i = m`) of `padCleanAncilla`. -/
@[simp] theorem padCleanAncilla_tgt (m : ℕ) (hm : 1 ≤ m) (c : Fin m → Bool) (t : Bool) :
    padCleanAncilla m c t ⟨m, by omega⟩ = t := by
  simp [padCleanAncilla]

/-- Ancilla-register bit (`m < i`) of `padCleanAncilla`. -/
@[simp] theorem padCleanAncilla_anc (m : ℕ) (c : Fin m → Bool) (t : Bool)
    (i : Fin (2 * m)) (hi : m < i.val) :
    padCleanAncilla m c t i = false := by
  simp only [padCleanAncilla, show ¬i.val < m by omega, show i.val ≠ m by omega,
    ↓reduceDIte, ↓reduceIte]

/-- Exact action of `multiCtrlRotZPhaseCircuit` on any state with clean ancillas in `|0⟩`:
applies `e^{i φ} R_z(α)` to target bit `t` iff `c = r`, leaving all ancillas in `|0⟩`. -/
theorem multiCtrlRotZPhaseCircuit_eval_ket (m : ℕ) (hm : 1 ≤ m) (r : Fin m → Bool)
    (α φ : ℝ) (c : Fin m → Bool) (t : Bool) :
    (multiCtrlRotZPhaseCircuit m hm r α φ).eval (ket (padCleanAncilla m c t)) =
      (if c = r then
          Complex.exp (Complex.I * (φ : ℂ)) *
            (if t then Complex.exp (Complex.I * (α / 2 : ℝ))
              else Complex.exp (-Complex.I * (α / 2 : ℝ)))
        else 1) • ket (padCleanAncilla m c t) := by
  let x0 := padCleanAncilla m c t
  let y0 : Fin (2 * m) → Bool :=
    fun i ↦ if hi : i.val < m then (x0 i == r ⟨i.val, hi⟩) else x0 i
  have hy0_anc : ∀ i : Fin (2 * m), m + 1 ≤ i.val → y0 i = false := by
    intro i hi
    simp only [y0, x0, padCleanAncilla, show ¬i.val < m by omega, show i.val ≠ m by omega,
      ↓reduceDIte, ↓reduceIte]
  have hy0_tgt : y0 ⟨m, by omega⟩ = t := by
    simp [y0, x0, padCleanAncilla]
  have hy0_flip : (ctrlFlipLayer m r).eval (ket y0) = ket x0 := by
    rw [ctrlFlipLayer_eval_ket]
    congr 1; funext i
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte, y0]
      cases x0 i <;> cases r ⟨i.val, hi⟩ <;> rfl
    · simp [y0, hi]
  unfold multiCtrlRotZPhaseCircuit
  by_cases h2 : 2 ≤ m
  · simp only [h2, ↓reduceDIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [ctrlFlipLayer_eval_ket]
    have hEqY : (fun i : Fin (2 * m) ↦ if hi : i.val < m then (x0 i == r ⟨i.val, hi⟩) else x0 i) =
        y0 := rfl
    rw [hEqY, prefixAndForwardAux_eval_ket m h2 (m - 1) le_rfl y0 hy0_anc,
      ctrlRotZ2Circuit_eval_ket, LinearIsometryEquiv.map_smul, placedSingle_phaseGate_eval_ket,
      smul_smul, LinearIsometryEquiv.map_smul, prefixAndReverseAux_eval_ket m h2 (m - 1) le_rfl y0
        hy0_anc, LinearIsometryEquiv.map_smul, hy0_flip]
    congr 1
    have hanc_bit : prefixAncState m y0 (m - 1) le_rfl ⟨2 * m - 1, by omega⟩ = decide (c = r) := by
      rw [prefixAncState_eq_of_mem m y0 (m - 1) le_rfl ⟨2 * m - 1, by omega⟩ (by dsimp; omega)]
      have heq : prefixAllTrue m y0 (2 * m - 1 - m) (by omega) =
          prefixAllTrue m y0 (m - 1) (by omega) := by congr 1; omega
      rw [heq, prefixAllTrue_eq_decide]
      simp only [decide_eq_decide]
      constructor
      · intro h; funext i
        have hi := h ⟨i.val, by omega⟩
        simp only [y0, x0, padCleanAncilla, i.isLt, ↓reduceDIte, beq_iff_eq] at hi
        exact hi
      · intro h i
        simp only [y0, x0, padCleanAncilla, show i.val < m by omega, ↓reduceDIte, beq_iff_eq]
        exact congrFun h ⟨i.val, by omega⟩
    have htgt_bit : prefixAncState m y0 (m - 1) le_rfl ⟨m, by omega⟩ = t := by
      rw [prefixAncState_eq_of_not_mem m y0 (m - 1) le_rfl ⟨m, by omega⟩ (by dsimp; omega), hy0_tgt]
    rw [hanc_bit, htgt_bit]
    by_cases hcr : c = r <;> simp [hcr, mul_comm]
  · simp only [h2, ↓reduceDIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [ctrlFlipLayer_eval_ket]
    have hEqY : (fun i : Fin (2 * m) ↦ if hi : i.val < m then (x0 i == r ⟨i.val, hi⟩) else x0 i) =
        y0 := rfl
    rw [hEqY, ctrlRotZ2Circuit_eval_ket, LinearIsometryEquiv.map_smul,
      placedSingle_phaseGate_eval_ket, smul_smul, LinearIsometryEquiv.map_smul, hy0_flip]
    congr 1
    have hctrl_bit : y0 ⟨0, by omega⟩ = decide (c = r) := by
      simp only [y0, x0, padCleanAncilla, show 0 < m by omega, ↓reduceDIte]
      by_cases hcr : c = r
      · simp [hcr]
      · simp only [hcr, decide_false, beq_eq_false_iff_ne]
        intro h0; apply hcr; funext i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi0]; exact h0
    rw [hctrl_bit, hy0_tgt]
    by_cases hcr : c = r <;> simp [hcr, mul_comm]

/-- Exact action of `paddingElementaryCircuit` on any state with clean ancillas in `|0⟩`:
flips target bit `t` iff all `m` control bits are `false`, leaving all ancillas in `|0⟩`. -/
theorem paddingElementaryCircuit_eval_ket (m : ℕ) (hm : 1 ≤ m) (c : Fin m → Bool) (t : Bool) :
    (paddingElementaryCircuit m hm).eval (ket (padCleanAncilla m c t)) =
      ket (padCleanAncilla m c (if c = fun _ ↦ false then !t else t)) := by
  let r0 : Fin m → Bool := fun _ ↦ false
  let x0 := padCleanAncilla m c t
  let y0 : Fin (2 * m) → Bool :=
    fun i ↦ if hi : i.val < m then (x0 i == r0 ⟨i.val, hi⟩) else x0 i
  let t' := if c = r0 then !t else t
  let x1 := padCleanAncilla m c t'
  let y1 : Fin (2 * m) → Bool :=
    fun i ↦ if hi : i.val < m then (x1 i == r0 ⟨i.val, hi⟩) else x1 i
  have hy0_anc : ∀ i : Fin (2 * m), m + 1 ≤ i.val → y0 i = false := by
    intro i hi
    simp only [y0, x0, padCleanAncilla, show ¬i.val < m by omega, show i.val ≠ m by omega,
      ↓reduceDIte, ↓reduceIte]
  have hy1_anc : ∀ i : Fin (2 * m), m + 1 ≤ i.val → y1 i = false := by
    intro i hi
    simp only [y1, x1, padCleanAncilla, show ¬i.val < m by omega, show i.val ≠ m by omega,
      ↓reduceDIte, ↓reduceIte]
  have hy1_eq : y1 = Function.update y0 ⟨m, by omega⟩ t' := by
    funext i
    by_cases him : i = ⟨m, by omega⟩
    · subst him; simp [y1, x1, padCleanAncilla]
    · rw [Function.update_of_ne him]
      have hne : i.val ≠ m := fun h ↦ him (Fin.ext h)
      by_cases hi : i.val < m
      · simp [y1, y0, x1, x0, padCleanAncilla, hi]
      · simp [y1, y0, x1, x0, padCleanAncilla, hi, hne]
  have hy1_flip : (ctrlFlipLayer m r0).eval (ket y1) = ket x1 := by
    rw [ctrlFlipLayer_eval_ket]
    congr 1; funext i
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte, y1]
      cases x1 i <;> cases r0 ⟨i.val, hi⟩ <;> rfl
    · simp [y1, hi]
  unfold paddingElementaryCircuit
  by_cases h2 : 2 ≤ m
  · simp only [h2, ↓reduceDIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [ctrlFlipLayer_eval_ket]
    have hEqY : (fun i : Fin (2 * m) ↦ if hi : i.val < m then (x0 i == r0 ⟨i.val, hi⟩) else x0 i) =
        y0 := rfl
    rw [hEqY, prefixAndForwardAux_eval_ket m h2 (m - 1) le_rfl y0 hy0_anc, placedCnot_eval_ket]
    have hupd : Function.update (prefixAncState m y0 (m - 1) le_rfl) ⟨m, by omega⟩
        (prefixAncState m y0 (m - 1) le_rfl ⟨m, by omega⟩ ^^
          prefixAncState m y0 (m - 1) le_rfl ⟨2 * m - 1, by omega⟩) =
        prefixAncState m y1 (m - 1) le_rfl := by
      have hanc_bit : prefixAncState m y0 (m - 1) le_rfl ⟨2 * m - 1, by omega⟩ =
          decide (c = r0) := by
        rw [prefixAncState_eq_of_mem m y0 (m - 1) le_rfl ⟨2 * m - 1, by omega⟩ (by dsimp; omega)]
        have heq : prefixAllTrue m y0 (2 * m - 1 - m) (by omega) =
            prefixAllTrue m y0 (m - 1) (by omega) := by congr 1; omega
        rw [heq, prefixAllTrue_eq_decide]
        simp only [decide_eq_decide]
        constructor
        · intro h; funext i
          have hi := h ⟨i.val, by omega⟩
          simp only [y0, x0, padCleanAncilla, i.isLt, ↓reduceDIte, beq_iff_eq] at hi
          exact hi
        · intro h i
          simp only [y0, x0, padCleanAncilla, show i.val < m by omega, ↓reduceDIte, beq_iff_eq]
          exact congrFun h ⟨i.val, by omega⟩
      have htgt_bit : prefixAncState m y0 (m - 1) le_rfl ⟨m, by omega⟩ = t := by
        rw [prefixAncState_eq_of_not_mem m y0 (m - 1) le_rfl ⟨m, by omega⟩ (by dsimp; omega)]
        simp [y0, x0, padCleanAncilla]
      funext i
      by_cases him : i = ⟨m, by omega⟩
      · subst him
        rw [Function.update_self, htgt_bit, hanc_bit,
          prefixAncState_eq_of_not_mem m y1 (m - 1) le_rfl ⟨m, by omega⟩ (by dsimp; omega)]
        simp only [y1, x1, padCleanAncilla, show ¬m < m by omega, ↓reduceDIte, ↓reduceIte]
        by_cases hcr : c = r0 <;> simp [t', hcr]
      · rw [Function.update_of_ne him]
        by_cases hcond : m + 1 ≤ i.val ∧ i.val < m + 1 + (m - 1)
        · rw [prefixAncState_eq_of_mem m y0 (m - 1) le_rfl i hcond,
            prefixAncState_eq_of_mem m y1 (m - 1) le_rfl i hcond]
          simp only [prefixAllTrue]
          congr 1; funext j
          have hne : (⟨j.val, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [hy1_eq, Function.update_of_ne hne]
        · rw [prefixAncState_eq_of_not_mem m y0 (m - 1) le_rfl i hcond,
            prefixAncState_eq_of_not_mem m y1 (m - 1) le_rfl i hcond,
            hy1_eq, Function.update_of_ne him]
    rw [hupd, prefixAndReverseAux_eval_ket m h2 (m - 1) le_rfl y1 hy1_anc, hy1_flip]
  · simp only [h2, ↓reduceDIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [ctrlFlipLayer_eval_ket]
    have hEqY : (fun i : Fin (2 * m) ↦ if hi : i.val < m then (x0 i == r0 ⟨i.val, hi⟩) else x0 i) =
        y0 := rfl
    rw [hEqY, placedCnot_eval_ket]
    have hupd : Function.update y0 ⟨m, by omega⟩ (y0 ⟨m, by omega⟩ ^^ y0 ⟨0, by omega⟩) = y1 := by
      rw [hy1_eq]
      congr 1
      have h0 : y0 ⟨0, by omega⟩ = decide (c = r0) := by
        simp only [y0, x0, padCleanAncilla, show 0 < m by omega, ↓reduceDIte]
        by_cases hcr : c = r0
        · simp [hcr]
        · simp only [hcr, decide_false, beq_eq_false_iff_ne]
          intro h0eq; apply hcr; funext i
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          rw [hi0]; exact h0eq
      have ht : y0 ⟨m, by omega⟩ = t := by simp [y0, x0, padCleanAncilla]
      rw [ht, h0]
      by_cases hcr : c = r0 <;> simp [t', hcr]
    rw [hupd, hy1_flip]

end Papers.arxiv_2602_09718
