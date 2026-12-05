module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19688.GQSP
public import Papers.arxiv_2604_19688.ElementaryCircuits
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled Regularization Circuit and Theorem 3 (Quantum Eigenvalue Transformation)

This module builds the explicit `(6b + 4a + 2)`-gate elementary `{NOT, CNOT, Toffoli}` circuit
`ctrlRegQCircuit b a` implementing the controlled regularization block `C(Q)` of Figure 1
(`main.tex:447-458`), and proves **Theorem 3 (Quantum eigenvalue transformation)**
(`main.tex:443-445`) along with its `O(log n)` ancilla and `O(n log n)` elementary operation
bounds.

## Main definitions

* `ctrlRegQCircuit`: explicit `(6b + 4a + 2)`-gate `{NOT, CNOT, Toffoli}` circuit implementing
  `C(Q)` with `b + a + 1` clean ancillas restored to `|0⟩`.
* `qetCounterBits`, `qetExtraAncillas`, `qetElementaryOps`: explicit resource counts for Theorem 3.

## Main results

* `ctrlRegQCircuit_length`, `ctrlRegQCircuit_elementary`, `ctrlRegQCircuit_eval_ket`: exact
  semantics and gate count of the controlled regularization circuit `C(Q)`.
* `quantum_eigenvalue_transformation_exact`, `quantum_eigenvalue_transformation`: exact and
  approximate forms of Theorem 3 (`main.tex:443-445`).
* `qetExtraAncillas_isBigO_log`, `qetElementaryOps_isBigO_mul_log`: asymptotic `O(log n)` ancilla
  and `O(n log n)` elementary operation bounds for fixed base ancilla count `a`.
-/

open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2604_19688

public section

/-! ### Explicit Elementary Circuit for Controlled Regularization Step `C(Q)` (Figure 1) -/

/-- Total qubits of the explicit elementary `C(Q)` circuit:
`1` signal qubit `s`, `b` counter qubits `C`, `a` original ancillas `O`, `b` carry ancillas, and
`a + 1` clean multi-AND ancillas (`2 * b + 2 * a + 2` total wires). -/
def regQTotalWires (b a : ℕ) : ℕ := 2 * b + 2 * a + 2

/-- Wire index of the signal qubit `s`. -/
def regQSigWire (b a : ℕ) : Fin (regQTotalWires b a) := ⟨0, by simp [regQTotalWires]⟩

/-- Wire index of counter bit `i : Fin b`. -/
def regQCounterWire (b a : ℕ) (i : Fin b) : Fin (regQTotalWires b a) :=
  ⟨1 + i.1, by simp [regQTotalWires]; omega⟩

/-- Wire index of original ancilla bit `j : Fin a`. -/
def regQAncWire (b a : ℕ) (j : Fin a) : Fin (regQTotalWires b a) :=
  ⟨1 + b + j.1, by simp [regQTotalWires]; omega⟩

/-- Wire index of carry ancilla `i : Fin b`. -/
def regQCarryWire (b a : ℕ) (i : Fin b) : Fin (regQTotalWires b a) :=
  ⟨1 + b + a + i.1, by simp [regQTotalWires]; omega⟩

/-- Wire index of multi-AND scratch ancilla `j : Fin (a + 1)` (`j = a` holds `s ∧ O = 0^a`). -/
def regQAndWire (b a : ℕ) (j : Fin (a + 1)) : Fin (regQTotalWires b a) :=
  ⟨1 + 2 * b + a + j.1, by simp [regQTotalWires]; omega⟩

/-- Pack `(s, c, o, carry, andBuf)` onto the `regQTotalWires b a` wires. -/
def packRegQState (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) : Fin (regQTotalWires b a) → Bool :=
  fun k ↦
    if h0 : k.1 = 0 then s
    else if h1 : k.1 ≤ b then c ⟨k.1 - 1, by omega⟩
    else if h2 : k.1 ≤ b + a then o ⟨k.1 - 1 - b, by omega⟩
    else if h3 : k.1 ≤ 2 * b + a then carry ⟨k.1 - 1 - b - a, by omega⟩
    else andBuf ⟨k.1 - 1 - 2 * b - a, by have hk := k.2; simp [regQTotalWires] at hk; omega⟩

private lemma packRegQState_sig (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) :
    packRegQState b a s c o carry andBuf (regQSigWire b a) = s := by
  simp [packRegQState, regQSigWire]

private lemma packRegQState_counter (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (i : Fin b) :
    packRegQState b a s c o carry andBuf (regQCounterWire b a i) = c i := by
  have h2 : 1 + i.1 ≤ b := by omega
  simp [packRegQState, regQCounterWire, h2]

private lemma packRegQState_anc (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (j : Fin a) :
    packRegQState b a s c o carry andBuf (regQAncWire b a j) = o j := by
  have h2 : ¬ (1 + b + j.1 ≤ b) := by omega
  have h3 : 1 + b + j.1 ≤ b + a := by omega
  have h4 : 1 + b + j.1 - 1 - b = j.1 := by omega
  simp [packRegQState, regQAncWire, h2, h3, h4]

private lemma packRegQState_carry (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (i : Fin b) :
    packRegQState b a s c o carry andBuf (regQCarryWire b a i) = carry i := by
  have h2 : ¬ (1 + b + a + i.1 ≤ b) := by omega
  have h3 : ¬ (1 + b + a + i.1 ≤ b + a) := by omega
  have h4 : 1 + b + a + i.1 ≤ 2 * b + a := by omega
  have h5 : 1 + b + a + i.1 - 1 - b - a = i.1 := by omega
  simp [packRegQState, regQCarryWire, h2, h3, h4, h5]

private lemma packRegQState_and (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (j : Fin (a + 1)) :
    packRegQState b a s c o carry andBuf (regQAndWire b a j) = andBuf j := by
  have h2 : ¬ (1 + 2 * b + a + j.1 ≤ b) := by omega
  have h3 : ¬ (1 + 2 * b + a + j.1 ≤ b + a) := by omega
  have h4 : ¬ (1 + 2 * b + a + j.1 ≤ 2 * b + a) := by omega
  have h5 : 1 + 2 * b + a + j.1 - 1 - 2 * b - a = j.1 := by omega
  simp [packRegQState, regQAndWire, h2, h3, h4, h5]

private lemma packRegQState_update_anc (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (j : Fin a) (v : Bool) :
    Function.update (packRegQState b a s c o carry andBuf) (regQAncWire b a j) v =
      packRegQState b a s c (Function.update o j v) carry andBuf := by
  ext k
  by_cases hjk : k = regQAncWire b a j
  · subst hjk
    rw [Function.update_self, packRegQState_anc, Function.update_self]
  · rw [Function.update_of_ne hjk]
    by_cases h0 : k.1 = 0
    · simp [packRegQState, h0]
    · by_cases h1 : k.1 ≤ b
      · simp [packRegQState, h0, h1]
      · by_cases h2 : k.1 ≤ b + a
        · have hne_idx : (⟨k.1 - 1 - b, by omega⟩ : Fin a) ≠ j := by
            intro h
            apply hjk
            apply Fin.ext
            have hv : k.1 - 1 - b = j.1 := congrArg Fin.val h
            change k.1 = 1 + b + j.1
            omega
          simp [packRegQState, h0, h1, h2, Function.update_of_ne hne_idx]
        · simp [packRegQState, h0, h1, h2]

private lemma packRegQState_update_and (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool)
    (carry : Fin b → Bool) (andBuf : Fin (a + 1) → Bool) (j : Fin (a + 1)) (v : Bool) :
    Function.update (packRegQState b a s c o carry andBuf) (regQAndWire b a j) v =
      packRegQState b a s c o carry (Function.update andBuf j v) := by
  ext k
  by_cases hjk : k = regQAndWire b a j
  · subst hjk
    rw [Function.update_self, packRegQState_and, Function.update_self]
  · rw [Function.update_of_ne hjk]
    by_cases h0 : k.1 = 0
    · simp [packRegQState, h0]
    · by_cases h1 : k.1 ≤ b
      · simp [packRegQState, h0, h1]
      · by_cases h2 : k.1 ≤ b + a
        · simp [packRegQState, h0, h1, h2]
        · by_cases h3 : k.1 ≤ 2 * b + a
          · simp [packRegQState, h0, h1, h2, h3]
          · have hne_idx :
                (⟨k.1 - 1 - 2 * b - a, by have hk := k.2; simp [regQTotalWires] at hk; omega⟩ :
                  Fin (a + 1)) ≠ j := by
              intro h
              apply hjk
              apply Fin.ext
              have hv : k.1 - 1 - 2 * b - a = j.1 := congrArg Fin.val h
              change k.1 = 1 + 2 * b + a + j.1
              omega
            simp [packRegQState, h0, h1, h2, h3, Function.update_of_ne hne_idx]

/-- Embedding `(ctrl, C, carry)` into `regQTotalWires b a` with control on `ctrlWire`. -/
private def incEmbed (b a : ℕ) (ctrlWire : Fin (regQTotalWires b a))
    (hctrl : ctrlWire.1 = 0 ∨ 1 + 2 * b + a ≤ ctrlWire.1) :
    Fin (2 * b + 1) ↪ Fin (regQTotalWires b a) :=
  ⟨fun k ↦
    if h0 : k.1 = 0 then ctrlWire
    else if h1 : k.1 ≤ b then regQCounterWire b a ⟨k.1 - 1, by omega⟩
    else regQCarryWire b a ⟨k.1 - 1 - b, by omega⟩, by
    intro i j hij
    apply Fin.ext
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · omega
    · exfalso
      simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hj1
      · have hv := congrArg Fin.val hij; simp [regQCounterWire] at hv; omega
      · have hv := congrArg Fin.val hij; simp [regQCarryWire] at hv; omega
    · exfalso
      simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hi1
      · have hv := congrArg Fin.val hij; simp [regQCounterWire] at hv; omega
      · have hv := congrArg Fin.val hij; simp [regQCarryWire] at hv; omega
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      split_ifs at hij with hi1 hj1
      · have hv := congrArg Fin.val hij; simp [regQCounterWire] at hv; omega
      · have hv := congrArg Fin.val hij; simp [regQCounterWire, regQCarryWire] at hv; omega
      · have hv := congrArg Fin.val hij; simp [regQCounterWire, regQCarryWire] at hv; omega
      · have hv := congrArg Fin.val hij; simp [regQCarryWire] at hv; omega⟩

private lemma incEmbed_apply (b a : ℕ) (ctrlWire : Fin (regQTotalWires b a))
    (hctrl : ctrlWire.1 = 0 ∨ 1 + 2 * b + a ≤ ctrlWire.1) (k : Fin (2 * b + 1)) :
    incEmbed b a ctrlWire hctrl k =
      if h0 : k.1 = 0 then ctrlWire
      else if h1 : k.1 ≤ b then regQCounterWire b a ⟨k.1 - 1, by omega⟩
      else regQCarryWire b a ⟨k.1 - 1 - b, by omega⟩ := rfl

private lemma incEmbed_ctrl (b a : ℕ) (ctrlWire : Fin (regQTotalWires b a))
    (hctrl : ctrlWire.1 = 0 ∨ 1 + 2 * b + a ≤ ctrlWire.1) :
    incEmbed b a ctrlWire hctrl (incCtrlWire b) = ctrlWire := by
  rw [incEmbed_apply]; simp

private lemma incEmbed_data (b a : ℕ) (ctrlWire : Fin (regQTotalWires b a))
    (hctrl : ctrlWire.1 = 0 ∨ 1 + 2 * b + a ≤ ctrlWire.1) (i : Fin b) :
    incEmbed b a ctrlWire hctrl (incDataWire b i) = regQCounterWire b a i := by
  rw [incEmbed_apply]
  have h1 : 1 + i.1 ≤ b := by omega
  simp [h1]

private lemma incEmbed_carry (b a : ℕ) (ctrlWire : Fin (regQTotalWires b a))
    (hctrl : ctrlWire.1 = 0 ∨ 1 + 2 * b + a ≤ ctrlWire.1) (i : Fin b) :
    incEmbed b a ctrlWire hctrl (incCarryWire b i) = regQCarryWire b a i := by
  rw [incEmbed_apply]
  have h1 : ¬ (1 + b + i.1 ≤ b) := by omega
  have hsub : 1 + b + i.1 - 1 - b = i.1 := by omega
  simp [h1, hsub]

/-- Prefix AND of `s` and `(¬ o_0) ∧ ... ∧ (¬ o_{k-1})`. -/
private def ancZeroPrefix {a : ℕ} (s : Bool) (o : Fin a → Bool) (k : ℕ) : Bool :=
  s && decide (∀ j : Fin a, j.1 < k → o j = false)

private lemma ancZeroPrefix_zero {a : ℕ} (s : Bool) (o : Fin a → Bool) :
    ancZeroPrefix s o 0 = s := by
  simp [ancZeroPrefix]

private lemma ancZeroPrefix_succ {a : ℕ} (s : Bool) (o : Fin a → Bool) (k : Fin a) :
    ancZeroPrefix s o (k.1 + 1) = (ancZeroPrefix s o k.1 && !(o k)) := by
  cases s with
  | false => simp [ancZeroPrefix]
  | true =>
    simp only [ancZeroPrefix, Bool.true_and]
    by_cases hall : ∀ j : Fin a, j.1 < k.1 → o j = false
    · cases hok : o k
      · rw [decide_eq_true hall, Bool.not_false, Bool.and_true]
        refine decide_eq_true fun (j : Fin a) (hj : j.1 < k.1 + 1) ↦ ?_
        by_cases hje : j.1 = k.1
        · rw [Fin.ext hje, hok]
        · exact hall j (by omega)
      · simp only [Bool.not_true, Bool.and_false]
        exact decide_eq_false fun h ↦ by
          have h1 := h k (Nat.lt_succ_self k.1)
          rw [hok] at h1
          cases h1
    · rw [decide_eq_false hall, Bool.false_and]
      exact decide_eq_false fun h ↦ hall fun j hj ↦ h j (by omega)

private lemma ancZeroPrefix_full {a : ℕ} (s : Bool) (o : Fin a → Bool) :
    ancZeroPrefix s o a = (s && decide (o = ancZero a)) := by
  cases s with
  | false => simp [ancZeroPrefix]
  | true =>
    simp only [ancZeroPrefix, Bool.true_and]
    apply decide_eq_decide.mpr
    constructor
    · intro h; ext j; rw [ancZero_apply]; exact h j j.2
    · intro h j _; rw [h, ancZero_apply]

/-- Compute `andBuf j = ancZeroPrefix s o j` into clean `andBuf`. -/
private noncomputable def computeZeroFlagAux (b a : ℕ) :
    (k : ℕ) → k ≤ a → Cslib.Quantum.Circuit (regQTotalWires b a)
  | 0, _ => [mkCnot (regQSigWire b a) (regQAndWire b a 0)
      (by intro h; have hv := congrArg Fin.val h; simp [regQSigWire, regQAndWire] at hv; omega)]
  | k + 1, hk =>
      computeZeroFlagAux b a k (by omega) ++
        [mkNot (regQAncWire b a ⟨k, hk⟩),
         mkToffoli
           (regQAndWire b a ⟨k, by omega⟩)
           (regQAncWire b a ⟨k, hk⟩)
           (regQAndWire b a ⟨k + 1, Nat.succ_le_succ hk⟩)
           (by intro h; have hv := congrArg Fin.val h; simp [regQAndWire, regQAncWire] at hv; omega)
           (by intro h; have hv := congrArg Fin.val h; simp [regQAndWire] at hv)
           (by
             intro h; have hv := congrArg Fin.val h
             simp [regQAndWire, regQAncWire] at hv; omega)]

private lemma computeZeroFlagAux_length (b a : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    (computeZeroFlagAux b a k hk).length = 2 * k + 1
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [computeZeroFlagAux, List.length_append, List.length_cons, List.length_nil,
      computeZeroFlagAux_length b a k (by omega)]
    omega

private lemma computeZeroFlagAux_elementary (b a : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    ∀ g ∈ computeZeroFlagAux b a k hk, IsElementaryGate g
  | 0, _, g, hg => by
    simp only [computeZeroFlagAux, List.mem_singleton] at hg
    subst hg
    exact isElementaryGate_mkCnot ..
  | k + 1, hk, g, hg => by
    simp only [computeZeroFlagAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h1 | rfl | rfl
    · exact computeZeroFlagAux_elementary b a k (by omega) g h1
    · exact isElementaryGate_mkNot ..
    · exact isElementaryGate_mkToffoli ..

private lemma computeZeroFlagAux_eval (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool) :
    ∀ (k : ℕ) (hk : k ≤ a),
      Cslib.Quantum.Circuit.eval (computeZeroFlagAux b a k hk)
        (Cslib.Quantum.ket (packRegQState b a s c o (ancZero b) (ancZero (a + 1)))) =
      Cslib.Quantum.ket
        (packRegQState b a s c
          (fun j ↦ if j.1 < k then !(o j) else o j)
          (ancZero b)
          (fun j ↦ if j.1 ≤ k then ancZeroPrefix s o j.1 else false))
  | 0, _ => by
    simp only [computeZeroFlagAux, Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
    rw [mkCnot_eval_ket, packRegQState_sig, packRegQState_and, packRegQState_update_and]
    have ho : (fun j : Fin a ↦ if j.1 < 0 then !(o j) else o j) = o := by ext j; simp
    have hand : Function.update (ancZero (a + 1)) 0 (ancZero (a + 1) 0 ^^ s) =
        (fun j : Fin (a + 1) ↦ if j.1 ≤ 0 then ancZeroPrefix s o j.1 else false) := by
      ext j
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; simp [ancZero_apply, ancZeroPrefix_zero]
      · have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hnot : ¬ (j.1 ≤ 0) := by omega
        rw [Function.update_of_ne hj]; simp [hnot, ancZero_apply]
    rw [ho, hand]
  | k + 1, hk => by
    rw [computeZeroFlagAux, Cslib.Quantum.Circuit.eval_append,
      computeZeroFlagAux_eval b a s c o k (by omega),
      Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_cons,
      Cslib.Quantum.Circuit.eval_nil]
    rw [mkNot_eval_ket, packRegQState_anc, packRegQState_update_anc]
    have ho_upd : Function.update (fun j : Fin a ↦ if j.1 < k then !(o j) else o j)
        ⟨k, hk⟩ (!(if k < k then !(o ⟨k, hk⟩) else o ⟨k, hk⟩)) =
        (fun j : Fin a ↦ if j.1 < k + 1 then !(o j) else o j) := by
      ext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; rw [Function.update_self]; simp
      · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
        have hiff : (j.1 < k) ↔ (j.1 < k + 1) := by omega
        rw [Function.update_of_ne hj]; simp [hiff]
    rw [ho_upd, mkToffoli_eval_ket, packRegQState_and, packRegQState_anc, packRegQState_and,
      packRegQState_update_and]
    congr 2; ext j
    by_cases hj : j = ⟨k + 1, Nat.succ_le_succ hk⟩
    · subst hj
      have hnot : ¬ (k + 1 ≤ k) := by omega
      have hsucc := ancZeroPrefix_succ s o ⟨k, hk⟩
      rw [Function.update_self]; simp [hnot, ← hsucc]
    · have hne : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
      have hiff : (j.1 ≤ k) ↔ (j.1 ≤ k + 1) := by omega
      rw [Function.update_of_ne hj]; simp [hiff]

/-- Explicit elementary `{NOT, CNOT, Toffoli}` circuit implementing the controlled regularization
step `C(Q)` of Figure 1 (`main.tex:449-454`): increments `C` iff `s = true ∧ o ≠ ancZero a`,
leaving `s`, `o`, and all `b + a + 1` scratch ancillas intact. -/
noncomputable def ctrlRegQCircuit (b a : ℕ) : Cslib.Quantum.Circuit (regQTotalWires b a) :=
  let embSig := incEmbed b a (regQSigWire b a) (Or.inl rfl)
  let embFlag := incEmbed b a (regQAndWire b a ⟨a, Nat.lt_succ_self a⟩)
    (Or.inr (by simp [regQAndWire]))
  let flagCirc := computeZeroFlagAux b a a (le_refl a)
  liftCircuit embSig (ctrlIncCircuit b) ++
    flagCirc ++
    liftCircuit embFlag (ctrlDecCircuit b) ++
    flagCirc.reverse

/-- Exact gate count of `ctrlRegQCircuit b a`: `6 * b + 4 * a + 2` elementary gates. -/
theorem ctrlRegQCircuit_length (b a : ℕ) :
    (ctrlRegQCircuit b a).length = 6 * b + 4 * a + 2 := by
  simp only [ctrlRegQCircuit, List.length_append, liftCircuit_length, ctrlIncCircuit_length,
    ctrlDecCircuit_length, List.length_reverse, computeZeroFlagAux_length]
  omega

/-- Every gate in `ctrlRegQCircuit b a` is an elementary `{NOT, CNOT, Toffoli}` gate. -/
theorem ctrlRegQCircuit_elementary (b a : ℕ) :
    ∀ g ∈ ctrlRegQCircuit b a, IsElementaryGate g := by
  intro g hg
  simp only [ctrlRegQCircuit, List.mem_append] at hg
  rcases hg with ((h1 | h2) | h3) | h4
  · exact isElementary_liftCircuit _ _ (ctrlIncCircuit_elementary b) g h1
  · exact computeZeroFlagAux_elementary b a a (le_refl a) g h2
  · exact isElementary_liftCircuit _ _ (ctrlDecCircuit_elementary b) g h3
  · exact isElementary_reverse _ (computeZeroFlagAux_elementary b a a (le_refl a)) g h4

/-- Exact basis-state semantics of `ctrlRegQCircuit b a`: applies `incPerm b` to `c` iff
`s = true ∧ o ≠ ancZero a`, and restores all `b + a + 1` clean ancillas to `0`. -/
theorem ctrlRegQCircuit_eval_ket (b a : ℕ) (s : Bool) (c : Fin b → Bool) (o : Fin a → Bool) :
    Cslib.Quantum.Circuit.eval (ctrlRegQCircuit b a)
      (Cslib.Quantum.ket (packRegQState b a s c o (ancZero b) (ancZero (a + 1)))) =
    Cslib.Quantum.ket
      (packRegQState b a s
        (if s && decide (o ≠ ancZero a) then incPerm b c else c)
        o (ancZero b) (ancZero (a + 1))) := by
  let embSig := incEmbed b a (regQSigWire b a) (Or.inl rfl)
  let embFlag := incEmbed b a (regQAndWire b a ⟨a, Nat.lt_succ_self a⟩)
    (Or.inr (by simp [regQAndWire]))
  let flagCirc := computeZeroFlagAux b a a (le_refl a)
  simp only [ctrlRegQCircuit, Cslib.Quantum.Circuit.eval_append]
  let c₁ : Fin b → Bool := if s then incPerm b c else c
  have hstep1 : Cslib.Quantum.Circuit.eval (liftCircuit embSig (ctrlIncCircuit b))
      (Cslib.Quantum.ket (packRegQState b a s c o (ancZero b) (ancZero (a + 1)))) =
      Cslib.Quantum.ket (packRegQState b a s c₁ o (ancZero b) (ancZero (a + 1))) := by
    have hcomp : packRegQState b a s c o (ancZero b) (ancZero (a + 1)) ∘ embSig =
        packIncState b s c (ancZero b) := by
      ext k
      by_cases h0 : k.1 = 0
      · have hk : k = incCtrlWire b := Fin.ext (by simp [h0])
        rw [hk, Function.comp_apply, incEmbed_ctrl, packRegQState_sig, packIncState_ctrl]
      · by_cases h1 : k.1 ≤ b
        · have hk : k = incDataWire b ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk, Function.comp_apply, incEmbed_data, packRegQState_counter, packIncState_data]
        · have hk : k = incCarryWire b ⟨k.1 - 1 - b, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk, Function.comp_apply, incEmbed_carry, packRegQState_carry, packIncState_carry]
    rw [liftCircuit_eval_ket embSig (ctrlIncCircuit b) (ctrlIncCircuit_elementary b) _
        (packIncState b s c₁ (ancZero b)) (by rw [hcomp]; exact ctrlIncCircuit_eval_ket b s c)]
    congr 1; ext k
    by_cases h0 : k.1 = 0
    · have hk : k = embSig (incCtrlWire b) := by
        rw [incEmbed_ctrl]; exact Fin.ext (by simp [regQSigWire, h0])
      rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_ctrl, incEmbed_ctrl,
        packRegQState_sig]
    · by_cases h1 : k.1 ≤ b
      · let idx : Fin b := ⟨k.1 - 1, by omega⟩
        have hk : k = embSig (incDataWire b idx) := by
          rw [incEmbed_data]; exact Fin.ext (by simp [regQCounterWire, idx]; omega)
        rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_data, incEmbed_data,
          packRegQState_counter]
      · by_cases h2 : k.1 ≤ b + a
        · have hnot : ¬ ∃ i, embSig i = k := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            rw [incEmbed_apply] at hv
            split_ifs at hv
            · simp [regQSigWire] at hv; omega
            · simp [regQCounterWire] at hv; omega
            · simp [regQCarryWire] at hv; omega
          rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ k hnot,
            Cslib.Quantum.splitEquiv_apply_snd]
          simp [packRegQState, h0, h1, h2]
        · by_cases h3 : k.1 ≤ 2 * b + a
          · let idx : Fin b := ⟨k.1 - 1 - b - a, by omega⟩
            have hk : k = embSig (incCarryWire b idx) := by
              rw [incEmbed_carry]; exact Fin.ext (by simp [regQCarryWire, idx]; omega)
            rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_carry, incEmbed_carry,
              packRegQState_carry]
          · have hnot : ¬ ∃ i, embSig i = k := by
              rintro ⟨i, hi⟩
              have hv := congrArg Fin.val hi
              rw [incEmbed_apply] at hv
              split_ifs at hv
              · simp [regQSigWire] at hv; omega
              · simp [regQCounterWire] at hv; omega
              · simp [regQCarryWire] at hv; omega
            rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ k hnot,
              Cslib.Quantum.splitEquiv_apply_snd]
            simp [packRegQState, h0, h1, h2, h3]
  rw [hstep1, computeZeroFlagAux_eval b a s c₁ o a (le_refl a)]
  let flag : Bool := ancZeroPrefix s o a
  let c₂ : Fin b → Bool := if flag then (incPerm b).symm c₁ else c₁
  have hc₂ : c₂ = if s && decide (o ≠ ancZero a) then incPerm b c else c := by
    simp only [c₂, c₁, flag, ancZeroPrefix_full]
    cases s
    · simp
    · by_cases ho : o = ancZero a <;> simp [ho]
  let o' : Fin a → Bool := fun j ↦ if j.1 < a then !(o j) else o j
  let andBuf' : Fin (a + 1) → Bool := fun j ↦ if j.1 ≤ a then ancZeroPrefix s o j.1 else false
  have hstep3 : Cslib.Quantum.Circuit.eval (liftCircuit embFlag (ctrlDecCircuit b))
      (Cslib.Quantum.ket (packRegQState b a s c₁ o' (ancZero b) andBuf')) =
      Cslib.Quantum.ket (packRegQState b a s c₂ o' (ancZero b) andBuf') := by
    have hcomp : packRegQState b a s c₁ o' (ancZero b) andBuf' ∘ embFlag =
        packIncState b flag c₁ (ancZero b) := by
      ext k
      by_cases h0 : k.1 = 0
      · have hk : k = incCtrlWire b := Fin.ext (by simp [h0])
        rw [hk, Function.comp_apply, incEmbed_ctrl, packRegQState_and, packIncState_ctrl]
        simp [andBuf', flag]
      · by_cases h1 : k.1 ≤ b
        · have hk : k = incDataWire b ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk, Function.comp_apply, incEmbed_data, packRegQState_counter, packIncState_data]
        · have hk : k = incCarryWire b ⟨k.1 - 1 - b, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk, Function.comp_apply, incEmbed_carry, packRegQState_carry, packIncState_carry]
    rw [liftCircuit_eval_ket embFlag (ctrlDecCircuit b) (ctrlDecCircuit_elementary b) _
        (packIncState b flag c₂ (ancZero b))
        (by rw [hcomp]; exact ctrlDecCircuit_eval_ket b flag c₁)]
    congr 1; ext k
    by_cases h0 : k.1 = 0
    · have hnot : ¬ ∃ i, embFlag i = k := by
        rintro ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        rw [incEmbed_apply] at hv
        split_ifs at hv
        · simp [regQAndWire] at hv; omega
        · simp [regQCounterWire] at hv; omega
        · simp [regQCarryWire] at hv; omega
      rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ k hnot,
        Cslib.Quantum.splitEquiv_apply_snd]
      simp [packRegQState, h0]
    · by_cases h1 : k.1 ≤ b
      · let idx : Fin b := ⟨k.1 - 1, by omega⟩
        have hk : k = embFlag (incDataWire b idx) := by
          rw [incEmbed_data]; exact Fin.ext (by simp [regQCounterWire, idx]; omega)
        rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_data, incEmbed_data,
          packRegQState_counter]
      · by_cases h2 : k.1 ≤ b + a
        · have hnot : ¬ ∃ i, embFlag i = k := by
            rintro ⟨i, hi⟩
            have hv := congrArg Fin.val hi
            rw [incEmbed_apply] at hv
            split_ifs at hv
            · simp [regQAndWire] at hv; omega
            · simp [regQCounterWire] at hv; omega
            · simp [regQCarryWire] at hv; omega
          rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ k hnot,
            Cslib.Quantum.splitEquiv_apply_snd]
          simp [packRegQState, h0, h1, h2]
        · by_cases h3 : k.1 ≤ 2 * b + a
          · let idx : Fin b := ⟨k.1 - 1 - b - a, by omega⟩
            have hk : k = embFlag (incCarryWire b idx) := by
              rw [incEmbed_carry]; exact Fin.ext (by simp [regQCarryWire, idx]; omega)
            rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_carry, incEmbed_carry,
              packRegQState_carry]
          · by_cases hlast : k = regQAndWire b a ⟨a, Nat.lt_succ_self a⟩
            · have hk : k = embFlag (incCtrlWire b) := by
                rw [hlast, incEmbed_ctrl]
              rw [hk, Cslib.Quantum.splitEquiv_symm_apply_wire, packIncState_ctrl, incEmbed_ctrl,
                packRegQState_and]
              simp [andBuf', flag]
            · have hnot : ¬ ∃ i, embFlag i = k := by
                rintro ⟨i, hi⟩
                have hv := congrArg Fin.val hi
                rw [incEmbed_apply] at hv
                split_ifs at hv
                · exact hlast (Fin.ext hv.symm)
                · simp [regQCounterWire] at hv; omega
                · simp [regQCarryWire] at hv; omega
              rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ k hnot,
                Cslib.Quantum.splitEquiv_apply_snd]
              simp [packRegQState, h0, h1, h2, h3]
  rw [hstep3]
  have hflag2 := computeZeroFlagAux_eval b a s c₂ o a (le_refl a)
  rw [← hflag2]
  have huncomp := circuit_eval_reverse_eval flagCirc
    (computeZeroFlagAux_elementary b a a (le_refl a))
    (Cslib.Quantum.ket (packRegQState b a s c₂ o (ancZero b) (ancZero (a + 1))))
  rw [huncomp, hc₂]

/-! ### Theorem 3: Quantum Eigenvalue Transformation and Resource Complexity (`main.tex:443-458`) -/

/-- Number of counter qubits `b = ⌈log₂ n⌉` used in Theorem 3 (`main.tex:443-458`). -/
def qetCounterBits (n : ℕ) : ℕ := Nat.clog 2 n

/-- Total extra ancillary qubits introduced by Theorem 3 (signal qubit + counter register +
clean scratch ancillas for elementary `{NOT, CNOT, Toffoli}` compilation of `C(Q)`). -/
def qetExtraAncillas (a n : ℕ) : ℕ :=
  1 + qetCounterBits n + (qetCounterBits n + a + 1)

/-- Total elementary operations used by Theorem 3 (excluding the `n` oracle calls to `C(U_A)`):
`n + 1` single-qubit `SU(2)` rotations plus `n` controlled regularization circuits
`ctrlRegQCircuit`. -/
def qetElementaryOps (a n : ℕ) : ℕ :=
  (n + 1) + n * (6 * qetCounterBits n + 4 * a + 2)

/-- `qetCounterBits n` suffices for `n`-regularity: `n ≤ 2 ^ qetCounterBits n`. -/
theorem le_two_pow_qetCounterBits (n : ℕ) : n ≤ 2 ^ qetCounterBits n :=
  Nat.le_pow_clog (by norm_num) n

private lemma poly_norm_circle_of_open_disk {P : Polynomial ℂ}
    (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1 := by
  intro z hz
  have hcont : Continuous (fun t : ℝ ↦ ‖P.eval ((t : ℂ) * z)‖) :=
    continuous_norm.comp (P.continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  have htend : Filter.Tendsto (fun t : ℝ ↦ ‖P.eval ((t : ℂ) * z)‖)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ‖P.eval z‖) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ ‖P.eval ((t : ℂ) * z)‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ‖P.eval ((1 : ℝ) * z)‖) :=
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Complex.ofReal_one, one_mul] using h1
  have hev : ∀ᶠ t : ℝ in nhdsWithin 1 (Set.Iio 1), ‖P.eval ((t : ℂ) * z)‖ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    refine hP ((t : ℂ) * z) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hz, mul_one]
    exact ht.2
  exact le_of_tendsto htend hev

/-- **Theorem 3 (Quantum eigenvalue transformation, exact case)** (`main.tex:443-458`):
given a polynomial `P` of degree at most `n` with `|P(z)| ≤ 1` on `𝔻` and an exact
`(a, 0)`-block-encoding `U` of an arbitrary matrix `A : Matrix ι ι ℂ`, choosing
`b = qetCounterBits n = ⌈log₂ n⌉`, there exist `n + 1` single-qubit `SU(2)` rotations `R` such
that `gqspComposedUnitary R (regularizedUnitary b a U)` is an exact `(1 + (b + a), 0)`-block-
encoding of `P(A)`, making `n` calls to `C(U)` with each controlled regularization step implemented
by the elementary circuit `ctrlRegQCircuit b a` of length `6 * b + 4 * a + 2`. -/
theorem quantum_eigenvalue_transformation_exact {n a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Polynomial ℂ} {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1)
    (hU : IsBlockEncoding a 0 U A) :
    ∃ R : Fin (n + 1) → TauCeti.SU2,
      IsBlockEncoding (1 + (qetCounterBits n + a)) 0
        (gqspComposedUnitary R (regularizedUnitary (qetCounterBits n) a U))
        (Polynomial.aeval A P) ∧
      (∀ g ∈ ctrlRegQCircuit (qetCounterBits n) a, IsElementaryGate g) ∧
      (n + 1) + n * (ctrlRegQCircuit (qetCounterBits n) a).length = qetElementaryOps a n := by
  have hPcircle := poly_norm_circle_of_open_disk hP
  obtain ⟨R, hR⟩ := gqsp_theorem hdeg hPcircle
  have hreg_pow : IsNRegularBlockEncoding (qetCounterBits n + a) 0 (2 ^ qetCounterBits n)
      (regularizedUnitary (qetCounterBits n) a U) A :=
    block_encoding_regularization_exact (qetCounterBits n) a hU
  have hreg : IsNRegularBlockEncoding (qetCounterBits n + a) 0 n
      (regularizedUnitary (qetCounterBits n) a U) A :=
    hreg_pow.mono_deg (le_two_pow_qetCounterBits n)
  exact ⟨R, gqspComposedUnitary_isBlockEncoding_exact hdeg hPcircle hR hreg,
    ctrlRegQCircuit_elementary (qetCounterBits n) a,
    by simp [qetElementaryOps, ctrlRegQCircuit_length]⟩

/-- **Theorem 3 (Quantum eigenvalue transformation, approximate case)** (`main.tex:443-458`):
given a polynomial `P` of degree at most `n` with `|P(z)| ≤ 1` on `𝔻`, a matrix `A` with `‖A‖ ≤ 1`,
and an `(a, ε)`-block-encoding `U` of `A`, there exist `n + 1` single-qubit `SU(2)` rotations `R`
such that `gqspComposedUnitary R (regularizedUnitary (qetCounterBits n) a U)` is a
`(1 + (qetCounterBits n + a), √(n(n+1)(2n+1)/6) * ε)`-block-encoding of `P(A)`. -/
theorem quantum_eigenvalue_transformation {n a : ℕ} {ε : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Polynomial ℂ} {U : Matrix.unitaryGroup ((Fin a → Bool) × ι) ℂ} {A : Matrix ι ι ℂ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1)
    (hU : IsBlockEncoding a ε U A) (hAnorm : ‖A‖ ≤ 1) :
    ∃ R : Fin (n + 1) → TauCeti.SU2,
      IsBlockEncoding (1 + (qetCounterBits n + a))
        (Real.sqrt ((n * (n + 1) * (2 * n + 1) : ℝ) / 6) * ε)
        (gqspComposedUnitary R (regularizedUnitary (qetCounterBits n) a U))
        (Polynomial.aeval A P) ∧
      (∀ g ∈ ctrlRegQCircuit (qetCounterBits n) a, IsElementaryGate g) ∧
      (n + 1) + n * (ctrlRegQCircuit (qetCounterBits n) a).length = qetElementaryOps a n := by
  have hPcircle := poly_norm_circle_of_open_disk hP
  obtain ⟨R, hR⟩ := gqsp_theorem hdeg hPcircle
  have hreg_pow : IsNRegularBlockEncoding (qetCounterBits n + a) ε (2 ^ qetCounterBits n)
      (regularizedUnitary (qetCounterBits n) a U) A :=
    block_encoding_regularization (qetCounterBits n) a hU hAnorm
  have hreg : IsNRegularBlockEncoding (qetCounterBits n + a) ε n
      (regularizedUnitary (qetCounterBits n) a U) A :=
    hreg_pow.mono_deg (le_two_pow_qetCounterBits n)
  exact ⟨R, gqspComposedUnitary_isBlockEncoding_of_isNRegular hdeg hPcircle hR hreg,
    ctrlRegQCircuit_elementary (qetCounterBits n) a,
    by simp [qetElementaryOps, ctrlRegQCircuit_length]⟩

/-! ### Asymptotic `O(log n)` Ancilla and `O(n log n)` Elementary Operation Bounds (`main.tex:444`)
-/

private lemma qetCounterBits_le_log (n : ℕ) (hn : 2 ≤ n) :
    (qetCounterBits n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hpos : 0 < qetCounterBits n := by
    rw [qetCounterBits]
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) n
    by_contra h0
    have hzero : Nat.clog 2 n = 0 := by omega
    rw [hzero, pow_zero] at hpow
    omega
  have hlt : 2 ^ (qetCounterBits n - 1) < n := by
    by_contra hnot
    have hle : n ≤ 2 ^ (qetCounterBits n - 1) := not_lt.mp hnot
    have hclog : Nat.clog 2 n ≤ qetCounterBits n - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    change qetCounterBits n ≤ qetCounterBits n - 1 at hclog
    omega
  have hltR : (2 : ℝ) ^ (qetCounterBits n - 1) ≤ (n : ℝ) := by exact_mod_cast hlt.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((2 : ℝ) ^ (qetCounterBits n - 1)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hltR
  rw [Real.log_pow] at hlog_le
  have hdiv : ((qetCounterBits n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_le
  have hcast : ((qetCounterBits n - 1 : ℕ) : ℝ) = (qetCounterBits n : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  linarith

/-- For fixed `a`, the extra ancillary qubit count of Theorem 3 is `O(log n)` (`main.tex:444`). -/
theorem qetExtraAncillas_isBigO_log (a : ℕ) :
    (fun n : ℕ ↦ (qetExtraAncillas a n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / Real.log 2 + (a + 4 : ℝ) / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  have h1le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hb := qetCounterBits_le_log n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogn_pos.le]
  have hexpand : (qetExtraAncillas a n : ℝ) = 2 * (qetCounterBits n : ℝ) + (a + 2 : ℝ) := by
    simp only [qetExtraAncillas]; push_cast; ring
  rw [hexpand]
  have hconst : (a + 4 : ℝ) ≤ (a + 4 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  calc
    2 * (qetCounterBits n : ℝ) + (a + 2 : ℝ)
      ≤ 2 * (Real.log (n : ℝ) / Real.log 2) + (a + 4 : ℝ) := by linarith
    _ ≤ 2 * (Real.log (n : ℝ) / Real.log 2) +
          (a + 4 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by linarith
    _ = (2 / Real.log 2 + (a + 4 : ℝ) / Real.log 2) * Real.log (n : ℝ) := by ring

/-- For fixed `a`, the elementary operation count of Theorem 3 is `O(n log n)` (`main.tex:444`). -/
theorem qetElementaryOps_isBigO_mul_log (a : ℕ) :
    (fun n : ℕ ↦ (qetElementaryOps a n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(6 + (4 * a + 10 : ℝ)) / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h1le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
  have hb := qetCounterBits_le_log n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hn_pos.le hlogn_pos.le)]
  have hexpand : (qetElementaryOps a n : ℝ) =
      (n : ℝ) * (6 * (qetCounterBits n : ℝ) + (4 * a + 3 : ℝ)) + 1 := by
    simp only [qetElementaryOps]
    push_cast
    ring
  rw [hexpand]
  have hinner : 6 * (qetCounterBits n : ℝ) + (4 * a + 4 : ℝ) ≤
      (6 + (4 * a + 10 : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by
    have hconst : (4 * a + 10 : ℝ) ≤ (4 * a + 10 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    linarith
  calc
    (n : ℝ) * (6 * (qetCounterBits n : ℝ) + (4 * a + 3 : ℝ)) + 1
      ≤ (n : ℝ) * (6 * (qetCounterBits n : ℝ) + (4 * a + 4 : ℝ)) := by nlinarith
    _ ≤ (n : ℝ) * ((6 + (4 * a + 10 : ℝ)) * (Real.log (n : ℝ) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hinner hn_pos.le
    _ = (6 + (4 * a + 10 : ℝ)) / Real.log 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring

end

end Papers.arxiv_2604_19688
