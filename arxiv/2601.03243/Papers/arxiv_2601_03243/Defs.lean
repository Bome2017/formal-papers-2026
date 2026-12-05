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

public import Papers.arxiv_2601_03243.LayeredCircuit
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantum Gates, Circuit Classes, States, and Uncomputation

This module defines standard multi-qubit quantum gates (Boolean oracle, fanout, generalized
Toffoli, OR, threshold, exact-weight, parity, phase, and rotation gates), the constant-depth
quantum circuit classes $\mathsf{EQAC}^0$, $\mathsf{BQAC}^0$, $\mathsf{EQNC}^0$,
$\mathsf{BQNC}^0$, $\mathsf{EQNC}^0_{\mathrm{wf}}$, $\mathsf{BQNC}^0_{\mathrm{wf}}$,
$\mathsf{EQTC}^0$, $\mathsf{BQTC}^0$, $\mathsf{EQAC}^0_{\mathrm{wf}}$,
$\mathsf{BQAC}^0_{\mathrm{wf}}$, nekomata and $|W\rangle$ states, the copy-lifting gadget
$f^{\uparrow m}$, symmetric-gate circuits, $\mathsf{SymAC}^0$, and
$\mathsf{BQAC}^0 \circ \mathsf{NC}^0$ (`arXiv:2601.03243`, §2).

## Main definitions

* `Papers.arxiv_2601_03243.QACGateSet`, `QNCGateSet`, `QNCwfGateSet`, `QTCGateSet`,
  `QACwfGateSet`: gate sets for constant-depth quantum circuits.
* `Papers.arxiv_2601_03243.EQAC0`, `BQAC0`, `EQTC0`, `BQTC0`, `EQNC0_wf`, `BQNC0_wf`,
  `EQAC0wf`, `BQAC0wf`: exact and bounded-error quantum circuit classes.
* `Papers.arxiv_2601_03243.IsNekomata`, `PreparesState`, `wState`, `copyLift`, `indFunc`,
  `SymAC0`, `BQAC0_comp_NC0`.

## Main results

* `Papers.arxiv_2601_03243.clean_of_exactlyDecides`: standard uncomputation for exact quantum
  circuits.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset

/-! ### Exact Hamming Weight and Standard Multi-Qubit Quantum Gates -/

/-- Exact Hamming weight function `EX_k : {0,1}^n → {0,1}` (arXiv:2601.03243, §2). -/
@[expose] def exactWeightFn (n k : ℕ) (x : BitString n) : Bool :=
  decide (weight x = k)

@[simp] theorem exactWeightFn_eq_true_iff {n k : ℕ} {x : BitString n} :
    exactWeightFn n k x = true ↔ weight x = k := by
  simp [exactWeightFn]

@[simp] theorem exactWeightFn_eq_false_iff {n k : ℕ} {x : BitString n} :
    exactWeightFn n k x = false ↔ weight x ≠ k := by
  simp [exactWeightFn]

/-- The `(k + 1)`-qubit Boolean oracle gate `U_f : |x, b⟩ ↦ |x, b ⊕ f(x)⟩` (arXiv:2601.03243, §2).
The first `k` wires are the input `x` and the last wire (`Fin.last k`) is the target `b`. -/
noncomputable def booleanGate {k : ℕ} (f : (Fin k → Bool) → Bool) : Gate (k + 1) :=
  Gate.ofInvolutive
    (fun x => Function.update x (Fin.last k) (x (Fin.last k) ^^ f (fun i => x i.castSucc)))
    (fun x => by
      funext i
      by_cases hi : i = Fin.last k
      · subst hi
        simp
      · simp [Function.update_of_ne hi])

/-- The `(n + 1)`-qubit quantum fanout gate
`F_n : |b, x_1, ..., x_n⟩ ↦ |b, x_1 ⊕ b, ..., x_n ⊕ b⟩` (arXiv:2601.03243, §2). -/
noncomputable def fanoutGate (n : ℕ) : Gate (n + 1) :=
  Gate.ofInvolutive
    (fun x i => if i = 0 then x 0 else x i ^^ x 0)
    (fun x => by
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi])

/-- The `(n + 1)`-qubit generalized Toffoli gate `U_{AND_n}` (arXiv:2601.03243, §2). -/
noncomputable def genToffoli (n : ℕ) : Gate (n + 1) :=
  booleanGate (fun x : Fin n → Bool => decide (∀ i, x i = true))

/-- The `(n + 1)`-qubit quantum OR gate `U_{OR_n}`. -/
noncomputable def orGate (n : ℕ) : Gate (n + 1) :=
  booleanGate (fun x : Fin n → Bool => decide (∃ i, x i = true))

/-- The `(n + 1)`-qubit quantum threshold gate `U_{Th_{≥ k}}` (arXiv:2601.03243, §2). -/
noncomputable def thresholdGate (n k : ℕ) : Gate (n + 1) :=
  booleanGate (Cslib.threshold n k)

/-- The `(n + 1)`-qubit exact Hamming weight gate `U_{EX_k}`. -/
noncomputable def exactWeightGate (n k : ℕ) : Gate (n + 1) :=
  booleanGate (exactWeightFn n k)

/-- The `(n + 1)`-qubit parity gate `U_{Parity_n}`. -/
noncomputable def parityGate (n : ℕ) : Gate (n + 1) :=
  booleanGate (Cslib.parity n)

/-- Build a single-qubit `Gate 1` from a unitary `2 × 2` matrix indexed by `Bool`. -/
noncomputable def gateOfBoolMatrix (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate 1 :=
  ⟨M.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr hM⟩

theorem gateOfBoolMatrix_apply (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    (gateOfBoolMatrix M hM : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = M (y 0) (x 0) := by
  simp [gateOfBoolMatrix]

/-- Single-qubit phase gate `diag(1, e^{i θ})`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  let M : Matrix Bool Bool ℂ := Matrix.of fun b c =>
    if b = c then (if c then Complex.exp (θ * Complex.I) else 1) else 0
  gateOfBoolMatrix M (Matrix.mem_unitaryGroup_iff.mpr <| by
    have hexp : Complex.exp (θ * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : (θ : ℂ) * Complex.I + (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = 0 := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    ext b c
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    cases b <;> cases c <;> simp [M, hexp])

/-- Single-qubit real orthogonal rotation `[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 :=
  let M : Matrix Bool Bool ℂ := Matrix.of fun b c =>
    if b then (if c then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))
    else (if c then -(Real.sin θ : ℂ) else (Real.cos θ : ℂ))
  gateOfBoolMatrix M (Matrix.mem_unitaryGroup_iff.mpr <| by
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hcs : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    have hsn : star (Real.sin θ : ℂ) = (Real.sin θ : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    ext b c
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    cases b <;> cases c <;>
      simp only [M, Matrix.star_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, star_neg, hcs, hsn]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc)

/-- Single-qubit real symmetric reflection `[[cos θ, sin θ], [sin θ, -cos θ]]`. -/
noncomputable def reflectYGate (θ : ℝ) : Gate 1 :=
  let M : Matrix Bool Bool ℂ := Matrix.of fun b c =>
    if b then (if c then -(Real.cos θ : ℂ) else (Real.sin θ : ℂ))
    else (if c then (Real.sin θ : ℂ) else (Real.cos θ : ℂ))
  gateOfBoolMatrix M (Matrix.mem_unitaryGroup_iff.mpr <| by
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hcs : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    have hsn : star (Real.sin θ : ℂ) = (Real.sin θ : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    ext b c
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    cases b <;> cases c <;>
      simp only [M, Matrix.star_apply, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, star_neg, hcs, hsn]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc)

theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (θ * Complex.I) else 1) else 0 := by
  simp [phaseGate, gateOfBoolMatrix_apply]

theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 then (if x 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))
      else (if x 0 then -(Real.sin θ : ℂ) else (Real.cos θ : ℂ)) := by
  simp [rotYGate, gateOfBoolMatrix_apply]

theorem reflectYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (reflectYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 then (if x 0 then -(Real.cos θ : ℂ) else (Real.sin θ : ℂ))
      else (if x 0 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) := by
  simp [reflectYGate, gateOfBoolMatrix_apply]

/-- Every involutive gate is self-inverse. -/
theorem gate_ofInvolutive_inv {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) : (Gate.ofInvolutive f hf)⁻¹ = Gate.ofInvolutive f hf := by
  have hmul : Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
    apply Subtype.ext
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply,
      Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
    rw [Finset.sum_eq_single (f x)]
    · simp [hf x]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact inv_eq_of_mul_eq_one_left hmul

theorem booleanGate_inv {k : ℕ} (f : (Fin k → Bool) → Bool) :
    (booleanGate f)⁻¹ = booleanGate f :=
  gate_ofInvolutive_inv _ _

theorem fanoutGate_inv (n : ℕ) : (fanoutGate n)⁻¹ = fanoutGate n :=
  gate_ofInvolutive_inv _ _

theorem genToffoli_inv (n : ℕ) : (genToffoli n)⁻¹ = genToffoli n :=
  booleanGate_inv _

theorem thresholdGate_inv (n k : ℕ) : (thresholdGate n k)⁻¹ = thresholdGate n k :=
  booleanGate_inv _

/-! ### Quantum Gate Sets -/

/-- The $\mathsf{QAC}$ gate set: arbitrary single-qubit gates and generalized Toffoli gates
`U_{AND_n}` for all `n ≥ 1` (arXiv:2601.03243, §2). -/
def QACGateSet : Set (Σ k, Gate k) :=
  {g | g.1 = 1} ∪ {g | ∃ n ≥ 1, g = ⟨n + 1, genToffoli n⟩}

/-- The $\mathsf{QNC}$ gate set: arbitrary single-qubit and two-qubit gates. -/
def QNCGateSet : Set (Σ k, Gate k) :=
  {g | g.1 = 1 ∨ g.1 = 2}

/-- The $\mathsf{QNC}_{\mathrm{wf}}$ gate set: single-qubit, two-qubit, and fanout gates. -/
def QNCwfGateSet : Set (Σ k, Gate k) :=
  QNCGateSet ∪ {g | ∃ n ≥ 1, g = ⟨n + 1, fanoutGate n⟩}

/-- The $\mathsf{QTC}$ gate set: single-qubit, two-qubit, and quantum threshold gates. -/
def QTCGateSet : Set (Σ k, Gate k) :=
  QNCGateSet ∪ {g | ∃ n k, g = ⟨n + 1, thresholdGate n k⟩}

/-- The $\mathsf{QAC}_{\mathrm{wf}}$ gate set: $\mathsf{QAC}$ plus fanout gates. -/
def QACwfGateSet : Set (Σ k, Gate k) :=
  QACGateSet ∪ QNCwfGateSet

theorem mem_QACGateSet_iff {g : Σ k, Gate k} :
    g ∈ QACGateSet ↔ g.1 = 1 ∨ ∃ n ≥ 1, g = ⟨n + 1, genToffoli n⟩ :=
  Iff.rfl

theorem mem_QNCGateSet_iff {g : Σ k, Gate k} :
    g ∈ QNCGateSet ↔ g.1 = 1 ∨ g.1 = 2 :=
  Iff.rfl

theorem mem_QNCwfGateSet_iff {g : Σ k, Gate k} :
    g ∈ QNCwfGateSet ↔ g ∈ QNCGateSet ∨ ∃ n ≥ 1, g = ⟨n + 1, fanoutGate n⟩ :=
  Iff.rfl

theorem mem_QTCGateSet_iff {g : Σ k, Gate k} :
    g ∈ QTCGateSet ↔ g ∈ QNCGateSet ∨ ∃ n k, g = ⟨n + 1, thresholdGate n k⟩ :=
  Iff.rfl

theorem mem_QACwfGateSet_iff {g : Σ k, Gate k} :
    g ∈ QACwfGateSet ↔ g ∈ QACGateSet ∨ g ∈ QNCGateSet ∨ ∃ n ≥ 1, g = ⟨n + 1, fanoutGate n⟩ :=
  Iff.rfl

theorem single_mem_QACGateSet (U : Gate 1) : (⟨1, U⟩ : Σ k, Gate k) ∈ QACGateSet :=
  Or.inl rfl

theorem genToffoli_mem_QACGateSet {n : ℕ} (hn : 1 ≤ n) :
    (⟨n + 1, genToffoli n⟩ : Σ k, Gate k) ∈ QACGateSet :=
  Or.inr ⟨n, hn, rfl⟩

theorem single_mem_QNCGateSet (U : Gate 1) : (⟨1, U⟩ : Σ k, Gate k) ∈ QNCGateSet :=
  Or.inl rfl

theorem two_mem_QNCGateSet (U : Gate 2) : (⟨2, U⟩ : Σ k, Gate k) ∈ QNCGateSet :=
  Or.inr rfl

theorem fanout_mem_QNCwfGateSet {n : ℕ} (hn : 1 ≤ n) :
    (⟨n + 1, fanoutGate n⟩ : Σ k, Gate k) ∈ QNCwfGateSet :=
  Or.inr ⟨n, hn, rfl⟩

theorem threshold_mem_QTCGateSet (n k : ℕ) :
    (⟨n + 1, thresholdGate n k⟩ : Σ k, Gate k) ∈ QTCGateSet :=
  Or.inr ⟨n, k, rfl⟩

theorem QACGateSet_subset_QTCGateSet : QACGateSet ⊆ QTCGateSet := by
  rintro ⟨k, U⟩ (h | ⟨n, _, h⟩)
  · exact Or.inl (Or.inl h)
  · cases h
    refine Or.inr ⟨n, n, ?_⟩
    congr 1
    simp only [genToffoli, thresholdGate]
    congr 1
    funext x
    exact (Cslib.threshold_self x).symm

theorem QNCGateSet_subset_QNCwfGateSet : QNCGateSet ⊆ QNCwfGateSet :=
  Set.subset_union_left

theorem QNCGateSet_subset_QTCGateSet : QNCGateSet ⊆ QTCGateSet :=
  Set.subset_union_left

theorem QACGateSet_subset_QACwfGateSet : QACGateSet ⊆ QACwfGateSet :=
  Set.subset_union_left

theorem QNCwfGateSet_subset_QACwfGateSet : QNCwfGateSet ⊆ QACwfGateSet :=
  Set.subset_union_right

theorem gateSetInvClosed_QAC : LayeredCircuit.GateSetInvClosed QACGateSet :=
  LayeredCircuit.gateSetInvClosed_iff.mpr fun h => by
    rcases h with rfl | ⟨n, hn, h⟩
    · exact Or.inl rfl
    · cases h
      exact Or.inr ⟨n, hn, by simp [genToffoli_inv]⟩

theorem gateSetInvClosed_QNC : LayeredCircuit.GateSetInvClosed QNCGateSet :=
  LayeredCircuit.gateSetInvClosed_iff.mpr fun h => h

theorem gateSetInvClosed_QNCwf : LayeredCircuit.GateSetInvClosed QNCwfGateSet :=
  LayeredCircuit.gateSetInvClosed_iff.mpr fun h => by
    rcases h with h | ⟨n, hn, h⟩
    · exact Or.inl h
    · cases h; exact Or.inr ⟨n, hn, by simp [fanoutGate_inv]⟩

theorem gateSetInvClosed_QTC : LayeredCircuit.GateSetInvClosed QTCGateSet :=
  LayeredCircuit.gateSetInvClosed_iff.mpr fun h => by
    rcases h with h | ⟨n, k', h⟩
    · exact Or.inl h
    · cases h; exact Or.inr ⟨n, k', by simp [thresholdGate_inv]⟩

theorem gateSetInvClosed_QACwf : LayeredCircuit.GateSetInvClosed QACwfGateSet :=
  LayeredCircuit.gateSetInvClosed_iff.mpr fun h => by
    rcases h with h | h
    · exact Or.inl (LayeredCircuit.gateSetInvClosed_iff.mp gateSetInvClosed_QAC h)
    · exact Or.inr (LayeredCircuit.gateSetInvClosed_iff.mp gateSetInvClosed_QNCwf h)

/-! ### Acceptance Probability and Constant-Depth Quantum Circuit Classes -/

/-- Initialize an `(n + a + 1)`-qubit computational basis string with `x` on the first `n`
qubits and `0` on the remaining `a + 1` qubits. -/
@[expose] def initBasis {n a : ℕ} (x : Fin n → Bool) : Fin (n + a + 1) → Bool :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

@[simp] theorem initBasis_apply {n a : ℕ} (x : Fin n → Bool) (i : Fin (n + a + 1)) :
    initBasis (a := a) x i = if h : (i : ℕ) < n then x ⟨i, h⟩ else false := by
  rfl

/-- The set of `(n + a + 1)`-qubit basis outcomes whose last qubit equals `b`. -/
@[expose] def lastQubitEvent (n a : ℕ) (b : Bool) : Finset (Fin (n + a + 1) → Bool) :=
  Finset.univ.filter fun y => y (Fin.last (n + a)) = b

@[simp] theorem mem_lastQubitEvent_iff {n a : ℕ} {b : Bool} {y : Fin (n + a + 1) → Bool} :
    y ∈ lastQubitEvent n a b ↔ y (Fin.last (n + a)) = b := by
  simp [lastQubitEvent]

/-- The acceptance probability of a layered quantum circuit `C` on input `x`: the probability
that the last qubit of `C |x, 0^a, 0⟩` measures to `|1⟩` (arXiv:2601.03243, §2). -/
@[expose] noncomputable def acceptProb {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (x : Fin n →
  Bool) : ℝ :=
  measureProb (C.run (initBasis x)) (lastQubitEvent n a true)

theorem acceptProb_eq_measureProb {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (x : Fin n → Bool) :
    acceptProb C x = measureProb (C.run (initBasis x)) (lastQubitEvent n a true) := by
  rfl

theorem acceptProb_nonneg {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (x : Fin n → Bool) :
    0 ≤ acceptProb C x :=
  measureProb_nonneg _ _

theorem acceptProb_le_one {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (x : Fin n → Bool) :
    acceptProb C x ≤ 1 := by
  have h := measureProb_le_measureProb_univ (C.run (initBasis x)) (lastQubitEvent n a true)
  rw [measureProb_univ, LayeredCircuit.norm_run, one_pow] at h
  exact h

theorem rejectProb_eq_one_sub_acceptProb {n a : ℕ} (C : LayeredCircuit (n + a + 1))
    (x : Fin n → Bool) :
    measureProb (C.run (initBasis x)) (lastQubitEvent n a false) = 1 - acceptProb C x := by
  have hc : lastQubitEvent n a false = (lastQubitEvent n a true)ᶜ := by
    ext y; simp [lastQubitEvent]
  rw [hc, measureProb_compl, LayeredCircuit.norm_run, one_pow]
  rfl

/-- `C` decides `f` with error at most `ε` (arXiv:2601.03243, §2). -/
def DecidesWithError {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool)
    (ε : ℝ) : Prop :=
  ∀ x, 1 - ε ≤ measureProb (C.run (initBasis x)) (lastQubitEvent n a (f x))

theorem decidesWithError_iff {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool)
    (ε : ℝ) :
    DecidesWithError C f ε ↔
      ∀ x, 1 - ε ≤ measureProb (C.run (initBasis x)) (lastQubitEvent n a (f x)) :=
  Iff.rfl

/-- `C` decides `f` with completeness `c` and soundness `s` (arXiv:2601.03243, §2). -/
def HasCompletenessSoundness {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool)
    (c s : ℝ) : Prop :=
  (∀ x, f x = true → c ≤ acceptProb C x) ∧ (∀ x, f x = false → acceptProb C x ≤ s)

theorem hasCompletenessSoundness_iff {n a : ℕ} (C : LayeredCircuit (n + a + 1))
    (f : BitString n → Bool) (c s : ℝ) :
    HasCompletenessSoundness C f c s ↔
      (∀ x, f x = true → c ≤ acceptProb C x) ∧ (∀ x, f x = false → acceptProb C x ≤ s) :=
  Iff.rfl

theorem decidesWithError_iff_completeness_soundness {n a : ℕ} (C : LayeredCircuit (n + a + 1))
    (f : BitString n → Bool) (ε : ℝ) :
    DecidesWithError C f ε ↔ HasCompletenessSoundness C f (1 - ε) ε := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h' := h x; rw [hx] at h'; exact h'
    · have h' := h x; rw [hx, rejectProb_eq_one_sub_acceptProb] at h'; linarith
  · rintro ⟨hc, hs⟩ x
    cases hfx : f x with
    | true => exact hc x hfx
    | false => rw [rejectProb_eq_one_sub_acceptProb]; linarith [hs x hfx]

/-- `C` exactly decides `f` (zero error). -/
def ExactlyDecides {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool) : Prop :=
  DecidesWithError C f 0

theorem exactlyDecides_iff {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool) :
    ExactlyDecides C f ↔ DecidesWithError C f 0 :=
  Iff.rfl

/-- `C` cleanly computes `f` on `n` input qubits, `a` ancillas, and `1` target qubit:
`C |x, 0^a, b⟩ = |x, 0^a, b ⊕ f(x)⟩` for all `x` and `b`. -/
def CleanComputes {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool) : Prop :=
  ∀ (x : BitString n) (b : Bool),
    C.run (Function.update (initBasis (a := a) x) (Fin.last (n + a)) b) =
      ket (Function.update (initBasis (a := a) x) (Fin.last (n + a)) (b ^^ f x))

theorem cleanComputes_iff {n a : ℕ} (C : LayeredCircuit (n + a + 1)) (f : BitString n → Bool) :
    CleanComputes C f ↔
      ∀ (x : BitString n) (b : Bool),
        C.run (Function.update (initBasis (a := a) x) (Fin.last (n + a)) b) =
          ket (Function.update (initBasis (a := a) x) (Fin.last (n + a)) (b ^^ f x)) :=
  Iff.rfl

theorem CleanComputes.exactlyDecides {n a : ℕ} {C : LayeredCircuit (n + a + 1)}
    {f : BitString n → Bool} (hC : CleanComputes C f) : ExactlyDecides C f := by
  intro x
  have hinit : Function.update (initBasis (a := a) x) (Fin.last (n + a)) false = initBasis x := by
    funext i
    by_cases hi : i = Fin.last (n + a)
    · subst hi; simp [initBasis]
    · simp [Function.update_of_ne hi]
  have hrun := hC x false
  rw [hinit, Bool.false_xor] at hrun
  rw [hrun, measureProb_ket, ite_eq_left]
  · simp
  · simp [lastQubitEvent]

/-- Exact constant-depth polynomial-size quantum circuit class over gate set `B`. -/
def ExactQClass (B : Set (Σ k, Gate k)) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
      C.IsOver B ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ ExactlyDecides C (L.slice n)}

theorem mem_exactQClass_iff {B : Set (Σ k, Gate k)} {L : Language Bool} :
    L ∈ ExactQClass B ↔
      ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver B ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ ExactlyDecides C (L.slice n) :=
  Iff.rfl

/-- Bounded-error (`1/3`) constant-depth polynomial-size quantum circuit class over `B`. -/
def BoundedQClass (B : Set (Σ k, Gate k)) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
      C.IsOver B ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ DecidesWithError C (L.slice n) (1 / 3)}

theorem mem_boundedQClass_iff {B : Set (Σ k, Gate k)} {L : Language Bool} :
    L ∈ BoundedQClass B ↔
      ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
        ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
          C.IsOver B ∧ C.depth ≤ d ∧ C.size ≤ s n ∧ DecidesWithError C (L.slice n) (1 / 3) :=
  Iff.rfl

/-- $\mathsf{EQAC}^0$: exact constant-depth polynomial-size $\mathsf{QAC}$ circuits. -/
abbrev EQAC0 : Set (Language Bool) := ExactQClass QACGateSet

/-- $\mathsf{BQAC}^0$: bounded-error constant-depth polynomial-size $\mathsf{QAC}$ circuits. -/
abbrev BQAC0 : Set (Language Bool) := BoundedQClass QACGateSet

/-- $\mathsf{EQNC}^0$: exact constant-depth polynomial-size $\mathsf{QNC}$ circuits. -/
abbrev EQNC0 : Set (Language Bool) := ExactQClass QNCGateSet

/-- $\mathsf{BQNC}^0$: bounded-error constant-depth polynomial-size $\mathsf{QNC}$ circuits. -/
abbrev BQNC0 : Set (Language Bool) := BoundedQClass QNCGateSet

/-- $\mathsf{EQNC}^0_{\mathrm{wf}}$: exact constant-depth polynomial-size
$\mathsf{QNC}_{\mathrm{wf}}$ circuits. -/
abbrev EQNC0_wf : Set (Language Bool) := ExactQClass QNCwfGateSet

/-- $\mathsf{BQNC}^0_{\mathrm{wf}}$: bounded-error constant-depth polynomial-size
$\mathsf{QNC}_{\mathrm{wf}}$ circuits. -/
abbrev BQNC0_wf : Set (Language Bool) := BoundedQClass QNCwfGateSet

/-- $\mathsf{EQTC}^0$: exact constant-depth polynomial-size $\mathsf{QTC}$ circuits. -/
abbrev EQTC0 : Set (Language Bool) := ExactQClass QTCGateSet

/-- $\mathsf{BQTC}^0$: bounded-error constant-depth polynomial-size $\mathsf{QTC}$ circuits. -/
abbrev BQTC0 : Set (Language Bool) := BoundedQClass QTCGateSet

/-- $\mathsf{EQAC}^0_{\mathrm{wf}}$: exact constant-depth polynomial-size $\mathsf{QAC}$ with
fanout. -/
abbrev EQAC0wf : Set (Language Bool) := ExactQClass QACwfGateSet

/-- $\mathsf{BQAC}^0_{\mathrm{wf}}$: bounded-error constant-depth polynomial-size $\mathsf{QAC}$
with fanout. -/
abbrev BQAC0wf : Set (Language Bool) := BoundedQClass QACwfGateSet

theorem exactQClass_subset_boundedQClass (B : Set (Σ k, Gate k)) :
    ExactQClass B ⊆ BoundedQClass B := by
  rintro L ⟨d, s, hs, h⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨a, C, hB, hd, hsz, hex⟩ := h n
  exact ⟨a, C, hB, hd, hsz, fun x => by linarith [hex x]⟩

theorem exactQClass_mono {B₁ B₂ : Set (Σ k, Gate k)} (h : B₁ ⊆ B₂) :
    ExactQClass B₁ ⊆ ExactQClass B₂ := by
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨a, C, hB, hd, hsz, hex⟩ := hC n
  exact ⟨a, C, C.isOver_mono h hB, hd, hsz, hex⟩

theorem boundedQClass_mono {B₁ B₂ : Set (Σ k, Gate k)} (h : B₁ ⊆ B₂) :
    BoundedQClass B₁ ⊆ BoundedQClass B₂ := by
  rintro L ⟨d, s, hs, hC⟩
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨a, C, hB, hd, hsz, hdec⟩ := hC n
  exact ⟨a, C, C.isOver_mono h hB, hd, hsz, hdec⟩

/-! ### Quantum States: $|0^n\rangle$, Nekomata, and $|W\rangle$ -/

/-- The all-zero computational basis string on `n` qubits. -/
@[expose] def zeroStr (n : ℕ) : Fin n → Bool := Function.const (Fin n) false

/-- The all-one computational basis string on `n` qubits. -/
@[expose] def oneStr (n : ℕ) : Fin n → Bool := Function.const (Fin n) true

@[simp] theorem zeroStr_apply (n : ℕ) (i : Fin n) : zeroStr n i = false := by rfl

@[simp] theorem oneStr_apply (n : ℕ) (i : Fin n) : oneStr n i = true := by rfl

/-- Split an `(n + m)`-bit string into its first `n` bits and last `m` bits. -/
@[expose] def splitBits {n m : ℕ} (z : Fin (n + m) → Bool) : (Fin n → Bool) × (Fin m → Bool) :=
  (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))

/-- Concatenate an `n`-bit string and an `m`-bit string. -/
@[expose] def joinBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  Fin.append x y

@[simp] theorem splitBits_fst {n m : ℕ} (z : Fin (n + m) → Bool) (i : Fin n) :
    (splitBits z).1 i = z (Fin.castAdd m i) := by rfl

@[simp] theorem splitBits_snd {n m : ℕ} (z : Fin (n + m) → Bool) (j : Fin m) :
    (splitBits z).2 j = z (Fin.natAdd n j) := by rfl

@[simp] theorem joinBits_castAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (i : Fin n) :
    joinBits x y (Fin.castAdd m i) = x i :=
  Fin.append_left x y i

@[simp] theorem joinBits_natAdd {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) (j : Fin m) :
    joinBits x y (Fin.natAdd n j) = y j :=
  Fin.append_right x y j

@[simp] theorem splitBits_joinBits {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    splitBits (joinBits x y) = (x, y) := by
  ext i <;> simp

@[simp] theorem joinBits_splitBits {n m : ℕ} (z : Fin (n + m) → Bool) :
    joinBits (splitBits z).1 (splitBits z).2 = z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

/-- Tensor product of an `n`-qubit state and an `m`-qubit state as an `(n + m)`-qubit state. -/
noncomputable def tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun z => ψ.ofLp (splitBits z).1 * φ.ofLp (splitBits z).2

@[simp] theorem tensorState_apply {n m : ℕ} (ψ : Qubits n) (φ : Qubits m)
    (z : Fin (n + m) → Bool) :
    (tensorState ψ φ).ofLp z = ψ.ofLp (splitBits z).1 * φ.ofLp (splitBits z).2 := by
  simp [tensorState]

theorem tensorState_ket {n m : ℕ} (x : Fin n → Bool) (y : Fin m → Bool) :
    tensorState (ket x) (ket y) = ket (joinBits x y) := by
  ext z
  simp only [tensorState_apply, ket_apply, splitBits, joinBits]
  have hiff : z = Fin.append x y ↔
      (fun i : Fin n => z (Fin.castAdd m i)) = x ∧
        (fun j : Fin m => z (Fin.natAdd n j)) = y := by
    constructor
    · rintro rfl
      exact ⟨funext fun i => by simp, funext fun j => by simp⟩
    · rintro ⟨h1, h2⟩
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using congrFun h1 i
      · simpa using congrFun h2 j
  rw [if_congr hiff rfl rfl]
  by_cases h1 : (fun i : Fin n => z (Fin.castAdd m i)) = x <;>
    by_cases h2 : (fun j : Fin m => z (Fin.natAdd n j)) = y <;> simp [h1, h2]

theorem norm_tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorState ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let eqv : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
      { toFun := splitBits
        invFun := fun p => joinBits p.1 p.2
        left_inv := fun z => by
          funext k
          refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [splitBits, joinBits]
        right_inv := fun ⟨x, y⟩ => by
          ext i <;> simp [splitBits, joinBits] }
    simp_rw [tensorState_apply]
    rw [Fintype.sum_equiv eqv
      (fun z => ‖ψ.ofLp (splitBits z).1 * φ.ofLp (splitBits z).2‖ ^ 2)
      (fun p => ‖ψ.ofLp p.1 * φ.ofLp p.2‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hnn : 0 ≤ ‖ψ‖ * ‖φ‖ := mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)
  nlinarith [norm_nonneg (tensorState ψ φ), hnn]

/-- `ψ` is an `n`-qubit **nekomata** on `n + m` qubits (arXiv:2601.03243, §2):
`ψ = (1 / √2) |0^n⟩|φ₀⟩ + (1 / √2) |1^n⟩|φ₁⟩` for normalized `m`-qubit states `φ₀, φ₁`. -/
def IsNekomata (n m : ℕ) (ψ : Qubits (n + m)) : Prop :=
  ∃ φ₀ φ₁ : Qubits m, ‖φ₀‖ = 1 ∧ ‖φ₁‖ = 1 ∧
    ψ = ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀ +
        ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁

theorem isNekomata_iff {n m : ℕ} {ψ : Qubits (n + m)} :
    IsNekomata n m ψ ↔
      ∃ φ₀ φ₁ : Qubits m, ‖φ₀‖ = 1 ∧ ‖φ₁‖ = 1 ∧
        ψ = ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (zeroStr n)) φ₀ +
            ((Real.sqrt 2 : ℂ)⁻¹) • tensorState (ket (oneStr n)) φ₁ :=
  Iff.rfl

/-- The circuit `C` prepares `ψ` with `a` clean ancillas: `C |0^n⟩|0^a⟩ = |ψ⟩|0^a⟩`. -/
def PreparesState {n a : ℕ} (C : LayeredCircuit (n + a)) (ψ : Qubits n) : Prop :=
  C.run (zeroStr (n + a)) = tensorState ψ (ket (zeroStr a))

theorem preparesState_iff {n a : ℕ} {C : LayeredCircuit (n + a)} {ψ : Qubits n} :
    PreparesState C ψ ↔ C.run (zeroStr (n + a)) = tensorState ψ (ket (zeroStr a)) :=
  Iff.rfl

/-- The indicator basis string `e_i` of length `n` with a single `true` at coordinate `i`. -/
@[expose] def basisVec {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

@[simp] theorem basisVec_apply {n : ℕ} (i j : Fin n) :
    basisVec i j = decide (j = i) := by rfl

/-- The `n`-qubit $|W\rangle$ state `(1 / √n) ∑_{i ∈ [n]} |e_i⟩` (arXiv:2601.03243, §1, §4). -/
@[expose] noncomputable def wState (n : ℕ) : Qubits n :=
  ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • ∑ i : Fin n, ket (basisVec i)

theorem wState_eq_smul_sum (n : ℕ) :
    wState n = ((Real.sqrt (n : ℝ) : ℂ)⁻¹) • ∑ i : Fin n, ket (basisVec i) :=
  rfl

theorem norm_wState {n : ℕ} (hn : 1 ≤ n) : ‖wState n‖ = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ‖wState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hval : ∀ x : Fin n → Bool,
        (wState n).ofLp x = if weight x = 1 then ((Real.sqrt n : ℂ)⁻¹) else 0 := by
      intro x
      simp only [wState, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
        ket_apply, smul_eq_mul]
      by_cases hw : weight x = 1
      · rw [ite_eq_left hw]
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
        have hxi : x = basisVec i := by
          funext j
          have hj : j ∈ Finset.univ.filter (fun k => x k = true) ↔ j = i := by
            rw [hi, Finset.mem_singleton]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          cases hxj : x j <;> simp [basisVec, ← hj, hxj]
        rw [Finset.sum_eq_single i]
        · simp [hxi]
        · intro j _ hji
          rw [ite_eq_right]
          intro heq
          have h1 := congrFun (hxi.symm.trans heq) i
          simp [basisVec, Ne.symm hji] at h1
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right hw]
        have hzero : ∀ i : Fin n, x ≠ basisVec i := by
          rintro i rfl
          apply hw
          simp [weight, Finset.filter_eq']
        simp [hzero]
    simp_rw [hval]
    have hcard : (Finset.univ.filter fun x : Fin n → Bool => weight x = 1).card = n := by
      have := BitString.card_weightLayer (n := n) 1
      simpa [BitString.weightLayer] using this
    simp_rw [apply_ite norm, norm_zero, apply_ite (fun r : ℝ => r ^ 2), zero_pow two_ne_zero]
    rw [← Finset.sum_filter]
    have hnorm : ‖((Real.sqrt (n : ℝ) : ℂ)⁻¹)‖ ^ 2 = (n : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hn'.le]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, hnorm]
    exact mul_inv_cancel₀ hn'.ne'
  nlinarith [norm_nonneg (wState n)]

/-! ### Classical Function Gadgets, Symmetric-Gate Circuits, and `BQAC⁰ ∘ NC⁰` -/

/-- The `m`-copy lifting `f^{↑ m} : ({0,1}^n)^m → {0,1}` (arXiv:2601.03243, Eq. (eq:f_lift)):
equals `f(x^{(1)})` if all `m` copies are equal, and `false` otherwise. -/
@[expose] def copyLift {n : ℕ} (f : BitString n → Bool) (m : ℕ) : BitString (m * n) → Bool :=
  fun z =>
    let block (r : Fin m) : BitString n := fun i => z ⟨r.1 * n + i.1, by
      have hr : r.1 + 1 ≤ m := r.2
      nlinarith [i.2]⟩
    if hm : 0 < m then
      if ∀ r : Fin m, block r = block ⟨0, hm⟩ then f (block ⟨0, hm⟩) else false
    else false

theorem copyLift_eq_ite {n m : ℕ} (hm : 0 < m) (f : BitString n → Bool)
    (z : BitString (m * n)) :
    copyLift f m z =
      if ∀ r : Fin m,
          (fun i : Fin n => z ⟨r.1 * n + i.1, by have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩) =
          (fun i : Fin n => z ⟨0 * n + i.1, by nlinarith [i.2]⟩) then
        f (fun i : Fin n => z ⟨0 * n + i.1, by nlinarith [i.2]⟩)
      else false := by
  simp only [copyLift, hm, ↓reduceDIte]

theorem copyLift_eq_of_eq {n m : ℕ} (hm : 0 < m) (f : BitString n → Bool)
    (z : BitString (m * n)) (x : BitString n)
    (hblock : ∀ (r : Fin m) (i : Fin n),
      z ⟨r.1 * n + i.1, by have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩ = x i) :
    copyLift f m z = f x := by
  simp only [copyLift, hm, ↓reduceDIte]
  have hall : ∀ r : Fin m, (fun i : Fin n =>
      z ⟨r.1 * n + i.1, by have hr : r.1 + 1 ≤ m := r.2; nlinarith [i.2]⟩) = x :=
    fun r => funext fun i => hblock r i
  rw [ite_eq_left (fun r => (hall r).trans (hall ⟨0, hm⟩).symm), hall ⟨0, hm⟩]

theorem copyLift_eq_false_of_ne {n m : ℕ} (hm : 0 < m) (f : BitString n → Bool)
    (z : BitString (m * n)) (r₁ r₂ : Fin m) (i : Fin n)
    (hne : z ⟨r₁.1 * n + i.1, by have hr : r₁.1 + 1 ≤ m := r₁.2; nlinarith [i.2]⟩ ≠
      z ⟨r₂.1 * n + i.1, by have hr : r₂.1 + 1 ≤ m := r₂.2; nlinarith [i.2]⟩) :
    copyLift f m z = false := by
  simp only [copyLift, hm, ↓reduceDIte]
  rw [ite_eq_right]
  intro hall
  have h1 := congrFun (hall r₁) i
  have h2 := congrFun (hall r₂) i
  exact hne (h1.trans h2.symm)

@[simp] theorem copyLift_zero {n : ℕ} (f : BitString n → Bool) (z : BitString (0 * n)) :
    copyLift f 0 z = false := by
  simp [copyLift]

/-- The indexing function `Ind : {0,1}^{2^ℓ + ℓ} → {0,1}` returning bit `i` of the first `2^ℓ`
bits (arXiv:2601.03243, Appendix B). -/
def indFunc (ℓ : ℕ) : BitString (2 ^ ℓ + ℓ) → Bool :=
  fun z =>
    let idx : ℕ := ∑ j : Fin ℓ, (z ⟨2 ^ ℓ + j.1, by omega⟩).toNat * 2 ^ j.1
    have hidx : idx < 2 ^ ℓ := by
      have hle : idx ≤ ∑ j : Fin ℓ, 2 ^ j.1 :=
        Finset.sum_le_sum fun j _ => by cases z ⟨2 ^ ℓ + j.1, by omega⟩ <;> simp
      have hgeom : ∑ j : Fin ℓ, 2 ^ j.1 < 2 ^ ℓ := by
        clear hle idx z
        induction ℓ with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega
      omega
    z ⟨idx, by omega⟩

theorem indFunc_joinBits {ℓ : ℕ} (tab : BitString (2 ^ ℓ)) (y : BitString ℓ)
    (h : ∑ j : Fin ℓ, (y j).toNat * 2 ^ j.1 < 2 ^ ℓ) :
    indFunc ℓ (joinBits tab y) = tab ⟨∑ j : Fin ℓ, (y j).toNat * 2 ^ j.1, h⟩ := by
  dsimp only [indFunc]
  have hbit : ∀ j : Fin ℓ, (joinBits tab y) ⟨2 ^ ℓ + j.1, by omega⟩ = y j := fun j => by
    have : (⟨2 ^ ℓ + j.1, by omega⟩ : Fin (2 ^ ℓ + ℓ)) = Fin.natAdd (2 ^ ℓ) j := Fin.ext rfl
    rw [this, joinBits_natAdd]
  simp_rw [hbit]
  have hcast : (⟨∑ j : Fin ℓ, (y j).toNat * 2 ^ j.1, by omega⟩ : Fin (2 ^ ℓ + ℓ)) =
      Fin.castAdd ℓ ⟨∑ j : Fin ℓ, (y j).toNat * 2 ^ j.1, h⟩ := Fin.ext rfl
  rw [hcast, joinBits_castAdd]

/-- The basis of all symmetric Boolean gates of arbitrary arity (arXiv:2601.03243, §4.2). -/
structure SymOp where
  /-- Gate fan-in. -/
  arity : ℕ
  /-- Value on each Hamming weight `0, ..., arity`. -/
  table : Fin (arity + 1) → Bool

/-- Signature of all symmetric Boolean gates. -/
abbrev symSignature : Signature := ⟨SymOp, SymOp.arity⟩

/-- Boolean interpretation of symmetric gates. -/
def symInterpretation : Interpretation symSignature Bool :=
  fun op x => op.table ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩

@[simp] theorem symInterpretation_apply (op : SymOp) (x : BitString op.arity) :
    symInterpretation op x = op.table ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩ := by
  rfl

/-- `SymAC⁰`: the class of symmetric languages in `AC⁰` (arXiv:2601.03243, §3.2). -/
def SymAC0 : Set (Language Bool) :=
  {L | L ∈ AC0 ∧ ∀ n, BooleanFunction.IsSymmetric (L.slice n)}

theorem mem_SymAC0_iff {L : Language Bool} :
    L ∈ SymAC0 ↔ L ∈ AC0 ∧ ∀ n, BooleanFunction.IsSymmetric (L.slice n) :=
  Iff.rfl

/-- `BQAC⁰ ∘ NC⁰`: languages decided by a constant-depth polynomial-size `QAC` circuit applied
to the output of a constant-depth polynomial-size constant-fanin classical `NC⁰` circuit
(arXiv:2601.03243, Theorem `thm:poly_copies`). -/
def BQAC0_comp_NC0 : Set (Language Bool) :=
  {L | ∃ (d₁ d₂ : ℕ) (m s₁ s₂ : ℕ → ℕ),
    PolynomiallyBounded m ∧ PolynomiallyBounded s₁ ∧ PolynomiallyBounded s₂ ∧
    ∀ n, ∃ (P : Circuits.Circuit Boolean.signature n (m n)) (a : ℕ)
      (Q : LayeredCircuit (m n + a + 1)),
      P.depth ≤ d₁ ∧ P.size ≤ s₁ n ∧
      Q.IsOver QACGateSet ∧ Q.depth ≤ d₂ ∧ Q.size ≤ s₂ n ∧
      ∀ x : BitString n,
        (2 / 3 : ℝ) ≤ measureProb (Q.run (initBasis (P.eval Boolean.interpretation x)))
          (lastQubitEvent (m n) a (L.slice n x))}

theorem mem_BQAC0_comp_NC0_iff {L : Language Bool} :
    L ∈ BQAC0_comp_NC0 ↔
      ∃ (d₁ d₂ : ℕ) (m s₁ s₂ : ℕ → ℕ),
        PolynomiallyBounded m ∧ PolynomiallyBounded s₁ ∧ PolynomiallyBounded s₂ ∧
        ∀ n, ∃ (P : Circuits.Circuit Boolean.signature n (m n)) (a : ℕ)
          (Q : LayeredCircuit (m n + a + 1)),
          P.depth ≤ d₁ ∧ P.size ≤ s₁ n ∧
          Q.IsOver QACGateSet ∧ Q.depth ≤ d₂ ∧ Q.size ≤ s₂ n ∧
          ∀ x : BitString n,
            (2 / 3 : ℝ) ≤ measureProb (Q.run (initBasis (P.eval Boolean.interpretation x)))
              (lastQubitEvent (m n) a (L.slice n x)) :=
  Iff.rfl

/-! ### Elementary Placed Gates and Clean Uncomputation -/

/-- Place an arbitrary single-qubit gate `U` on qubit `j`. -/
noncomputable def placedSingle {n : ℕ} (U : Gate 1) (j : Fin n) : PlacedGate n :=
  ⟨1, U, ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩⟩

/-- A placed `NOT` gate on qubit `j`. -/
noncomputable def placedNot {n : ℕ} (j : Fin n) : PlacedGate n :=
  placedSingle Gate.not j

/-- A placed `H` gate on qubit `j`. -/
noncomputable def placedH {n : ℕ} (j : Fin n) : PlacedGate n :=
  placedSingle Gate.hadamard j

/-- A placed `Z` gate on qubit `j`. -/
@[expose] noncomputable def placedZ {n : ℕ} (j : Fin n) : PlacedGate n :=
  placedSingle Gate.pauliZ j

/-- A placed `CNOT` gate from control `c` to target `t` (`c ≠ t`). -/
noncomputable def placedCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, genToffoli 1, ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

theorem placedSingle_eval_ket {n : ℕ} (U : Gate 1) (j : Fin n) (x : Fin n → Bool) :
    (placedSingle U j).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x j) •
          ket (Function.update x j false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x j) •
          ket (Function.update x j true) := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩
  have hw : ∀ i : Fin 1, w i = j := fun _ => rfl
  change (PlacedGate.mk 1 U w).eval (ket x) = _
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, hw]
  have hcond : (∀ k, (¬∃ _ : Fin 1, j = k) → y k = x k) ↔ ∀ k, k ≠ j → y k = x k := by
    constructor
    · intro h k hk; exact h k fun ⟨_, hjk⟩ => hk hjk.symm
    · intro h k hk; exact h k fun hkj => hk ⟨0, hkj.symm⟩
  rw [if_congr hcond rfl rfl]
  by_cases hagree : ∀ k, k ≠ j → y k = x k
  · rw [ite_eq_left hagree]
    have hcomp_y : y ∘ w = fun _ => y j := funext fun _ => rfl
    have hcomp_x : x ∘ w = fun _ => x j := funext fun _ => rfl
    have hEq (b : Bool) : y = Function.update x j b ↔ y j = b := by
      constructor
      · rintro rfl; simp
      · intro hyj
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [hyj]
        · rw [Function.update_of_ne hkj]; exact hagree k hkj
    rw [hcomp_y, hcomp_x, if_congr (hEq false) rfl rfl, if_congr (hEq true) rfl rfl]
    cases y j <;> simp
  · rw [ite_eq_right hagree]
    have hne (b : Bool) : y ≠ Function.update x j b := by
      rintro rfl
      exact hagree fun k hk => Function.update_of_ne hk b x
    simp [hne false, hne true]

theorem placedNot_eval_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (placedNot j).eval (ket x) = ket (Function.update x j (!x j)) := by
  rw [placedNot, placedSingle_eval_ket]
  have hval (b c : Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) (fun _ => c) =
        if b = !c then 1 else 0 := by
    simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
  rw [hval false (x j), hval true (x j)]
  cases x j <;> simp

theorem placedZ_eval_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (placedZ j).eval (ket x) = (if x j then (-1 : ℂ) else 1) • ket x := by
  rw [placedZ, placedSingle_eval_ket]
  simp only [Gate.pauliZ_apply]
  cases hxj : x j <;> simp [← hxj]

theorem placedPhase_eval_ket {n : ℕ} (θ : ℝ) (j : Fin n) (x : Fin n → Bool) :
    (placedSingle (phaseGate θ) j).eval (ket x) =
      (if x j then Complex.exp (θ * Complex.I) else 1) • ket x := by
  rw [placedSingle_eval_ket]
  simp only [phaseGate_apply]
  cases hxj : x j <;> simp [← hxj]

theorem placedH_eval_ket {n : ℕ} (j : Fin n) (x : Fin n → Bool) :
    (placedH j).eval (ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) • ket (Function.update x j false) +
        ((if x j then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) •
          ket (Function.update x j true) := by
  rw [placedH, placedSingle_eval_ket]
  simp only [Gate.hadamard_apply]
  cases x j <;> simp

theorem placedRotY_eval_ket {n : ℕ} (θ : ℝ) (j : Fin n) (x : Fin n → Bool) :
    (placedSingle (rotYGate θ) j).eval (ket x) =
      (if x j then -(Real.sin θ : ℂ) else (Real.cos θ : ℂ)) • ket (Function.update x j false) +
        (if x j then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) • ket (Function.update x j true) := by
  rw [placedSingle_eval_ket]
  simp only [rotYGate_apply]
  rfl

theorem placedReflectY_eval_ket {n : ℕ} (θ : ℝ) (j : Fin n) (x : Fin n → Bool) :
    (placedSingle (reflectYGate θ) j).eval (ket x) =
      (if x j then (Real.sin θ : ℂ) else (Real.cos θ : ℂ)) • ket (Function.update x j false) +
        (if x j then -(Real.cos θ : ℂ) else (Real.sin θ : ℂ)) • ket (Function.update x j true) := by
  rw [placedSingle_eval_ket]
  simp only [reflectYGate_apply]
  rfl

/-- Place a `(k + 1)`-qubit Boolean oracle gate `U_f` on wires `w`. -/
noncomputable def placedBooleanGate {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (w : Fin (k + 1) ↪ Fin n) : PlacedGate n :=
  ⟨k + 1, booleanGate f, w⟩

theorem placedBooleanGate_eval_ket {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (w : Fin (k + 1) ↪ Fin n) (x : Fin n → Bool) :
    (placedBooleanGate f w).eval (ket x) =
      ket (Function.update x (w (Fin.last k))
        (x (w (Fin.last k)) ^^ f (fun i => x (w i.castSucc)))) := by
  have hinv : Function.Involutive
      (fun u : Fin (k + 1) → Bool =>
        Function.update u (Fin.last k) (u (Fin.last k) ^^ f (fun i => u i.castSucc))) := by
    intro u; funext i
    by_cases hi : i = Fin.last k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have heval := PlacedGate.eval_ofPerm_ket (σ := hinv.toPerm _) w x
  change (PlacedGate.mk (k + 1) (Gate.ofPerm (hinv.toPerm _)) w).eval (ket x) = _
  rw [heval]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin (k + 1), w i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    by_cases hi : i = Fin.last k
    · subst hi; simp [Function.update_self]
    · have hne : w i ≠ w (Fin.last k) := fun h => hi (w.injective h)
      simp [Function.update_of_ne hi, Function.update_of_ne hne]
  · have hne : j ≠ w (Fin.last k) := fun h => hj ⟨Fin.last k, h.symm⟩
    rw [splitEquiv_symm_apply_of_not w _ _ j hj, splitEquiv_apply_snd, Function.update_of_ne hne]

/-- Place an `(k + 1)`-qubit quantum fanout gate `F_k` on wires `w`. -/
noncomputable def placedFanoutGate {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) : PlacedGate n :=
  ⟨k + 1, fanoutGate k, w⟩

theorem placedFanoutGate_eval_ket {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Fin n → Bool) :
    (placedFanoutGate w).eval (ket x) =
      ket (fun j => if ∃ i : Fin k, w i.succ = j then x j ^^ x (w 0) else x j) := by
  have hinv : Function.Involutive
      (fun u : Fin (k + 1) → Bool => fun i => if i = 0 then u 0 else u i ^^ u 0) := by
    intro u; funext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  have heval := PlacedGate.eval_ofPerm_ket (σ := hinv.toPerm _) w x
  change (PlacedGate.mk (k + 1) (Gate.ofPerm (hinv.toPerm _)) w).eval (ket x) = _
  rw [heval]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin (k + 1), w i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [splitEquiv_symm_apply_wire]
    refine Fin.cases ?_ (fun r => ?_) i
    · have hno : ¬∃ r : Fin k, w r.succ = w 0 := by
        rintro ⟨r, hr⟩; exact Fin.succ_ne_zero r (w.injective hr)
      simp only [Function.Involutive.coe_toPerm, Function.comp_apply, ↓reduceIte, hno]
    · simp only [Function.Involutive.coe_toPerm, Function.comp_apply, Fin.succ_ne_zero, ↓reduceIte]
      rw [ite_eq_left ⟨r, rfl⟩]
  · have hno : ¬∃ r : Fin k, w r.succ = j := fun ⟨r, hr⟩ => hj ⟨r.succ, hr⟩
    rw [splitEquiv_symm_apply_of_not w _ _ j hj, splitEquiv_apply_snd, ite_eq_right hno]

theorem placedCNOT_eval_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placedCNOT c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  let w : Fin 2 ↪ Fin n := ⟨fun i => if i = 0 then c else t, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have h0 : w 0 = c := rfl
  have h1 : w (Fin.last 1) = t := rfl
  have heq := placedBooleanGate_eval_ket (fun u : Fin 1 → Bool => decide (∀ i, u i = true)) w x
  change (placedBooleanGate (fun u : Fin 1 → Bool => decide (∀ i, u i = true)) w).eval (ket x) = _
  rw [heq, h1]
  congr 1
  funext j
  by_cases hj : j = t
  · subst hj
    simp only [Function.update_self, Fin.forall_fin_one, Fin.castSucc_zero, h0]
    cases x c <;> simp
  · simp [Function.update_of_ne hj]

/-- Apply a family of single-qubit gates `U i` simultaneously on all `n` qubits in depth `1`. -/
@[expose] noncomputable def singleLayer {n : ℕ} (U : Fin n → Gate 1) : LayeredCircuit n :=
  LayeredCircuit.ofLayer ((List.finRange n).map fun i => placedSingle (U i) i) (by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {x y} hne =>
      placedGateDisjoint_iff.mpr fun _ _ => hne)

theorem singleLayer_depth {n : ℕ} (U : Fin n → Gate 1) : (singleLayer U).depth = 1 :=
  LayeredCircuit.depth_ofLayer _ _

theorem singleLayer_gateCount {n : ℕ} (U : Fin n → Gate 1) : (singleLayer U).gateCount = n := by
  simp [singleLayer]

theorem singleLayer_isOver {n : ℕ} {B : Set (Σ k, Gate k)} (U : Fin n → Gate 1)
    (hB : ∀ i, (⟨1, U i⟩ : Σ k, Gate k) ∈ B) : (singleLayer U).IsOver B := by
  refine LayeredCircuit.isOver_ofLayer _ _ fun g hg => ?_
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact hB i

theorem singleLayer_eval_ket_apply {n : ℕ} (U : Fin n → Gate 1) (x y : Fin n → Bool) :
    ((singleLayer U).eval (ket x)).ofLp y =
      ∏ i : Fin n, (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ => y i) (fun _ => x i) := by
  have hprod : ∀ (L : List (Fin n)), L.Nodup →
      ∀ (x y : Fin n → Bool),
        (Circuit.eval (L.map fun i => placedSingle (U i) i) (ket x)).ofLp y =
          if ∀ j, j ∉ L → y j = x j then
            (L.map fun i => (U i : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
              (fun _ => y i) (fun _ => x i)).prod
          else 0 := by
    intro L hnd
    induction L with
    | nil =>
      intro x y
      simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
        forall_const, List.prod_nil]
      exact if_congr funext_iff rfl rfl
    | cons i L ih =>
      intro x y
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hiL, hndL⟩
      rw [List.map_cons, Circuit.eval_cons, placedSingle_eval_ket, map_add, map_smul, map_smul]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ih hndL]
      have hcond (b : Bool) : (∀ j, j ∉ L → y j = Function.update x i b j) ↔
          (y i = b ∧ ∀ j, j ∉ i :: L → y j = x j) := by
        constructor
        · intro h
          refine ⟨by simpa [Function.update_self] using h i hiL, fun j hj => ?_⟩
          have hji : j ≠ i := fun heq => hj (heq ▸ List.mem_cons_self ..)
          have hjL : j ∉ L := fun hmem => hj (List.mem_cons_of_mem _ hmem)
          simpa [Function.update_of_ne hji] using h j hjL
        · rintro ⟨hyi, hrest⟩ j hjL
          by_cases hji : j = i
          · subst hji; simp [hyi]
          · rw [Function.update_of_ne hji]
            exact hrest j (by simp [hji, hjL])
      have hmap (b : Bool) :
          (L.map fun k => (U k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y k) (fun _ => Function.update x i b k)) =
          (L.map fun k => (U k : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y k) (fun _ => x k)) :=
        List.map_congr_left fun k hk => by
          have hki : k ≠ i := fun heq => hiL (heq ▸ hk)
          simp [Function.update_of_ne hki]
      rw [if_congr (hcond false) rfl rfl, if_congr (hcond true) rfl rfl, hmap false, hmap true]
      by_cases hrest : ∀ j, j ∉ i :: L → y j = x j
      · rw [ite_eq_left hrest]
        rw [if_congr (and_iff_left hrest) rfl rfl, if_congr (and_iff_left hrest) rfl rfl]
        cases hyi : y i <;> simp [hyi]
      · rw [ite_eq_right hrest]
        have hfalse : ¬(y i = false ∧ ∀ j, j ∉ i :: L → y j = x j) := fun h => hrest h.2
        have htrue : ¬(y i = true ∧ ∀ j, j ∉ i :: L → y j = x j) := fun h => hrest h.2
        rw [ite_eq_right hfalse, ite_eq_right htrue]
        simp
  have h := hprod (List.finRange n) (List.nodup_finRange n) x y
  have hall : ∀ j : Fin n, j ∉ List.finRange n → y j = x j := fun j hj =>
    absurd (List.mem_finRange j) hj
  rw [ite_eq_left hall] at h
  rw [singleLayer, LayeredCircuit.eval_ofLayer, h, Finset.prod_eq_multiset_prod]
  change ((List.finRange n).map _).prod = _
  rw [← Multiset.prod_coe]
  rfl

theorem placedSingle_mem_QACGateSet {n : ℕ} (U : Gate 1) (j : Fin n) :
    (⟨(placedSingle U j).arity, (placedSingle U j).gate⟩ : Σ k, Gate k) ∈ QACGateSet :=
  single_mem_QACGateSet U

theorem placedNot_mem_QACGateSet {n : ℕ} (j : Fin n) :
    (⟨(placedNot j).arity, (placedNot j).gate⟩ : Σ k, Gate k) ∈ QACGateSet :=
  single_mem_QACGateSet Gate.not

theorem placedH_mem_QACGateSet {n : ℕ} (j : Fin n) :
    (⟨(placedH j).arity, (placedH j).gate⟩ : Σ k, Gate k) ∈ QACGateSet :=
  single_mem_QACGateSet Gate.hadamard

theorem placedZ_mem_QACGateSet {n : ℕ} (j : Fin n) :
    (⟨(placedZ j).arity, (placedZ j).gate⟩ : Σ k, Gate k) ∈ QACGateSet :=
  single_mem_QACGateSet Gate.pauliZ

theorem placedCNOT_mem_QACGateSet {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ : Σ k, Gate k) ∈ QACGateSet :=
  genToffoli_mem_QACGateSet le_rfl

theorem placedH_eval_eval {n : ℕ} (j : Fin n) (ψ : Qubits n) :
    (placedH j).eval ((placedH j).eval ψ) = ψ := by
  have hm : (placedH j).matrix * (placedH j).matrix = 1 := by
    rw [placedH, placedSingle, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one]
  simp only [PlacedGate.eval, ← unitaryEquiv_mul, hm, unitaryEquiv_one]

/-- Place a generalized Toffoli gate `U_{AND_k}` on wires `w`. -/
noncomputable def placedGenToffoli {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) : PlacedGate n :=
  placedBooleanGate (fun u : Fin k → Bool => decide (∀ i, u i = true)) w

theorem placedGenToffoli_mem_QACGateSet {n k : ℕ} (hk : 1 ≤ k) (w : Fin (k + 1) ↪ Fin n) :
    (⟨(placedGenToffoli w).arity, (placedGenToffoli w).gate⟩ : Σ m, Gate m) ∈ QACGateSet :=
  genToffoli_mem_QACGateSet hk

theorem placedGenToffoli_eval_ket {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Fin n → Bool) :
    (placedGenToffoli w).eval (ket x) =
      ket (Function.update x (w (Fin.last k))
        (x (w (Fin.last k)) ^^ decide (∀ i : Fin k, x (w i.castSucc) = true))) :=
  placedBooleanGate_eval_ket _ w x

/-- If every single-qubit gate `U i` is self-inverse (`U i * U i = 1`), then `singleLayer U`
is involutive on all states. -/
theorem singleLayer_eval_eval_of_mul_self {n : ℕ} (U : Fin n → Gate 1)
    (hU : ∀ i, U i * U i = 1) (ψ : Qubits n) :
    (singleLayer U).eval ((singleLayer U).eval ψ) = ψ := by
  have hsq : ∀ (L : List (Fin n)), L.Nodup →
      ∀ ψ : Qubits n,
        Quantum.Circuit.eval (L.map fun i => placedSingle (U i) i)
          (Quantum.Circuit.eval (L.map fun i => placedSingle (U i) i) ψ) = ψ := by
    intro L hnd
    induction L with
    | nil => intro ψ; simp
    | cons i L ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hiL, hndL⟩
      have hcomm : ∀ g ∈ L.map fun j => placedSingle (U j) j,
          PlacedGateDisjoint g (placedSingle (U i) i) := by
        intro g hg
        rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
        exact placedGateDisjoint_iff.mpr fun _ _ heq => hiL ((show j = i from heq) ▸ hj)
      have hM2 : (placedSingle (U i) i).matrix * (placedSingle (U i) i).matrix = 1 := by
        rw [placedSingle, PlacedGate.matrix, ← map_mul, hU i, map_one]
      intro ψ
      simp only [List.map_cons, Quantum.Circuit.eval_cons]
      have hswap : Quantum.Circuit.eval (L.map fun j => placedSingle (U j) j)
          ((placedSingle (U i) i).eval ψ) =
          (placedSingle (U i) i).eval
            (Quantum.Circuit.eval (L.map fun j => placedSingle (U j) j) ψ) := by
        simp only [Quantum.Circuit.eval, PlacedGate.eval, ← unitaryEquiv_mul]
        have hmat : Quantum.Circuit.matrix (L.map fun j => placedSingle (U j) j) *
            (placedSingle (U i) i).matrix =
            (placedSingle (U i) i).matrix *
              Quantum.Circuit.matrix (L.map fun j => placedSingle (U j) j) := by
          have hc := circuit_matrix_mul_comm_of_disjoint
            (C₁ := L.map fun j => placedSingle (U j) j) (C₂ := [placedSingle (U i) i])
            fun g₁ hg₁ g₂ hg₂ => by
              simp only [List.mem_singleton] at hg₂; subst hg₂; exact hcomm g₁ hg₁
          simpa using hc
        rw [hmat]
      rw [hswap]
      have hc : (placedSingle (U i) i).eval
          ((placedSingle (U i) i).eval
            (Quantum.Circuit.eval (L.map fun j => placedSingle (U j) j) ψ)) =
          Quantum.Circuit.eval (L.map fun j => placedSingle (U j) j) ψ := by
        simp only [PlacedGate.eval, ← unitaryEquiv_mul, hM2, unitaryEquiv_one]
      rw [hc, ih hndL]
  rw [singleLayer, LayeredCircuit.eval_ofLayer, LayeredCircuit.eval_ofLayer]
  exact hsq (List.finRange n) (List.nodup_finRange n) ψ

/-- **Standard uncomputation for exact quantum circuits** (arXiv:2601.03243, §2):
If a depth-`d` circuit `C` over an inverse-closed gate set containing `CNOT` (`genToffoli 1`)
exactly decides `f : {0,1}^n → {0,1}` with `a` ancillas, then there is a circuit `C'` of depth
`2 d + 1` and gate count `2 C.gateCount + 1` on `n + (a + 1) + 1` qubits that cleanly computes
`f` (`C' |x, 0^{a+1}, b⟩ = |x, 0^{a+1}, b ⊕ f(x)⟩`). -/
theorem clean_of_exactlyDecides {B : Set (Σ k, Gate k)}
    (hBinv : LayeredCircuit.GateSetInvClosed B)
    (hCNOT : (⟨2, genToffoli 1⟩ : Σ k, Gate k) ∈ B)
    {n a : ℕ} {f : BitString n → Bool} {C : LayeredCircuit (n + a + 1)}
    (hCB : C.IsOver B) (hC : ExactlyDecides C f) :
    ∃ C' : LayeredCircuit (n + (a + 1) + 1),
      C'.IsOver B ∧ C'.depth = 2 * C.depth + 1 ∧
      C'.gateCount = 2 * C.gateCount + 1 ∧ CleanComputes C' f := by
  let e : Fin (n + a + 1) ↪ Fin (n + (a + 1) + 1) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩
  let outOld : Fin (n + (a + 1) + 1) := ⟨n + a, by omega⟩
  let outNew : Fin (n + (a + 1) + 1) := Fin.last (n + (a + 1))
  have hne : outOld ≠ outNew := by
    intro h; have := congrArg Fin.val h; simp [outOld, outNew] at this
  let C1 : LayeredCircuit (n + (a + 1) + 1) := C.mapWires e
  let cnotLayer : LayeredCircuit (n + (a + 1) + 1) :=
    LayeredCircuit.ofGate (placedCNOT outOld outNew hne)
  let C' : LayeredCircuit (n + (a + 1) + 1) := (C1.comp cnotLayer).comp C1.dagger
  refine ⟨C', ?_, ?_, ?_, ?_⟩
  · exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires e hCB)
        (LayeredCircuit.isOver_ofGate hCNOT))
      (LayeredCircuit.isOver_dagger hBinv (LayeredCircuit.isOver_mapWires e hCB))
  · simp [C', C1, cnotLayer]; ring
  · simp [C', C1, cnotLayer]; ring
  · intro x b
    let x0 : Fin (n + (a + 1) + 1) → Bool := Function.update (initBasis (a := a + 1) x) outNew b
    have hene : ∀ i : Fin (n + a + 1), e i ≠ outNew := fun i hi => by
      have := congrArg Fin.val hi; change i.1 = n + (a + 1) at this; omega
    have hcomp : x0 ∘ e = initBasis (a := a) x := by
      funext i
      have hival : (e i : ℕ) = i.1 := rfl
      simp only [Function.comp_apply, x0, Function.update_of_ne (hene i), initBasis, hival]
    have hψ : C1.eval (ket x0) = embedState e x0 (C.run (initBasis x)) := by
      have hket : ket x0 = embedState e x0 (ket (initBasis (a := a) x)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e x0)]
      rw [hket]
      dsimp only [C1]
      rw [LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    have hfx_amp : ∀ y : Fin (n + a + 1) → Bool,
        y (Fin.last (n + a)) ≠ f x → (C.run (initBasis x)).ofLp y = 0 := by
      intro y hy
      have h1 : measureProb (C.run (initBasis x)) (lastQubitEvent n a (f x)) = 1 :=
        le_antisymm (by
          have := measureProb_le_measureProb_univ (C.run (initBasis x))
            (lastQubitEvent n a (f x))
          rwa [measureProb_univ, LayeredCircuit.norm_run, one_pow] at this)
          (by linarith [hC x])
      exact ofLp_eq_zero_of_measureProb_eq_one (LayeredCircuit.norm_run C _) h1
        (by simp [lastQubitEvent, hy])
    have hcnot_eq : cnotLayer.eval (C1.eval (ket x0)) =
        embedState e (Function.update x0 outNew (b ^^ f x)) (C.run (initBasis x)) := by
      rw [hψ, embedState_eq_sum, map_sum, embedState_eq_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul]
      dsimp only [cnotLayer]
      rw [LayeredCircuit.eval_ofGate, placedCNOT_eval_ket]
      by_cases hy : y (Fin.last (n + a)) = f x
      · congr 2
        funext j
        by_cases hj : j = outNew
        · subst hj
          have hgl_old : glue e y x0 outOld = y (Fin.last (n + a)) := by
            have : outOld = e (Fin.last (n + a)) := Fin.ext rfl
            rw [this, glue_apply_emb]
          have hgl_new : glue e y x0 outNew = b := by
            rw [glue_of_not e y x0 hene]
            simp [x0, Function.update_self]
          rw [Function.update_self, hgl_old, hgl_new, hy,
            glue_of_not e y _ hene, Function.update_self]
        · rw [Function.update_of_ne hj]
          by_cases hmem : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hmem
            simp [glue_apply_emb]
          · rw [glue_of_not e y x0 (forall_not_of_not_exists hmem),
              glue_of_not e y _ (forall_not_of_not_exists hmem),
              Function.update_of_ne hj]
      · rw [hfx_amp y hy, zero_smul, zero_smul]
    have hrun' : C'.run x0 = C1.dagger.eval (cnotLayer.eval (C1.eval (ket x0))) := by
      simp [LayeredCircuit.run_eq_eval_ket, C']
    rw [show Function.update (initBasis (a := a + 1) x) (Fin.last (n + (a + 1))) b = x0 from rfl,
      hrun', hcnot_eq]
    have hdag : C1.dagger.eval (embedState e (Function.update x0 outNew (b ^^ f x))
        (C.run (initBasis x))) =
        embedState e (Function.update x0 outNew (b ^^ f x))
          (C.dagger.eval (C.run (initBasis x))) := by
      dsimp only [C1]
      rw [LayeredCircuit.dagger_mapWires, LayeredCircuit.eval_mapWires_embedState]
    rw [hdag, LayeredCircuit.run_eq_eval_ket, C.eval_dagger_eval, embedState_ket]
    congr 1
    funext j
    by_cases hj : j = outNew
    · subst hj
      rw [glue_of_not e _ _ hene, Function.update_self]
      exact (Function.update_self outNew (b ^^ f x) (initBasis x)).symm
    · have hjlt : (j : ℕ) < n + a + 1 := by
        have := j.2; have hne' : (j : ℕ) ≠ n + (a + 1) := fun h => hj (Fin.ext h); omega
      have hje : e ⟨j.1, hjlt⟩ = j := Fin.ext rfl
      rw [← hje, glue_apply_emb, hje, Function.update_of_ne hj]
      simp [initBasis]

/-- Action of a placed `thresholdGate m k` on a computational basis state `|x⟩`. -/
theorem placedThresholdGate_eval_ket {n m k : ℕ} (w : Fin (m + 1) ↪ Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk (m + 1) (thresholdGate m k) w).eval (ket x) =
      ket (Function.update x (w (Fin.last m))
        (x (w (Fin.last m)) ^^ Cslib.threshold m k (fun i => x (w i.castSucc)))) :=
  placedBooleanGate_eval_ket (Cslib.threshold m k) w x

/-- Every placed fanout gate of degree `k ≥ 1` belongs to `QNCwfGateSet`. -/
theorem placedFanoutGate_mem_QNCwfGateSet {n k : ℕ} (hk : 1 ≤ k) (w : Fin (k + 1) ↪ Fin n) :
    (⟨(placedFanoutGate w).arity, (placedFanoutGate w).gate⟩ : Σ m, Gate m) ∈ QNCwfGateSet :=
  fanout_mem_QNCwfGateSet hk

/-- Every placed single-qubit gate belongs to `QNCGateSet`. -/
theorem placedSingle_mem_QNCGateSet {n : ℕ} (U : Gate 1) (j : Fin n) :
    (⟨(placedSingle U j).arity, (placedSingle U j).gate⟩ : Σ k, Gate k) ∈ QNCGateSet :=
  single_mem_QNCGateSet U

/-- Every placed `X` (`NOT`) gate belongs to `QNCGateSet`. -/
theorem placedNot_mem_QNCGateSet {n : ℕ} (j : Fin n) :
    (⟨(placedNot j).arity, (placedNot j).gate⟩ : Σ k, Gate k) ∈ QNCGateSet :=
  single_mem_QNCGateSet Gate.not

/-- Every placed Hadamard gate belongs to `QNCGateSet`. -/
theorem placedH_mem_QNCGateSet {n : ℕ} (j : Fin n) :
    (⟨(placedH j).arity, (placedH j).gate⟩ : Σ k, Gate k) ∈ QNCGateSet :=
  single_mem_QNCGateSet Gate.hadamard

/-- Action of `unitaryEquiv (fanoutGate m)` on a computational basis state `|x⟩`. -/
theorem unitaryEquiv_fanoutGate_ket {m : ℕ} (x : Fin (m + 1) → Bool) :
    unitaryEquiv (fanoutGate m) (ket x) =
      ket (fun i => if i = 0 then x 0 else x i ^^ x 0) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply,
    fanoutGate, Gate.ofInvolutive, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `unitaryEquiv (thresholdGate m k)` on a computational basis state `|x⟩`. -/
theorem unitaryEquiv_thresholdGate_ket {m k : ℕ} (x : Fin (m + 1) → Bool) :
    unitaryEquiv (thresholdGate m k) (ket x) =
      ket (Function.update x (Fin.last m)
        (x (Fin.last m) ^^ Cslib.threshold m k (fun i => x i.castSucc))) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply,
    thresholdGate, booleanGate, Gate.ofInvolutive, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, mul_one]; rfl
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_2601_03243
