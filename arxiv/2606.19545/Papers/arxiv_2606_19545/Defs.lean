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

public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Detecting Large Pauli Coefficients

This module defines the core mathematical and complexity-theoretic objects of Santiago Cifuentes,
"Complexity of detecting large coefficients in the Pauli basis" (`arXiv:2606.19545`, Section 2):

* Phase-free `n`-qubit Pauli strings `PauliString n`, their matrix representation `pauliMatrix`,
  the diagonal Pauli strings `pauliZString`, and Pauli expectation values `pauliExpect`.
* State preparation circuits `StatePrepCircuit` (Definition 2.1, `main.tex:87-96`) over the
  canonical `Cslib.Quantum.GateCode` gate set, preparing reduced density matrices
  `preparedState := partialTraceRight jointState`.
* The promise problem `LPC` (Large Pauli Coefficient, Definition 2.2, `main.tex:100-112`), its
  pure-state restriction `PureLPC`, and its inverse-polynomial threshold restriction `LPCBounded`.
* The gap minimum-weight codeword promise problem `GapMWC` (Definition 2.3, `main.tex:137-147`)
  using `TauCeti.LinearCode`, `Matrix.generatedBy`, and `Set.hammingMinDist`.
* Promise-problem quantum complexity classes `PromiseBQP`, `PromiseQCMA`, and `BQPHard`.

All definitions and proofs are carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Matrix Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Phase-free Pauli strings (`main.tex:75-83`) -/

/-- A single-qubit phase-free Pauli label in `{I, X, Y, Z}`. -/
inductive SinglePauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

/-- Explicit equivalence between `SinglePauli` and `Fin 4`. -/
def SinglePauli.equivFin4 : SinglePauli ≃ Fin 4 where
  toFun
    | .I => 0
    | .X => 1
    | .Y => 2
    | .Z => 3
  invFun
    | ⟨0, _⟩ => .I
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .Y
    | ⟨3, _⟩ => .Z
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SinglePauli := Fintype.ofEquiv (Fin 4) SinglePauli.equivFin4.symm

/-- The single-qubit Pauli matrix `Y = [[0, -i], [i, 0]]` indexed by `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c => if b = c then 0 else if b = false then -Complex.I else Complex.I

theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = c then 0 else if b = false then -Complex.I else Complex.I := by rfl

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

/-- `pauliY` squares to the identity matrix. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply, pauliY_apply]

/-- The `2 × 2` complex matrix of a single-qubit Pauli label. -/
noncomputable def singlePauliMatrix : SinglePauli → Matrix Bool Bool ℂ
  | .I => 1
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

@[simp] theorem singlePauliMatrix_I : singlePauliMatrix .I = 1 := by rfl
@[simp] theorem singlePauliMatrix_X : singlePauliMatrix .X = pauliX := by rfl
@[simp] theorem singlePauliMatrix_Y : singlePauliMatrix .Y = pauliY := by rfl
@[simp] theorem singlePauliMatrix_Z : singlePauliMatrix .Z = pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem singlePauliMatrix_isHermitian (p : SinglePauli) : (singlePauliMatrix p).IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
theorem singlePauliMatrix_mul_self (p : SinglePauli) :
    singlePauliMatrix p * singlePauliMatrix p = 1 := by
  cases p
  · exact Matrix.one_mul 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Trace of a single-qubit Pauli matrix: `2` for `I` and `0` for `X, Y, Z`. -/
theorem trace_singlePauliMatrix (p : SinglePauli) :
    (singlePauliMatrix p).trace = if p = .I then 2 else 0 := by
  cases p <;>
    simp [Matrix.trace, Matrix.diag, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- A phase-free `n`-qubit Pauli string in `{I, X, Y, Z}^{⊗ n}` (`main.tex:77`). -/
abbrev PauliString (n : ℕ) := Fin n → SinglePauli

/-- The `n`-qubit identity Pauli string `I^{⊗ n}`. -/
def pauliIdentity (n : ℕ) : PauliString n := fun _ => .I

@[simp] theorem pauliIdentity_apply (n : ℕ) (i : Fin n) : pauliIdentity n i = .I := by rfl

/-- Conversion from `Bool` to `ZMod 2`. -/
def boolToZMod2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Conversion from `ZMod 2` to `Bool`. -/
def zmod2ToBool (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide
@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

/-- The `Z`-type Pauli string `Z^x = Z^{x_1} ⊗ ⋯ ⊗ Z^{x_n}` for `x ∈ 𝔽₂^n` (`main.tex:81`). -/
def pauliZString {n : ℕ} (x : Fin n → ZMod 2) : PauliString n :=
  fun i => if x i = 0 then .I else .Z

theorem pauliZString_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    pauliZString x i = if x i = 0 then .I else .Z := by rfl

theorem pauliZString_eq_identity_iff {n : ℕ} (x : Fin n → ZMod 2) :
    pauliZString x = pauliIdentity n ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [pauliZString_apply, pauliIdentity_apply, Pi.zero_apply] at hi ⊢
    by_contra hne
    simp [hne] at hi
  · rintro rfl
    funext i
    simp [pauliZString_apply]

/-- The matrix representation of an `n`-qubit Pauli string on `ℂ^{{0,1}^n}`. -/
noncomputable def pauliMatrix {n : ℕ} (P : PauliString n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => ∏ i : Fin n, singlePauliMatrix (P i) (y i) (x i)

theorem pauliMatrix_apply {n : ℕ} (P : PauliString n) (y x : Fin n → Bool) :
    pauliMatrix P y x = ∏ i : Fin n, singlePauliMatrix (P i) (y i) (x i) := by rfl

/-- The identity Pauli string has matrix `1`. -/
@[simp] theorem pauliMatrix_identity (n : ℕ) : pauliMatrix (pauliIdentity n) = 1 := by
  ext y x
  simp only [pauliMatrix_apply, pauliIdentity_apply, singlePauliMatrix_I, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every `n`-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian {n : ℕ} (P : PauliString n) : (pauliMatrix P).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, pauliMatrix_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hH := singlePauliMatrix_isHermitian (P i)
  have hent := congrFun (congrFun hH (y i)) (x i)
  simpa [Matrix.conjTranspose_apply] using hent

/-- Every `n`-qubit Pauli matrix squares to `1`. -/
theorem pauliMatrix_mul_self {n : ℕ} (P : PauliString n) :
    pauliMatrix P * pauliMatrix P = 1 := by
  ext y x
  simp only [Matrix.mul_apply, pauliMatrix_apply]
  have hprod :
      (∑ z : Fin n → Bool,
        (∏ i, singlePauliMatrix (P i) (y i) (z i)) *
          ∏ i, singlePauliMatrix (P i) (z i) (x i)) =
      ∏ i : Fin n, ∑ b : Bool,
        singlePauliMatrix (P i) (y i) b * singlePauliMatrix (P i) b (x i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  have hstep (i : Fin n) :
      (∑ b : Bool, singlePauliMatrix (P i) (y i) b * singlePauliMatrix (P i) b (x i)) =
        (1 : Matrix Bool Bool ℂ) (y i) (x i) := by
    have hmul := congrFun (congrFun (singlePauliMatrix_mul_self (P i)) (y i)) (x i)
    simpa [Matrix.mul_apply] using hmul
  simp only [hstep, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every `n`-qubit Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup {n : ℕ} (P : PauliString n) :
    pauliMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.star_eq_conjTranspose, (pauliMatrix_isHermitian P).eq, pauliMatrix_mul_self]

/-- Every `n`-qubit Pauli matrix has `ℓ²` operator norm equal to `1`. -/
theorem norm_pauliMatrix {n : ℕ} (P : PauliString n) : ‖pauliMatrix P‖ = 1 := by
  have hU : pauliMatrix P ∈ unitary (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    pauliMatrix_mem_unitaryGroup P
  exact CStarRing.norm_of_mem_unitary hU

/-- The trace of a Pauli matrix is `2^n` for `I^{⊗ n}` and `0` for every non-identity Pauli. -/
theorem trace_pauliMatrix {n : ℕ} (P : PauliString n) :
    (pauliMatrix P).trace = if P = pauliIdentity n then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliMatrix_apply]
  have hsum :
      (∑ x : Fin n → Bool, ∏ i : Fin n, singlePauliMatrix (P i) (x i) (x i)) =
        ∏ i : Fin n, ∑ b : Bool, singlePauliMatrix (P i) b b :=
    (Fintype.prod_sum fun i b => singlePauliMatrix (P i) b b).symm
  rw [hsum]
  have htr (i : Fin n) :
      (∑ b : Bool, singlePauliMatrix (P i) b b) = if P i = .I then 2 else 0 :=
    trace_singlePauliMatrix (P i)
  simp_rw [htr]
  by_cases hP : P = pauliIdentity n
  · subst hP
    simp
  · rw [ite_eq_right hP]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hP
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every non-identity Pauli matrix is traceless. -/
theorem trace_pauliMatrix_eq_zero {n : ℕ} {P : PauliString n} (hP : P ≠ pauliIdentity n) :
    (pauliMatrix P).trace = 0 := by
  rw [trace_pauliMatrix, ite_eq_right hP]

/-- `(-1 : ℂ) ^ (a.val)` for `a : ZMod 2` equals `1` if `a = 0` and `-1` if `a = 1`. -/
theorem neg_one_pow_zmod2_val (a : ZMod 2) :
    (-1 : ℂ) ^ a.val = if a = 0 then 1 else -1 := by
  fin_cases a
  · change (-1 : ℂ) ^ (0 : ZMod 2).val = if (0 : ZMod 2) = 0 then 1 else -1
    rw [ZMod.val_zero]; simp
  · change (-1 : ℂ) ^ (1 : ZMod 2).val = if (1 : ZMod 2) = 0 then 1 else -1
    rw [ZMod.val_one]; simp

/-- Multiplicativity of `a ↦ (-1 : ℂ) ^ a.val` on `ZMod 2`. -/
theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  fin_cases a <;> fin_cases b
  · change (-1 : ℂ) ^ ((0 : ZMod 2) + 0).val = (-1 : ℂ) ^ (0 : ZMod 2).val * (-1) ^ (0 : ZMod 2).val
    simp
  · change (-1 : ℂ) ^ ((0 : ZMod 2) + 1).val = (-1 : ℂ) ^ (0 : ZMod 2).val * (-1) ^ (1 : ZMod 2).val
    simp [ZMod.val_one]
  · change (-1 : ℂ) ^ ((1 : ZMod 2) + 0).val = (-1 : ℂ) ^ (1 : ZMod 2).val * (-1) ^ (0 : ZMod 2).val
    simp [ZMod.val_one]
  · change (-1 : ℂ) ^ ((1 : ZMod 2) + 1).val = (-1 : ℂ) ^ (1 : ZMod 2).val * (-1) ^ (1 : ZMod 2).val
    have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
    rw [h11, ZMod.val_one]; norm_num

/-- Product formula for `(-1 : ℂ) ^ (∑ i, f i).val` on `ZMod 2`. -/
theorem neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod2_add, ih]

/-- Matrix entries of `Z^x`: diagonal with entries `(-1)^{x ⋅ y}` (`main.tex:210-213`). -/
theorem pauliMatrix_pauliZString_apply {n : ℕ} (x : Fin n → ZMod 2) (y z : Fin n → Bool) :
    pauliMatrix (pauliZString x) y z =
      if y = z then (-1 : ℂ) ^ (x ⬝ᵥ fun i => boolToZMod2 (y i)).val else 0 := by
  simp only [pauliMatrix_apply, pauliZString_apply]
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left rfl, dotProduct, neg_one_pow_zmod2_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hxi : x i = 0 ∨ x i = 1 := by
      have hlt : (x i).val < 2 := ZMod.val_lt (x i)
      rcases (show (x i).val = 0 ∨ (x i).val = 1 by omega) with h | h
      · exact Or.inl (ZMod.val_injective 2 (by rw [h, ZMod.val_zero]))
      · exact Or.inr (ZMod.val_injective 2 (by rw [h, ZMod.val_one]))
    rcases hxi with h0 | h1
    · simp [h0]
    · cases hyi : y i
      · simp [h1, pauliZ_apply]
      · simp only [h1, one_ne_zero, ite_false, singlePauliMatrix_Z, pauliZ_apply, ite_true,
          boolToZMod2_true, mul_one, ZMod.val_one, pow_one]
  · rw [ite_eq_right hyz]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyz
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs with hx
    · simp [hi]
    · simp [pauliZ_apply, hi]

/-- Diagonal entries of a Pauli matrix containing at least one `X` or `Y` vanish
(`main.tex:223-224`). -/
theorem pauliMatrix_diag_eq_zero_of_X_or_Y {n : ℕ} {P : PauliString n}
    (hP : ∃ i : Fin n, P i = .X ∨ P i = .Y) (y : Fin n → Bool) :
    pauliMatrix P y y = 0 := by
  obtain ⟨i, hi⟩ := hP
  rw [pauliMatrix_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hi with hX | hY
  · rw [hX]; cases y i <;> simp [pauliX_apply]
  · rw [hY]; simp [pauliY_apply]

/-- The Pauli expectation value `Tr(P ρ)` of an `n`-qubit Pauli string `P` on a state `ρ`. -/
noncomputable def pauliExpect {n : ℕ} (P : PauliString n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℂ :=
  (pauliMatrix P * ρ).trace

theorem pauliExpect_eq_trace {n : ℕ} (P : PauliString n)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pauliExpect P ρ = (pauliMatrix P * ρ).trace := by rfl

/-- On a pure state `|ψ⟩⟨ψ|`, `Tr(P |ψ⟩⟨ψ|) = ⟨ψ| P |ψ⟩`. -/
theorem pauliExpect_pureState {n : ℕ} (P : PauliString n) (ψ : Qubits n) :
    pauliExpect P (pureState ψ) =
      ⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P) ψ⟫_ℂ := by
  simp only [pauliExpect, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hclm (y : Fin n → Bool) :
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix P) ψ).ofLp y =
        ∑ x : Fin n → Bool, pauliMatrix P y x * ψ.ofLp x := rfl
  trans (∑ x : Fin n → Bool,
      star (ψ.ofLp x) * ∑ y : Fin n → Bool, pauliMatrix P x y * ψ.ofLp y)
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, ← hclm x]
    ring

/-! ### State preparation circuits (`main.tex:87-96`, Definition 2.1) -/

/-- Equivalence splitting an `(n + k)`-qubit basis string into its `n`-qubit output register `A`
and `k`-qubit auxiliary register `B`. -/
def splitRegisterEquiv (n k : ℕ) :
    (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin k) Bool)

@[simp] theorem splitRegisterEquiv_apply_fst (n k : ℕ) (x : Fin (n + k) → Bool) (i : Fin n) :
    (splitRegisterEquiv n k x).1 i = x (Fin.castAdd k i) := by rfl

@[simp] theorem splitRegisterEquiv_apply_snd (n k : ℕ) (x : Fin (n + k) → Bool) (j : Fin k) :
    (splitRegisterEquiv n k x).2 j = x (Fin.natAdd n j) := by rfl

@[simp] theorem splitRegisterEquiv_symm_castAdd (n k : ℕ) (a : Fin n → Bool) (b : Fin k → Bool)
    (i : Fin n) : (splitRegisterEquiv n k).symm (a, b) (Fin.castAdd k i) = a i := by
  have h := congrFun (congrArg Prod.fst ((splitRegisterEquiv n k).apply_symm_apply (a, b))) i
  simpa only [splitRegisterEquiv_apply_fst] using h

@[simp] theorem splitRegisterEquiv_symm_natAdd (n k : ℕ) (a : Fin n → Bool) (b : Fin k → Bool)
    (j : Fin k) : (splitRegisterEquiv n k).symm (a, b) (Fin.natAdd n j) = b j := by
  have h := congrFun (congrArg Prod.snd ((splitRegisterEquiv n k).apply_symm_apply (a, b))) j
  simpa only [splitRegisterEquiv_apply_snd] using h

/-- **Definition 2.1 (`main.tex:87-96`)**: A state preparation circuit `C` over the canonical
`GateCode` gate set with all input qubits initialized to `|0⟩`, a designated output register `A` of
`outQubits` qubits, and an auxiliary register `B` of `auxQubits` qubits. -/
@[ext]
structure StatePrepCircuit where
  /-- Number of output qubits in register `A`. -/
  outQubits : ℕ
  /-- Number of auxiliary qubits in register `B` (traced out at the end). -/
  auxQubits : ℕ
  /-- Sequence of elementary quantum gates acting on `outQubits + auxQubits` qubits. -/
  gates : List GateCode

namespace StatePrepCircuit

/-- Total number of qubits `n + k` of the state preparation circuit. -/
abbrev totalQubits (C : StatePrepCircuit) : ℕ := C.outQubits + C.auxQubits

/-- Well-formedness: every gate in `C.gates` acts on valid distinct wires below `C.totalQubits`. -/
def WellFormed (C : StatePrepCircuit) : Prop :=
  ∀ g ∈ C.gates, g.WellFormed C.totalQubits

theorem wellFormed_iff (C : StatePrepCircuit) :
    C.WellFormed ↔ ∀ g ∈ C.gates, g.WellFormed C.totalQubits := by rfl

/-- A state preparation circuit is *pure* when no auxiliary qubits are discarded (`main.tex:710`).
-/
def IsPure (C : StatePrepCircuit) : Prop := C.auxQubits = 0

theorem isPure_iff (C : StatePrepCircuit) : C.IsPure ↔ C.auxQubits = 0 := by rfl

/-- The pure state vector `|ψ_{AB}⟩ = C |0^{n+k}⟩` prepared on registers `A` and `B`. -/
noncomputable def pureVec (C : StatePrepCircuit) : Qubits C.totalQubits :=
  Circuit.run (Circuit.ofCodes C.totalQubits C.gates) (fun _ => false)

theorem pureVec_eq (C : StatePrepCircuit) :
    C.pureVec = Circuit.run (Circuit.ofCodes C.totalQubits C.gates) (fun _ => false) := by rfl

/-- The prepared pure state vector has unit norm. -/
theorem norm_pureVec (C : StatePrepCircuit) : ‖C.pureVec‖ = 1 := by
  rw [pureVec, Circuit.norm_run]

/-- The final pure state density matrix `ρ_{AB} = |ψ_{AB}⟩⟨ψ_{AB}|` indexed by `A × B`. -/
noncomputable def jointState (C : StatePrepCircuit) :
    Matrix ((Fin C.outQubits → Bool) × (Fin C.auxQubits → Bool))
      ((Fin C.outQubits → Bool) × (Fin C.auxQubits → Bool)) ℂ :=
  (pureState C.pureVec).submatrix (splitRegisterEquiv C.outQubits C.auxQubits).symm
    (splitRegisterEquiv C.outQubits C.auxQubits).symm

/-- The joint state `ρ_{AB}` is a density matrix. -/
theorem isDensityMatrix_jointState (C : StatePrepCircuit) : IsDensityMatrix C.jointState := by
  let e := splitRegisterEquiv C.outQubits C.auxQubits
  have hpure := isDensityMatrix_pureState C.norm_pureVec
  refine ⟨hpure.posSemidef.submatrix e.symm, ?_⟩
  change ∑ p, pureState C.pureVec (e.symm p) (e.symm p) = 1
  have hsum := Fintype.sum_equiv e.symm
    (fun p => pureState C.pureVec (e.symm p) (e.symm p))
    (fun z => pureState C.pureVec z z) (fun _ => rfl)
  rw [hsum]
  exact hpure.trace_eq_one

/-- The reduced `outQubits`-qubit state `ρ_C := Tr_B(ρ_{AB})` prepared by `C` (`main.tex:93`). -/
noncomputable def preparedState (C : StatePrepCircuit) :
    Matrix (Fin C.outQubits → Bool) (Fin C.outQubits → Bool) ℂ :=
  partialTraceRight C.jointState

/-- Matrix entries of `C.preparedState` as a partial trace over the auxiliary register. -/
theorem preparedState_apply (C : StatePrepCircuit) (a a' : Fin C.outQubits → Bool) :
    C.preparedState a a' =
      ∑ b : Fin C.auxQubits → Bool,
        C.pureVec.ofLp ((splitRegisterEquiv C.outQubits C.auxQubits).symm (a, b)) *
          star (C.pureVec.ofLp ((splitRegisterEquiv C.outQubits C.auxQubits).symm (a', b))) := by
  simp only [preparedState, jointState, partialTraceRight_apply, Matrix.submatrix_apply,
    pureState_apply]

/-- The state `ρ_C` prepared by any state preparation circuit is a density matrix. -/
theorem isDensityMatrix_preparedState (C : StatePrepCircuit) :
    IsDensityMatrix C.preparedState :=
  C.isDensityMatrix_jointState.partialTraceRight

/-- Extending an `n`-qubit Pauli string `P` by identity on `k` auxiliary qubits (`P ⊗ I^{⊗ k}`). -/
def extendPauliIdentity {n : ℕ} (P : PauliString n) (k : ℕ) : PauliString (n + k) :=
  fun i => if h : i.val < n then P ⟨i.val, h⟩ else .I

theorem extendPauliIdentity_apply {n : ℕ} (P : PauliString n) (k : ℕ) (i : Fin (n + k)) :
    extendPauliIdentity P k i = if h : i.val < n then P ⟨i.val, h⟩ else .I := by rfl

/-- Expectation of `P` on the reduced state `ρ_C = Tr_B(ρ_{AB})` equals `⟨ψ_{AB}| P ⊗ I_B |ψ_{AB}⟩`.
-/
theorem pauliExpect_preparedState_eq_inner (C : StatePrepCircuit) (P : PauliString C.outQubits) :
    pauliExpect P C.preparedState =
      ⟪C.pureVec,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (extendPauliIdentity P C.auxQubits))
          C.pureVec⟫_ℂ := by
  rw [← pauliExpect_pureState]
  simp only [pauliExpect, preparedState, jointState, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, partialTraceRight_apply, Matrix.submatrix_apply, pureState_apply]
  let e := splitRegisterEquiv C.outQubits C.auxQubits
  have hmat (a a' : Fin C.outQubits → Bool) (b b' : Fin C.auxQubits → Bool) :
      pauliMatrix (extendPauliIdentity P C.auxQubits) (e.symm (a, b)) (e.symm (a', b')) =
        pauliMatrix P a a' * if b = b' then 1 else 0 := by
    rw [pauliMatrix_apply, pauliMatrix_apply]
    have hsplit := Fintype.prod_equiv finSumFinEquiv
      (fun s : Fin C.outQubits ⊕ Fin C.auxQubits =>
        singlePauliMatrix (extendPauliIdentity P C.auxQubits (finSumFinEquiv s))
          (e.symm (a, b) (finSumFinEquiv s)) (e.symm (a', b') (finSumFinEquiv s)))
      (fun i : Fin (C.outQubits + C.auxQubits) =>
        singlePauliMatrix (extendPauliIdentity P C.auxQubits i)
          (e.symm (a, b) i) (e.symm (a', b') i))
      (fun _ => rfl)
    rw [← hsplit, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, extendPauliIdentity, finSumFinEquiv_apply_left, i.isLt]
    · have haux :
          (∏ j : Fin C.auxQubits,
            singlePauliMatrix (extendPauliIdentity P C.auxQubits (finSumFinEquiv (Sum.inr j)))
              (e.symm (a, b) (finSumFinEquiv (Sum.inr j)))
              (e.symm (a', b') (finSumFinEquiv (Sum.inr j)))) =
          ∏ j : Fin C.auxQubits, (1 : Matrix Bool Bool ℂ) (b j) (b' j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hge : ¬(C.outQubits + j.val < C.outQubits) := by omega
        simp [e, extendPauliIdentity, finSumFinEquiv_apply_right, hge]
      rw [haux]
      by_cases hbb : b = b'
      · subst hbb; simp
      · rw [ite_eq_right hbb]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hbb
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hrhs :
      (∑ x : Fin C.totalQubits → Bool, ∑ y : Fin C.totalQubits → Bool,
        pauliMatrix (extendPauliIdentity P C.auxQubits) x y *
          (C.pureVec.ofLp y * star (C.pureVec.ofLp x))) =
      ∑ p : (Fin C.outQubits → Bool) × (Fin C.auxQubits → Bool),
        ∑ q : (Fin C.outQubits → Bool) × (Fin C.auxQubits → Bool),
          pauliMatrix (extendPauliIdentity P C.auxQubits) (e.symm p) (e.symm q) *
            (C.pureVec.ofLp (e.symm q) * star (C.pureVec.ofLp (e.symm p))) := by
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
  rw [hrhs]
  simp_rw [Fintype.sum_prod_type, hmat, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For a pure state preparation circuit (`auxQubits = 0`), `Tr(P ρ_C) = ⟨ψ| P |ψ⟩`. -/
theorem pauliExpect_preparedState_of_isPure {C : StatePrepCircuit} (hC : C.IsPure)
    (P : PauliString C.outQubits) :
    pauliExpect P C.preparedState =
      pauliExpect
        (fun i : Fin C.totalQubits =>
          P ⟨i.val, by
            have hi : i.val < C.outQubits + C.auxQubits := i.isLt
            rw [IsPure] at hC; omega⟩)
        (pureState C.pureVec) := by
  rw [pauliExpect_preparedState_eq_inner, pauliExpect_pureState]
  have hP : extendPauliIdentity P C.auxQubits =
      fun i : Fin C.totalQubits =>
        P ⟨i.val, by
          have hi : i.val < C.outQubits + C.auxQubits := i.isLt
          rw [IsPure] at hC; omega⟩ := by
    funext i
    have hi : i.val < C.outQubits := by
      have hlt : i.val < C.outQubits + C.auxQubits := i.isLt
      rw [IsPure] at hC
      omega
    simp [extendPauliIdentity, hi]
  rw [hP]

end StatePrepCircuit

/-- Framed encoding of `StatePrepCircuit` as `(outQubits, (auxQubits, gates))`. -/
def encStatePrepCircuit : StatePrepCircuit ↪ List Bool where
  toFun C := encPair encUnary (encPair encUnary (encList encGateCode))
    (C.outQubits, (C.auxQubits, C.gates))
  inj' C₁ C₂ h := by
    have h' := (encPair encUnary (encPair encUnary (encList encGateCode))).injective h
    have h1 : C₁.outQubits = C₂.outQubits := congrArg Prod.fst h'
    have h2 : C₁.auxQubits = C₂.auxQubits := congrArg (Prod.fst ∘ Prod.snd) h'
    have h3 : C₁.gates = C₂.gates := congrArg (Prod.snd ∘ Prod.snd) h'
    exact StatePrepCircuit.ext h1 h2 h3

theorem encStatePrepCircuit_apply (C : StatePrepCircuit) :
    encStatePrepCircuit C =
      encPair encUnary (encPair encUnary (encList encGateCode))
        (C.outQubits, (C.auxQubits, C.gates)) := by rfl

private theorem computableInPolyTime_StatePrepCircuit_tuple :
    ComputableInPolyTime (fun C : StatePrepCircuit => (C.outQubits, (C.auxQubits, C.gates)))
      encStatePrepCircuit (encPair encUnary (encPair encUnary (encList encGateCode))) :=
  ComputableInPolyTime.of_eq fun C => (encStatePrepCircuit_apply C).symm

theorem computableInPolyTime_StatePrepCircuit_outQubits :
    ComputableInPolyTime StatePrepCircuit.outQubits encStatePrepCircuit encUnary :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_StatePrepCircuit_tuple

theorem computableInPolyTime_StatePrepCircuit_auxQubits :
    ComputableInPolyTime StatePrepCircuit.auxQubits encStatePrepCircuit encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_StatePrepCircuit_tuple

theorem computableInPolyTime_StatePrepCircuit_gates :
    ComputableInPolyTime StatePrepCircuit.gates encStatePrepCircuit (encList encGateCode) :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_StatePrepCircuit_tuple

theorem computableInPolyTime_StatePrepCircuit_mk {α : Type} {enc : α ↪ List Bool}
    {n k : α → ℕ} {gs : α → List GateCode}
    (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => StatePrepCircuit.mk (n a) (k a) (gs a))
      enc encStatePrepCircuit :=
  (hn.prod (hk.prod hgs)).of_enc_eq fun a => encStatePrepCircuit_apply ⟨n a, k a, gs a⟩

/-! ### Large Pauli Coefficient (`\LPC`, `main.tex:100-112`, Definition 2.2) -/

/-- An instance `(C, ε)` of the Large Pauli Coefficient (`LPC`) promise problem, with `ε ∈ ℚ`. -/
@[ext]
structure LPCInstance where
  /-- The state preparation circuit `C`. -/
  circuit : StatePrepCircuit
  /-- The threshold `ε ∈ (0, 1]` encoded as a rational number. -/
  eps : ℚ

namespace LPCInstance

/-- Well-formedness of an `LPC` instance: well-formed circuit and threshold `ε ∈ (0, 1]`. -/
def WellFormed (I : LPCInstance) : Prop :=
  I.circuit.WellFormed ∧ (0 : ℚ) < I.eps ∧ I.eps ≤ 1

theorem wellFormed_iff (I : LPCInstance) :
    I.WellFormed ↔ I.circuit.WellFormed ∧ (0 : ℚ) < I.eps ∧ I.eps ≤ 1 := by rfl

end LPCInstance

/-- Framed encoding of `LPCInstance` as `(circuit, eps)`. -/
def encLPCInstance : LPCInstance ↪ List Bool where
  toFun I := encPair encStatePrepCircuit encRat (I.circuit, I.eps)
  inj' I₁ I₂ h := by
    have h' := (encPair encStatePrepCircuit encRat).injective h
    exact LPCInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

theorem encLPCInstance_apply (I : LPCInstance) :
    encLPCInstance I = encPair encStatePrepCircuit encRat (I.circuit, I.eps) := by rfl

private theorem computableInPolyTime_LPCInstance_tuple :
    ComputableInPolyTime (fun I : LPCInstance => (I.circuit, I.eps))
      encLPCInstance (encPair encStatePrepCircuit encRat) :=
  ComputableInPolyTime.of_eq fun I => (encLPCInstance_apply I).symm

theorem computableInPolyTime_LPCInstance_circuit :
    ComputableInPolyTime LPCInstance.circuit encLPCInstance encStatePrepCircuit :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_LPCInstance_tuple

theorem computableInPolyTime_LPCInstance_eps :
    ComputableInPolyTime LPCInstance.eps encLPCInstance encRat :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_LPCInstance_tuple

theorem computableInPolyTime_LPCInstance_mk {α : Type} {enc : α ↪ List Bool}
    {C : α → StatePrepCircuit} {ε : α → ℚ}
    (hC : ComputableInPolyTime C enc encStatePrepCircuit)
    (hε : ComputableInPolyTime ε enc encRat) :
    ComputableInPolyTime (fun a => LPCInstance.mk (C a) (ε a)) enc encLPCInstance :=
  (hC.prod hε).of_enc_eq fun a => encLPCInstance_apply ⟨C a, ε a⟩

/-- **Definition 2.2 (`main.tex:100-112`)**: The promise problem `LPC` (*Large Pauli Coefficient*).
* Yes-instances: well-formed `(C, ε)` with `∃ P ∈ 𝒫_n \ {I^{⊗ n}}` such that `|Tr(P ρ_C)| ≥ ε`.
* No-instances: well-formed `(C, ε)` with `∀ P ∈ 𝒫_n \ {I^{⊗ n}}`, `|Tr(P ρ_C)| ≤ ε / 2`. -/
noncomputable def LPC : PromiseProblem LPCInstance where
  yes := {I | I.WellFormed ∧
    ∃ P : PauliString I.circuit.outQubits, P ≠ pauliIdentity _ ∧
      (I.eps : ℝ) ≤ ‖pauliExpect P I.circuit.preparedState‖}
  no := {I | I.WellFormed ∧
    ∀ P : PauliString I.circuit.outQubits, P ≠ pauliIdentity _ →
      ‖pauliExpect P I.circuit.preparedState‖ ≤ (I.eps : ℝ) / 2}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨hI, P, hP, hge⟩ ⟨_, hle⟩
    have hpos : (0 : ℝ) < (I.eps : ℝ) := by exact_mod_cast hI.2.1
    linarith [hle P hP]

theorem mem_yes_LPC {I : LPCInstance} :
    I ∈ LPC.yes ↔ I.WellFormed ∧
      ∃ P : PauliString I.circuit.outQubits, P ≠ pauliIdentity _ ∧
        (I.eps : ℝ) ≤ ‖pauliExpect P I.circuit.preparedState‖ := by rfl

theorem mem_no_LPC {I : LPCInstance} :
    I ∈ LPC.no ↔ I.WellFormed ∧
      ∀ P : PauliString I.circuit.outQubits, P ≠ pauliIdentity _ →
        ‖pauliExpect P I.circuit.preparedState‖ ≤ (I.eps : ℝ) / 2 := by rfl

/-- The pure-state restriction of `LPC` (no auxiliary qubits are discarded, `main.tex:710`). -/
noncomputable def PureLPC : PromiseProblem LPCInstance :=
  LPC.restrict {I | I.circuit.IsPure}

theorem mem_yes_PureLPC {I : LPCInstance} :
    I ∈ PureLPC.yes ↔ I ∈ LPC.yes ∧ I.circuit.IsPure := by rfl

theorem mem_no_PureLPC {I : LPCInstance} :
    I ∈ PureLPC.no ↔ I ∈ LPC.no ∧ I.circuit.IsPure := by rfl

/-- `LPC` restricted to instances with inverse-polynomial threshold `1 ≤ q(|C|) · ε` (equivalently
`q(|C|) > 0` and `1 / q(|C|) ≤ ε`, avoiding `1 / 0` totalization; `main.tex:376`, Proposition 4.1).
-/
noncomputable def LPCBounded (q : Polynomial ℕ) : PromiseProblem LPCInstance :=
  LPC.restrict {I |
    (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ)}

theorem mem_yes_LPCBounded {q : Polynomial ℕ} {I : LPCInstance} :
    I ∈ (LPCBounded q).yes ↔ I ∈ LPC.yes ∧
      (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by rfl

theorem mem_no_LPCBounded {q : Polynomial ℕ} {I : LPCInstance} :
    I ∈ (LPCBounded q).no ↔ I ∈ LPC.no ∧
      (1 : ℝ) ≤ ((q.eval (encStatePrepCircuit I.circuit).length : ℕ) : ℝ) * (I.eps : ℝ) := by rfl

/-! ### Gap Minimum-Weight Codeword (`\GapMWC`, `main.tex:116-147`, Definition 2.3) -/

/-- An instance `(G, t)` of `λ-GapMWC`: a binary generator matrix `G ∈ 𝔽₂^{r × m}` represented by
its list of rows and a positive integer threshold `t`. -/
@[ext]
structure GapMWCInstance where
  /-- Number of rows `r` of the generator matrix `G`. -/
  rows : ℕ
  /-- Number of columns `m` (codeword length) of `G`. -/
  cols : ℕ
  /-- Row entries of `G` as a list of `rows` bit-lists of length `cols`. -/
  entries : List (List Bool)
  /-- Positive integer weight threshold `t`. -/
  threshold : ℕ

namespace GapMWCInstance

/-- Well-formedness of a `GapMWC` instance: `entries` is an `rows × cols` matrix and `t ≥ 1`. -/
def WellFormed (I : GapMWCInstance) : Prop :=
  I.entries.length = I.rows ∧ (∀ row ∈ I.entries, row.length = I.cols) ∧ 0 < I.threshold

theorem wellFormed_iff (I : GapMWCInstance) :
    I.WellFormed ↔
      I.entries.length = I.rows ∧ (∀ row ∈ I.entries, row.length = I.cols) ∧
        0 < I.threshold := by rfl

/-- The binary generator matrix `G ∈ 𝔽₂^{r × m}` of `I`. -/
def toMatrix (I : GapMWCInstance) : Matrix (Fin I.rows) (Fin I.cols) (ZMod 2) :=
  Matrix.of fun i j => boolToZMod2 ((I.entries.getD i.val []).getD j.val false)

theorem toMatrix_apply (I : GapMWCInstance) (i : Fin I.rows) (j : Fin I.cols) :
    I.toMatrix i j = boolToZMod2 ((I.entries.getD i.val []).getD j.val false) := by rfl

/-- The binary linear code `𝒞(G) = {x G : x ∈ 𝔽₂^r} ⊆ 𝔽₂^m` (`main.tex:129`), as a canonical
`TauCeti.LinearCode`. -/
noncomputable def code (I : GapMWCInstance) : TauCeti.LinearCode (ZMod 2) (Fin I.cols) :=
  I.toMatrix.generatedBy

theorem code_eq (I : GapMWCInstance) : I.code = I.toMatrix.generatedBy := by rfl

/-- The minimum nonzero codeword Hamming weight `Δ(G)` (`main.tex:133`), using `Set.hammingMinDist`
from `TauCeti`. -/
noncomputable def minDist (I : GapMWCInstance) : ℕ :=
  Set.hammingMinDist (I.code : Set (Fin I.cols → ZMod 2))

theorem minDist_eq (I : GapMWCInstance) :
    I.minDist = Set.hammingMinDist (I.code : Set (Fin I.cols → ZMod 2)) := by rfl

/-- For a nontrivial code `𝒞(G) ≠ {0}`, `I.minDist` is attained by a nonzero codeword `x G`. -/
theorem exists_vecMul_hammingNorm_eq_minDist {I : GapMWCInstance} (hne : I.code ≠ ⊥) :
    ∃ x : Fin I.rows → ZMod 2,
      x ᵥ* I.toMatrix ≠ 0 ∧ hammingNorm (x ᵥ* I.toMatrix) = I.minDist := by
  obtain ⟨c, hc, hc0, hnorm⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := I.code.toAddSubgroup) (by
      intro hbot
      apply hne
      ext v
      have := congrArg (v ∈ ·) hbot
      simpa using this)
  obtain ⟨x, rfl⟩ : ∃ x : Fin I.rows → ZMod 2, x ᵥ* I.toMatrix = c := by
    simpa [code, Matrix.generatedBy_def, LinearMap.mem_range, Matrix.vecMulLinear_apply] using hc
  exact ⟨x, hc0, hnorm⟩

/-- Every nonzero codeword `x G` has Hamming weight at least `I.minDist`. -/
theorem minDist_le_hammingNorm_vecMul (I : GapMWCInstance) {x : Fin I.rows → ZMod 2}
    (hx : x ᵥ* I.toMatrix ≠ 0) : I.minDist ≤ hammingNorm (x ᵥ* I.toMatrix) := by
  have hmem : x ᵥ* I.toMatrix ∈ (I.code : Set (Fin I.cols → ZMod 2)) := by
    change x ᵥ* I.toMatrix ∈ I.toMatrix.generatedBy
    rw [Matrix.generatedBy_def, LinearMap.mem_range]
    exact ⟨x, rfl⟩
  have h0 : (0 : Fin I.cols → ZMod 2) ∈ (I.code : Set (Fin I.cols → ZMod 2)) := I.code.zero_mem
  simpa [minDist, hammingDist_zero_right] using Set.hammingMinDist_le hmem h0 hx

/-- Every codeword has weight at most `I.cols`, so `I.minDist ≤ I.cols` whenever `I.code ≠ ⊥`. -/
theorem minDist_le_cols {I : GapMWCInstance} (hne : I.code ≠ ⊥) : I.minDist ≤ I.cols := by
  obtain ⟨x, _, hnorm⟩ := exists_vecMul_hammingNorm_eq_minDist hne
  rw [← hnorm]
  exact (hammingNorm_le_card_fintype (x := x ᵥ* I.toMatrix)).trans_eq (Fintype.card_fin I.cols)

end GapMWCInstance

/-- Framed encoding of `GapMWCInstance`: `(rows, (cols, (entries, threshold)))` with unary
dimensions and binary threshold. -/
def encGapMWCInstance : GapMWCInstance ↪ List Bool where
  toFun I := encPair encUnary (encPair encUnary (encPair (encList encBits) encNat))
    (I.rows, (I.cols, (I.entries, I.threshold)))
  inj' I₁ I₂ h := by
    have h' := (encPair encUnary (encPair encUnary (encPair (encList encBits) encNat))).injective h
    exact GapMWCInstance.ext
      (congrArg Prod.fst h')
      (congrArg (Prod.fst ∘ Prod.snd) h')
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h')
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h')

theorem encGapMWCInstance_apply (I : GapMWCInstance) :
    encGapMWCInstance I =
      encPair encUnary (encPair encUnary (encPair (encList encBits) encNat))
        (I.rows, (I.cols, (I.entries, I.threshold))) := by rfl

private theorem computableInPolyTime_GapMWCInstance_tuple :
    ComputableInPolyTime
      (fun I : GapMWCInstance => (I.rows, (I.cols, (I.entries, I.threshold))))
      encGapMWCInstance
      (encPair encUnary (encPair encUnary (encPair (encList encBits) encNat))) :=
  ComputableInPolyTime.of_eq fun I => (encGapMWCInstance_apply I).symm

theorem computableInPolyTime_GapMWCInstance_rows :
    ComputableInPolyTime GapMWCInstance.rows encGapMWCInstance encUnary :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_GapMWCInstance_tuple

theorem computableInPolyTime_GapMWCInstance_cols :
    ComputableInPolyTime GapMWCInstance.cols encGapMWCInstance encUnary :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_GapMWCInstance_tuple

theorem computableInPolyTime_GapMWCInstance_entries :
    ComputableInPolyTime GapMWCInstance.entries encGapMWCInstance (encList encBits) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_GapMWCInstance_tuple

theorem computableInPolyTime_GapMWCInstance_threshold :
    ComputableInPolyTime GapMWCInstance.threshold encGapMWCInstance encNat :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    computableInPolyTime_GapMWCInstance_tuple

theorem computableInPolyTime_GapMWCInstance_mk {α : Type} {enc : α ↪ List Bool}
    {r m t : α → ℕ} {es : α → List (List Bool)}
    (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hes : ComputableInPolyTime es enc (encList encBits))
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => GapMWCInstance.mk (r a) (m a) (es a) (t a))
      enc encGapMWCInstance :=
  (hr.prod (hm.prod (hes.prod ht))).of_enc_eq fun a =>
    encGapMWCInstance_apply ⟨r a, m a, es a, t a⟩

/-- **Definition 2.3 (`main.tex:137-147`)**: The promise problem `λ-GapMWC` for `λ > 1`.
* Yes-instances: well-formed `(G, t)` with nontrivial `𝒞(G)` and `Δ(G) ≤ t`.
* No-instances: well-formed `(G, t)` with nontrivial `𝒞(G)`, `1 < λ`, and `Δ(G) > λ t`. -/
noncomputable def GapMWC (lam : ℝ) : PromiseProblem GapMWCInstance where
  yes := {I | I.WellFormed ∧ I.code ≠ ⊥ ∧ I.minDist ≤ I.threshold}
  no := {I | I.WellFormed ∧ I.code ≠ ⊥ ∧ 1 < lam ∧ lam * (I.threshold : ℝ) < (I.minDist : ℝ)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro I ⟨hI, _, hle⟩ ⟨_, _, hlam, hgt⟩
    have ht : (0 : ℝ) < (I.threshold : ℝ) := by exact_mod_cast hI.2.2
    have hle' : (I.minDist : ℝ) ≤ (I.threshold : ℝ) := by exact_mod_cast hle
    nlinarith

theorem mem_yes_GapMWC {lam : ℝ} {I : GapMWCInstance} :
    I ∈ (GapMWC lam).yes ↔ I.WellFormed ∧ I.code ≠ ⊥ ∧ I.minDist ≤ I.threshold := by rfl

theorem mem_no_GapMWC {lam : ℝ} {I : GapMWCInstance} :
    I ∈ (GapMWC lam).no ↔
      I.WellFormed ∧ I.code ≠ ⊥ ∧ 1 < lam ∧ lam * (I.threshold : ℝ) < (I.minDist : ℝ) := by rfl

/-! ### Quantum promise complexity classes (`PromiseBQP`, `PromiseQCMA`, `BQPHard`) -/

/-- `PromiseBQP` with respect to an instance encoding `enc`: the lift of `Cslib.Complexity.BQP` to
promise problems (`promiseClass (BQP enc)`). -/
def PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  promiseClass (BQP enc)

theorem mem_PromiseBQP {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseBQP enc ↔ Q ∈ promiseClass (BQP enc) := by rfl

/-- A uniform quantum verifier family `V` is a **QCMA verifier** for a promise problem `Q` with
completeness `c` and soundness `s` when on every yes-instance some classical basis witness `|w⟩` is
accepted with probability at least `c n`, and on every no-instance every classical basis witness
`|w⟩` is accepted with probability at most `s n`. -/
def IsQCMAVerifier {α : Type} (enc : α ↪ List Bool) (c s : ℕ → ℝ)
    (V : UniformVerifierFamily) (Q : PromiseProblem α) : Prop :=
  ∀ a,
    (a ∈ Q.yes →
      ∃ w : Fin (V.witnessLength (enc a).length) → Bool,
        c (enc a).length ≤ V.acceptProb (enc a) (ket w)) ∧
    (a ∈ Q.no →
      ∀ w : Fin (V.witnessLength (enc a).length) → Bool,
        V.acceptProb (enc a) (ket w) ≤ s (enc a).length)

theorem isQCMAVerifier_iff {α : Type} {enc : α ↪ List Bool} {c s : ℕ → ℝ}
    {V : UniformVerifierFamily} {Q : PromiseProblem α} :
    IsQCMAVerifier enc c s V Q ↔
      ∀ a,
        (a ∈ Q.yes →
          ∃ w : Fin (V.witnessLength (enc a).length) → Bool,
            c (enc a).length ≤ V.acceptProb (enc a) (ket w)) ∧
        (a ∈ Q.no →
          ∀ w : Fin (V.witnessLength (enc a).length) → Bool,
            V.acceptProb (enc a) (ket w) ≤ s (enc a).length) := by rfl

/-- **`PromiseQCMA(c, s)`**: promise problems decided by a polynomial-time uniform family of
quantum verifiers receiving a classical witness with completeness `c` and soundness `s`. -/
def PromiseQCMA {α : Type} (c s : ℕ → ℝ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ V : UniformVerifierFamily, IsQCMAVerifier enc c s V Q}

theorem mem_PromiseQCMA {α : Type} {c s : ℕ → ℝ} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseQCMA c s enc ↔ ∃ V : UniformVerifierFamily, IsQCMAVerifier enc c s V Q := by rfl

/-- A promise problem `Y` is **`BQP`-hard** (under deterministic polynomial-time many-one
reductions) when every language `A ∈ BQP encA` reduces to `Y`. -/
def BQPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α),
    A ∈ BQP encA → PromiseProblem.PolyTimeReducible encA encB (PromiseProblem.ofSet A) Y

theorem bqpHard_iff {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    BQPHard encB Y ↔
      ∀ {α : Type} (encA : α ↪ List Bool) (A : Set α),
        A ∈ BQP encA → PromiseProblem.PolyTimeReducible encA encB (PromiseProblem.ofSet A) Y := by
  rfl

end Papers.arxiv_2606_19545
