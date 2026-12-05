module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2608_20113.GraphInvariants

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Strings, Anticommutation Graphs, and Lexicographic Realizations

This module formalizes $n$-qubit Hermitian Pauli strings
$\mathcal{P}_n = \{I, X, Y, Z\}^{\otimes n}$ on top of `Cslib.Quantum.pauliString` and
`Cslib.Quantum.IsDensityMatrix`, together with:

* The set $B_\epsilon(\varrho) = \{P \in \mathcal{P}_n : |\mathrm{tr}(\varrho P)| \ge \epsilon\}$
  (`bigExpectationPaulis`, Eq. (3) / `eq:B-def`), Definition 1 (`IsShadowEstimate`), Conjecture 13
  (`FractionalColoringConjecture`, `conj:13` / `eq:conjecture`), and Open Question `conj:13p`
  (`PolyFractionalColoringQuestion`).
* Anticommutation graphs $G(S)$ (`pauliAnticommGraph`, `anticommGraph`) and the canonical
  injective Pauli realization of any finite simple graph (`canonicalPauliRealization`,
  Gastineau-Hills 1982).
* Kronecker products and powers of density matrices (`kroneckerDensity`, `kroneckerPowerDensity`),
  the generic lexicographic product Pauli realization $T \lex R$ (`lexRealization`, Eq. (10) /
  `eq:lex_operators`) and its iterated powers $T^{\lex m}$ (`lexPowRealization`), together with
  product expectation formulas.
* Concrete verification of Example `lexicographic_example` ($L_3 \lex C_3$ on 5 qubits).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_20113

open Matrix Finset SimpleGraph Cslib.BitString Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### 1. Hermitian `n`-Qubit Pauli Strings -/

section PauliBasics

/-- Single-qubit Pauli letter: `I`, `X`, `Y`, or `Z`. -/
inductive SinglePauli : Type
  /-- Identity `I`. -/
  | I
  /-- Pauli `X`. -/
  | X
  /-- Pauli `Y`. -/
  | Y
  /-- Pauli `Z`. -/
  | Z
deriving DecidableEq

/-- The `X`-bit of a single-qubit Pauli letter (`true` for `X` and `Y`). -/
@[expose] def SinglePauli.xBit : SinglePauli → Bool
  | .I => false
  | .X => true
  | .Y => true
  | .Z => false

/-- The `Z`-bit of a single-qubit Pauli letter (`true` for `Z` and `Y`). -/
@[expose] def SinglePauli.zBit : SinglePauli → Bool
  | .I => false
  | .X => false
  | .Y => true
  | .Z => true

/-- An unsigned `n`-qubit Pauli string label in `𝒫_n = {I, X, Y, Z}^{⊗ n}`, encoded by its
`X`-support `x` and `Z`-support `z` (`(false, false) ↦ I`, `(true, false) ↦ X`,
`(false, true) ↦ Z`, `(true, true) ↦ Y`). -/
@[ext]
structure PauliLabel (n : ℕ) : Type where
  /-- The `X`-support bit string. -/
  x : Fin n → Bool
  /-- The `Z`-support bit string. -/
  z : Fin n → Bool

namespace PauliLabel

/-- Construct a `PauliLabel n` from a word of single-qubit Pauli letters. -/
@[expose] def ofWord {n : ℕ} (w : Fin n → SinglePauli) : PauliLabel n where
  x := fun k ↦ (w k).xBit
  z := fun k ↦ (w k).zBit

/-- Equivalence between `PauliLabel n` and pairs of `n`-bit strings. -/
def equivProd (n : ℕ) : PauliLabel n ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun P := (P.x, P.z)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : DecidableEq (PauliLabel n) := (equivProd n).decidableEq

instance (n : ℕ) : Fintype (PauliLabel n) := Fintype.ofEquiv _ (equivProd n).symm

instance (n : ℕ) : Inhabited (PauliLabel n) := ⟨⟨0, 0⟩⟩

/-- The `n`-qubit identity Pauli label `I^{⊗ n}`. -/
@[expose] def id (n : ℕ) : PauliLabel n := ⟨0, 0⟩

/-- Symplectic inner product `P.x · Q.z ⊕ P.z · Q.x` in `Bool`: `true` iff `P` and `Q`
anticommute. -/
@[expose] def symp {n : ℕ} (P Q : PauliLabel n) : Bool :=
  P.x ⬝ᵥ Q.z + P.z ⬝ᵥ Q.x

theorem symp_comm {n : ℕ} (P Q : PauliLabel n) : P.symp Q = Q.symp P := by
  simp only [symp, dotProduct_comm P.x Q.z, dotProduct_comm P.z Q.x, add_comm]

theorem symp_self {n : ℕ} (P : PauliLabel n) : P.symp P = false := by
  simp only [symp, dotProduct_comm P.z P.x]
  exact BooleanRing.add_self (P.x ⬝ᵥ P.z)

/-- Two Pauli labels with zero `X`-support commute. -/
theorem symp_of_x_eq_zero {n : ℕ} {P Q : PauliLabel n} (hP : P.x = 0) (hQ : Q.x = 0) :
    P.symp Q = false := by
  simp [symp, hP, hQ]
  rfl

/-- Number of `Y` positions (`P.x k && P.z k`) in a Pauli label `P`. -/
@[expose] def yCount {n : ℕ} (P : PauliLabel n) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ P.x k && P.z k).card

/-- A Pauli label with zero `X`-support has zero `Y` positions. -/
theorem yCount_of_x_eq_zero {n : ℕ} {P : PauliLabel n} (hP : P.x = 0) :
    P.yCount = 0 := by
  simp [yCount, hP]

end PauliLabel

/-- Phase factor `i^{yCount P}` turning `X^a Z^b` into the Hermitian Pauli string
`P ∈ {I, X, Y, Z}^{⊗ n}` (since `i X Z = Y`). -/
noncomputable def pauliPhase {n : ℕ} (P : PauliLabel n) : ℂ :=
  Complex.I ^ P.yCount

/-- Formula for `pauliPhase P` in terms of `P.yCount`. -/
theorem pauliPhase_eq_I_pow {n : ℕ} (P : PauliLabel n) :
    pauliPhase P = Complex.I ^ P.yCount := by
  rfl

/-- The Hermitian `n`-qubit Pauli matrix corresponding to `P : PauliLabel n`, built from
`Cslib.Quantum.pauliString` via `pauliMatrix P = i^{yCount P} • X^{P.x} Z^{P.z}`. -/
noncomputable def pauliMatrix {n : ℕ} (P : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliPhase P • Cslib.Quantum.pauliString P.x P.z

/-- Matrix entry formula for `pauliMatrix P`. -/
theorem pauliMatrix_apply {n : ℕ} (P : PauliLabel n) (y z : Fin n → Bool) :
    pauliMatrix P y z =
      if z = y + P.x then Complex.I ^ P.yCount * (signVal (P.z ⬝ᵥ z) : ℂ) else 0 := by
  simp only [pauliMatrix, pauliPhase, Matrix.smul_apply, pauliString_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Matrix-vector action of `pauliMatrix P` on any `n`-qubit state vector `v`. -/
theorem pauliMatrix_mulVec {n : ℕ} (P : PauliLabel n) (v : (Fin n → Bool) → ℂ)
    (y : Fin n → Bool) :
    (pauliMatrix P *ᵥ v) y =
      pauliPhase P * (signVal (P.z ⬝ᵥ (y + P.x)) : ℂ) * v (y + P.x) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (y + P.x)]
  · simp [pauliMatrix, pauliString_apply, mul_assoc]
  · intro z _ hz
    simp [pauliMatrix, pauliString_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma signVal_sum_finset {α : Type*} (s : Finset α) (f : α → Bool) :
    (signVal (∑ k ∈ s, f k) : ℂ) = (-1 : ℂ) ^ (s.filter fun k ↦ f k = true).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, pow_zero]
    exact_mod_cast signVal_false
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    have hxor : signVal (f a + ∑ k ∈ s, f k) = signVal (f a) * signVal (∑ k ∈ s, f k) :=
      signVal_xor (f a) (∑ k ∈ s, f k)
    push_cast [hxor]
    rw [ih]
    cases hfa : f a
    · simp
    · simp only [↓reduceIte, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1),
        pow_succ', signVal_true]
      push_cast
      ring

private lemma signVal_dotProduct_eq_neg_one_pow {n : ℕ} (P : PauliLabel n) :
    (signVal (P.x ⬝ᵥ P.z) : ℂ) = (-1 : ℂ) ^ P.yCount := by
  have hdot : P.x ⬝ᵥ P.z = ∑ k : Fin n, (P.x k && P.z k) := rfl
  rw [hdot, signVal_sum_finset]
  congr 2

/-- Every Pauli matrix `pauliMatrix P` is Hermitian. -/
theorem pauliMatrix_isHermitian {n : ℕ} (P : PauliLabel n) : (pauliMatrix P).IsHermitian := by
  rw [IsHermitian, pauliMatrix, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliXPow_isHermitian P.x).eq, (pauliZPow_isHermitian P.z).eq,
    pauliZPow_mul_pauliXPow, smul_smul, ← pauliString]
  congr 1
  rw [pauliPhase, signVal_dotProduct_eq_neg_one_pow, star_pow, Complex.star_def,
    Complex.conj_I, ← mul_pow]
  simp

/-- Every Pauli matrix `pauliMatrix P` squares to `1`. -/
theorem pauliMatrix_mul_self {n : ℕ} (P : PauliLabel n) :
    pauliMatrix P * pauliMatrix P = 1 := by
  rw [pauliMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString,
    Matrix.mul_assoc, ← Matrix.mul_assoc (pauliZPow P.z), pauliZPow_mul_pauliXPow,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    pauliXPow_mul_self, Matrix.one_mul, pauliZPow_mul_self]
  have hc : pauliPhase P * pauliPhase P * (signVal (P.x ⬝ᵥ P.z) : ℂ) = 1 := by
    rw [pauliPhase, signVal_dotProduct_eq_neg_one_pow, ← mul_pow, ← mul_pow]
    have h1 : Complex.I * Complex.I * (-1 : ℂ) = 1 := by
      rw [Complex.I_mul_I]
      ring
    rw [h1, one_pow]
  rw [hc, one_smul]

/-- Every Pauli matrix `pauliMatrix P` is unitary. -/
theorem pauliMatrix_mem_unitaryGroup {n : ℕ} (P : PauliLabel n) :
    pauliMatrix P ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (pauliMatrix P)ᴴ * pauliMatrix P = 1
  rw [(pauliMatrix_isHermitian P).eq, pauliMatrix_mul_self]

/-- The identity Pauli label maps to the identity matrix. -/
@[simp]
theorem pauliMatrix_id (n : ℕ) : pauliMatrix (PauliLabel.id n) = 1 := by
  have hy : (PauliLabel.id n).yCount = 0 := by
    simp [PauliLabel.yCount, PauliLabel.id]
  rw [pauliMatrix, pauliPhase, hy, pow_zero, one_smul, pauliString]
  simp [PauliLabel.id, pauliXPow_zero, pauliZPow_zero]

/-- Commutation relation for Pauli matrices:
`P * Q = (-1)^{symp(P, Q)} Q * P`. -/
theorem pauliMatrix_mul_comm_law {n : ℕ} (P Q : PauliLabel n) :
    pauliMatrix P * pauliMatrix Q =
      (signVal (P.symp Q) : ℂ) • (pauliMatrix Q * pauliMatrix P) := by
  have hPQ : pauliString P.x P.z * pauliString Q.x Q.z =
      (signVal (Q.x ⬝ᵥ P.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
    rw [pauliString, pauliString, pauliString, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliZPow P.z), pauliZPow_mul_pauliXPow, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul,
      Matrix.mul_assoc, pauliZPow_mul]
  have hQP : pauliString Q.x Q.z * pauliString P.x P.z =
      (signVal (P.x ⬝ᵥ Q.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
    rw [pauliString, pauliString, pauliString, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pauliZPow Q.z), pauliZPow_mul_pauliXPow, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul,
      Matrix.mul_assoc, pauliZPow_mul, add_comm Q.x P.x, add_comm Q.z P.z]
  simp only [pauliMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPQ, hQP]
  congr 1
  have hsymp : signVal (P.symp Q) * signVal (P.x ⬝ᵥ Q.z) = signVal (Q.x ⬝ᵥ P.z) := by
    rw [PauliLabel.symp, show P.x ⬝ᵥ Q.z + P.z ⬝ᵥ Q.x = (P.x ⬝ᵥ Q.z ^^ P.z ⬝ᵥ Q.x) from rfl,
      signVal_xor, mul_comm (signVal (P.x ⬝ᵥ Q.z)), mul_assoc, signVal_mul_self, mul_one,
      dotProduct_comm P.z Q.x]
  have hsympC : (signVal (P.symp Q) : ℂ) * (signVal (P.x ⬝ᵥ Q.z) : ℂ) =
      (signVal (Q.x ⬝ᵥ P.z) : ℂ) := by
    exact_mod_cast hsymp
  rw [← hsympC]
  ring

/-- Trace of a `Cslib.Quantum.pauliString`. -/
theorem trace_pauliString {n : ℕ} (a b : Fin n → Bool) :
    (Cslib.Quantum.pauliString a b).trace =
      if a = 0 ∧ b = 0 then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, pauliString_apply]
  by_cases ha : a = 0
  · subst ha
    have hdiag (y : Fin n → Bool) : (if y = y + 0 then (signVal (b ⬝ᵥ y) : ℂ) else 0) =
        (signVal (b ⬝ᵥ y) : ℂ) := by simp
    simp only [hdiag, true_and]
    have horth := sum_signVal_dotProduct_mul_signVal_dotProduct b 0
    have h0 : signVal (0 : Bool) = 1 := signVal_false
    simp only [zero_dotProduct, h0, mul_one] at horth
    have horthC : (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) =
        ((∑ y : Fin n → Bool, signVal (b ⬝ᵥ y) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [horthC, horth]
    split_ifs with hb <;> simp [Fintype.card_fin]
  · have hzero (y : Fin n → Bool) : y ≠ y + a := by
      intro h
      apply ha
      have h' := congrArg (fun z ↦ y + z) h
      simp only [← add_assoc, Cslib.BitString.add_self, zero_add] at h'
      exact h'.symm
    simp [ha, hzero]

/-- Trace of `pauliMatrix P * pauliMatrix Q` is `2^n` when `P = Q` and `0` otherwise. -/
theorem trace_pauliMatrix_mul {n : ℕ} (P Q : PauliLabel n) :
    (pauliMatrix P * pauliMatrix Q).trace = if P = Q then (2 : ℂ) ^ n else 0 := by
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ite_eq_left rfl, pauliMatrix_mul_self, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right hPQ]
    have hmul : pauliMatrix P * pauliMatrix Q =
        (pauliPhase P * pauliPhase Q * (signVal (Q.x ⬝ᵥ P.z) : ℂ)) •
          pauliString (P.x + Q.x) (P.z + Q.z) := by
      simp only [pauliMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [pauliString, pauliString, pauliString, Matrix.mul_assoc,
        ← Matrix.mul_assoc (pauliZPow P.z), pauliZPow_mul_pauliXPow, Matrix.smul_mul,
        Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliXPow_mul,
        Matrix.mul_assoc, pauliZPow_mul, smul_smul]
      congr 1
      ring
    rw [hmul, Matrix.trace_smul, trace_pauliString]
    have hne : ¬ (P.x + Q.x = 0 ∧ P.z + Q.z = 0) := by
      rintro ⟨hx, hz⟩
      apply hPQ
      ext k
      · have h1 := congrFun hx k
        have h2 := congrArg (fun b ↦ b + Q.x k) h1
        simpa [add_assoc, BooleanRing.add_self] using h2
      · have h1 := congrFun hz k
        have h2 := congrArg (fun b ↦ b + Q.z k) h1
        simpa [add_assoc, BooleanRing.add_self] using h2
    simp [hne]

/-- Distinct Pauli labels map to distinct matrices. -/
theorem pauliMatrix_injective (n : ℕ) : Function.Injective (@pauliMatrix n) := by
  intro P Q hEq
  by_contra hne
  have h1 := trace_pauliMatrix_mul P Q
  rw [← hEq, pauliMatrix_mul_self, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ite_eq_right hne] at h1
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  exact h2 (by simp at h1)

/-- Two Pauli matrices anticommute iff their symplectic inner product is `true`. -/
theorem pauliMatrix_anticommute_iff {n : ℕ} (P Q : PauliLabel n) :
    pauliMatrix P * pauliMatrix Q = -(pauliMatrix Q * pauliMatrix P) ↔ P.symp Q = true := by
  rw [pauliMatrix_mul_comm_law P Q]
  cases h : P.symp Q
  · simp only [signVal_false, Complex.ofReal_one, one_smul, Bool.false_eq_true, iff_false]
    intro heq
    have h2 : (2 : ℂ) • (pauliMatrix Q * pauliMatrix P) = 0 := by
      calc (2 : ℂ) • (pauliMatrix Q * pauliMatrix P)
          = pauliMatrix Q * pauliMatrix P + pauliMatrix Q * pauliMatrix P := by
              rw [two_smul]
        _ = -(pauliMatrix Q * pauliMatrix P) + pauliMatrix Q * pauliMatrix P := by
              nth_rewrite 1 [heq]
              rfl
        _ = 0 := neg_add_cancel _
    have hzero : pauliMatrix Q * pauliMatrix P = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 : pauliMatrix P = 0 := by
      have := congrArg (fun M ↦ pauliMatrix Q * M) hzero
      simpa [← Matrix.mul_assoc, pauliMatrix_mul_self] using this
    have hI : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
      rw [← pauliMatrix_mul_self P, h1, Matrix.mul_zero]
    have htr := congrArg Matrix.trace hI
    simp only [Matrix.trace_one, Matrix.trace_zero, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htr
    exact (pow_ne_zero n two_ne_zero : (2 : ℂ) ^ n ≠ 0) (by exact_mod_cast htr)
  · simp [signVal_true]

/-- Two Pauli matrices commute iff their symplectic inner product is `false`. -/
theorem pauliMatrix_commute_iff {n : ℕ} (P Q : PauliLabel n) :
    pauliMatrix P * pauliMatrix Q = pauliMatrix Q * pauliMatrix P ↔ P.symp Q = false := by
  cases h : P.symp Q
  · simp [pauliMatrix_mul_comm_law P Q, h]
  · simp only [Bool.true_eq_false, iff_false]
    intro hcomm
    have hanti := (pauliMatrix_anticommute_iff P Q).mpr h
    have hneg : pauliMatrix Q * pauliMatrix P = -(pauliMatrix Q * pauliMatrix P) :=
      hcomm.symm.trans hanti
    have h2 : (2 : ℂ) • (pauliMatrix Q * pauliMatrix P) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hneg]
      exact neg_add_cancel _
    have hzero : pauliMatrix Q * pauliMatrix P = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 : pauliMatrix P = 0 := by
      have := congrArg (fun M ↦ pauliMatrix Q * M) hzero
      simpa [← Matrix.mul_assoc, pauliMatrix_mul_self] using this
    have hI : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 0 := by
      rw [← pauliMatrix_mul_self P, h1, Matrix.mul_zero]
    have htr := congrArg Matrix.trace hI
    simp only [Matrix.trace_one, Matrix.trace_zero, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htr
    exact (pow_ne_zero n two_ne_zero : (2 : ℂ) ^ n ≠ 0) (by exact_mod_cast htr)

end PauliBasics

/-! ### 2. Density-Matrix Expectation Values, Anticommutation Graphs, and Conjecture 13 -/

section ExpectationsAndConjecture

/-- For Hermitian matrices `A` and `B`, `tr(A * B)` is real. -/
theorem trace_mul_im_eq_zero {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
  exact hconj

/-- For positive semidefinite matrices `A` and `B`, `0 ≤ Re(tr(A * B))`. -/
theorem trace_mul_re_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ((A * B).trace).re := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hfac : A = Xᴴ * X := by simpa [Matrix.star_eq_conjTranspose] using hX
  have hsand : (X * B * Xᴴ).PosSemidef := hB.mul_mul_conjTranspose_same X
  have htr : (A * B).trace = (X * B * Xᴴ).trace := by
    rw [hfac, Matrix.mul_assoc, Matrix.trace_mul_comm Xᴴ (X * B)]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hdiag : (0 : ℂ) ≤ (X * B * Xᴴ) i i := hsand.diag_nonneg
  exact (Complex.le_def.mp hdiag).1

/-- For any density matrix `ρ` and Hermitian involution `A` (`Aᴴ = A`, `A * A = 1`),
`|(ρ * A).trace.re| ≤ 1` and `(ρ * A).trace` is real. -/
theorem abs_trace_mul_re_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hAh : A.IsHermitian) (hA2 : A * A = 1) :
    |((ρ * A).trace).re| ≤ 1 := by
  have hsub_psd : (1 - A).PosSemidef := by
    have hfac : (1 - A) = ((1 / 2 : ℝ) : ℂ) • ((1 - A)ᴴ * (1 - A)) := by
      rw [conjTranspose_sub, conjTranspose_one, hAh.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hA2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
    rw [hfac]
    have hpos : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - A)).smul hpos
  have hadd_psd : (1 + A).PosSemidef := by
    have hfac : (1 + A) = ((1 / 2 : ℝ) : ℂ) • ((1 + A)ᴴ * (1 + A)) := by
      rw [conjTranspose_add, conjTranspose_one, hAh.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hA2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast
      ring
    rw [hfac]
    have hpos : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + A)).smul hpos
  have h1 := trace_mul_re_nonneg hρ.posSemidef hsub_psd
  have h2 := trace_mul_re_nonneg hρ.posSemidef hadd_psd
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρ.trace_eq_one,
    Complex.sub_re, Complex.one_re] at h1
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, hρ.trace_eq_one,
    Complex.add_re, Complex.one_re] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Real expectation value `tr(ρ P)` of a Hermitian Pauli observable `P` in a state `ρ`. -/
noncomputable def pauliExpect {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (P : PauliLabel n) : ℝ :=
  ((ρ * pauliMatrix P).trace).re

/-- For any Hermitian matrix `ρ`, `(ρ * pauliMatrix P).trace = (pauliExpect ρ P : ℂ)`. -/
theorem trace_mul_pauliMatrix_eq_ofReal {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : ρ.IsHermitian) (P : PauliLabel n) :
    (ρ * pauliMatrix P).trace = (pauliExpect ρ P : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [trace_mul_im_eq_zero hρ (pauliMatrix_isHermitian P)]

/-- For any density matrix `ρ`, `‖(ρ * pauliMatrix P).trace‖ = |pauliExpect ρ P|`. -/
theorem norm_trace_mul_pauliMatrix {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (P : PauliLabel n) :
    ‖(ρ * pauliMatrix P).trace‖ = |pauliExpect ρ P| := by
  rw [trace_mul_pauliMatrix_eq_ofReal hρ.posSemidef.isHermitian P, Complex.norm_real,
    Real.norm_eq_abs]

/-- For any density matrix `ρ` and Pauli string `P`, `|pauliExpect ρ P| ≤ 1`. -/
theorem abs_pauliExpect_le_one {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (P : PauliLabel n) :
    |pauliExpect ρ P| ≤ 1 :=
  abs_trace_mul_re_le_one hρ (pauliMatrix_isHermitian P) (pauliMatrix_mul_self P)

/-- The expectation value of the identity Pauli string on any density matrix is `1`. -/
theorem pauliExpect_id {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    pauliExpect ρ (PauliLabel.id n) = 1 := by
  simp [pauliExpect, pauliMatrix_id, hρ.trace_eq_one]

/-- The **anticommutation graph** on all `n`-qubit Pauli strings `𝒫_n`: two Pauli strings are
adjacent iff they anticommute (`main.tex:322-325`). -/
def pauliAnticommGraph (n : ℕ) : SimpleGraph (PauliLabel n) where
  Adj P Q := P.symp Q = true
  symm := ⟨fun P Q h ↦ by rw [PauliLabel.symp_comm]; exact h⟩
  loopless := ⟨fun P h ↦ by simp [PauliLabel.symp_self] at h⟩

/-- Adjacency in `pauliAnticommGraph n` in terms of the symplectic inner product. -/
theorem pauliAnticommGraph_adj_iff {n : ℕ} {P Q : PauliLabel n} :
    (pauliAnticommGraph n).Adj P Q ↔ P.symp Q = true := by
  rfl

/-- Adjacency in `pauliAnticommGraph n` is equivalent to matrix anticommutation
`A_i A_j = - A_j A_i`. -/
theorem pauliAnticommGraph_adj_iff_anticommute {n : ℕ} {P Q : PauliLabel n} :
    (pauliAnticommGraph n).Adj P Q ↔
      pauliMatrix P * pauliMatrix Q = -(pauliMatrix Q * pauliMatrix P) :=
  (pauliMatrix_anticommute_iff P Q).symm

/-- The induced **anticommutation graph** `G(S)` of a set `S ⊆ 𝒫_n` of `n`-qubit Pauli strings
(`main.tex:321-325`). -/
def anticommGraph {n : ℕ} (S : Set (PauliLabel n)) : SimpleGraph S :=
  (pauliAnticommGraph n).induce S

/-- Inclusion of an induced anticommutation graph along a subset inclusion `S ⊆ T`. -/
def anticommGraphEmbeddingOfSubset {n : ℕ} {S T : Set (PauliLabel n)} (hST : S ⊆ T) :
    anticommGraph S ↪g anticommGraph T where
  toFun := fun x ↦ ⟨x.1, hST x.2⟩
  inj' := fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' := Iff.rfl

/-- The set `B_ε(ρ) = {P ∈ 𝒫_n : |tr(ρ P)| ≥ ε}` of `n`-qubit Pauli strings whose expectation
value magnitude in `ρ` is at least `ε` (Eq. (3) / `eq:B-def` of `arXiv:2608.20113`). -/
def bigExpectationPaulis (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ) :
    Set (PauliLabel n) :=
  {P : PauliLabel n | ε ≤ ‖(ρ * pauliMatrix P).trace‖}

/-- Fractional chromatic number `χ_f(B_ε(ρ))` of the anticommutation graph induced by
`B_ε(ρ)`. -/
noncomputable def chifBigExpectation (n : ℕ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ) : ℝ :=
  let _ : Fintype (bigExpectationPaulis n ρ ε) := Fintype.ofFinite _
  fractionalChromaticNumber (anticommGraph (bigExpectationPaulis n ρ ε))

/-- Accuracy condition of **Definition 1 (Shadow tomography)** (`main.tex:125-128`): estimates
`y P` approximate `tr(P ρ)` within additive error `ε` for every `P ∈ S`. -/
def IsShadowEstimate (n : ℕ) (S : Set (PauliLabel n))
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ε : ℝ) (y : PauliLabel n → ℂ) : Prop :=
  ∀ P ∈ S, ‖y P - (pauliMatrix P * ρ).trace‖ ≤ ε

/-- **Conjecture 13 of King–Gosset–Kothari–Babbush** (`conj:13`, Eq. (4) / `eq:conjecture` of
`arXiv:2608.20113`): there exists a universal constant `C` such that for every `n`, every
`n`-qubit quantum state `ρ`, and every `ε ∈ (0, 1)`, `χ_f(G(B_ε(ρ))) · ε^2 ≤ C`. -/
def FractionalColoringConjecture : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    IsDensityMatrix ρ → ∀ ε : ℝ, 0 < ε → ε < 1 →
      chifBigExpectation n ρ ε * ε ^ 2 ≤ C

/-- Expansion of `FractionalColoringConjecture`. -/
theorem fractionalColoringConjecture_iff :
    FractionalColoringConjecture ↔
      ∃ C : ℝ, ∀ (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        IsDensityMatrix ρ → ∀ ε : ℝ, 0 < ε → ε < 1 →
          chifBigExpectation n ρ ε * ε ^ 2 ≤ C :=
  Iff.rfl

/-- **Open Question (`conj:13p`, `main.tex:930-942`)**: does there exist `κ > 0` such that
`χ_f(G(B_ε(ρ))) = O(ε^{-κ})` uniformly over all `n`, `n`-qubit states `ρ`, and `ε ∈ (0, 1)`? -/
def PolyFractionalColoringQuestion : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    IsDensityMatrix ρ → ∀ ε : ℝ, 0 < ε → ε < 1 →
      chifBigExpectation n ρ ε * ε ^ κ ≤ C

/-- Expansion of `PolyFractionalColoringQuestion`. -/
theorem polyFractionalColoringQuestion_iff :
    PolyFractionalColoringQuestion ↔
      ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        IsDensityMatrix ρ → ∀ ε : ℝ, 0 < ε → ε < 1 →
          chifBigExpectation n ρ ε * ε ^ κ ≤ C :=
  Iff.rfl

/-- If a Pauli realization `f : G ↪g pauliAnticommGraph n` satisfies `ε ≤ |tr(ρ (f v))|` for all
`v : V`, then `χ_f(G) ≤ χ_f(G(B_ε(ρ)))`. -/
theorem fractionalChromaticNumber_le_chifBigExpectation {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {ε : ℝ}
    (f : G ↪g pauliAnticommGraph n)
    (hf : ∀ v : V, ε ≤ ‖(ρ * pauliMatrix (f v)).trace‖) :
    fractionalChromaticNumber G ≤ chifBigExpectation n ρ ε := by
  let _ : Fintype (bigExpectationPaulis n ρ ε) := Fintype.ofFinite _
  let emb : G ↪g anticommGraph (bigExpectationPaulis n ρ ε) := {
    toFun := fun v ↦ ⟨f v, hf v⟩
    inj' := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
    map_rel_iff' := fun {u v} ↦ f.map_rel_iff
  }
  exact fractionalChromaticNumber_le_of_embedding emb

end ExpectationsAndConjecture

/-! ### 3. Canonical Pauli Realization for Every Finite Simple Graph -/

section CanonicalRealization

/-- **Gastineau-Hills realization (`main.tex:329-330`)**: every finite simple graph `G` on `V`
admits an injective unsigned Pauli realization on `|V|` qubits, placing `X` at qubit `v` and `Z`
at every neighbor `u < v`. -/
noncomputable def canonicalPauliRealization {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ↪g pauliAnticommGraph (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let toLabel (v : V) : PauliLabel (Fintype.card V) := {
    x := fun k ↦ if k = e v then true else false
    z := fun k ↦ if k < e v ∧ G.Adj (e.symm k) v then true else false
  }
  have hinj : Function.Injective toLabel := by
    intro u v hEq
    have hx := congrFun (congrArg PauliLabel.x hEq) (e u)
    simp only [toLabel, ↓reduceIte] at hx
    by_cases h : e u = e v
    · exact e.injective h
    · simp [h] at hx
  refine {
    toFun := toLabel
    inj' := hinj
    map_rel_iff' := fun {u v} ↦ ?_
  }
  change (toLabel u).symp (toLabel v) = true ↔ G.Adj u v
  have hdot1 : (toLabel u).x ⬝ᵥ (toLabel v).z =
      if e u < e v ∧ G.Adj u v then true else false := by
    simp only [dotProduct, toLabel]
    rw [Finset.sum_eq_single (e u)]
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      change (true && if e u < e v ∧ G.Adj u v then true else false) = _
      simp
    · intro k _ hne
      simp only [ite_eq_right hne]
      rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot2 : (toLabel u).z ⬝ᵥ (toLabel v).x =
      if e v < e u ∧ G.Adj v u then true else false := by
    simp only [dotProduct, toLabel]
    rw [Finset.sum_eq_single (e v)]
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      change ((if e v < e u ∧ G.Adj v u then true else false) && true) = _
      simp
    · intro k _ hne
      simp only [ite_eq_right hne]
      change ((if k < e u ∧ G.Adj (e.symm k) u then true else false) && false) = false
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [PauliLabel.symp, hdot1, hdot2]
  rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
  · have hnot : ¬ (e v < e u) := not_lt.mpr hlt.le
    simp only [hlt, hnot, true_and, false_and, ↓reduceIte]
    change ((if G.Adj u v then true else false) ^^ false) = true ↔ G.Adj u v
    by_cases hadj : G.Adj u v <;> simp [hadj]
  · have huv : u = v := e.injective heq
    subst huv
    simp only [lt_irrefl, false_and, ↓reduceIte]
    change (false ^^ false) = true ↔ G.Adj u u
    simp
  · have hnot : ¬ (e u < e v) := not_lt.mpr hgt.le
    simp only [hgt, hnot, true_and, false_and, ↓reduceIte]
    change (false ^^ if G.Adj v u then true else false) = true ↔ G.Adj u v
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm]
    · have hnot' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hnot']

end CanonicalRealization

/-! ### 4. Kronecker Density Matrices and Lexicographic Pauli Realizations -/

section LexRealization

private lemma trace_reindex_eq {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (M : Matrix α α R) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Reindexing an `n`-qubit density matrix along an equivalence `α ≃ β` preserves
`IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.reindex_apply] using hρ.posSemidef.submatrix e.symm
  · rw [trace_reindex_eq, hρ.trace_eq_one]

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix α α ℂ} {σ : Matrix β β ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) :=
  ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩

/-- The `κ`-fold Kronecker power of a square matrix `A`, with entry
`(v, u) ↦ ∏ i, A (v i) (u i)`. -/
def kronPower (κ : Type*) {ι R : Type*} [CommMonoid R] [Fintype κ] (A : Matrix ι ι R) :
    Matrix (κ → ι) (κ → ι) R :=
  Matrix.of fun v u ↦ ∏ i : κ, A (v i) (u i)

/-- Conjugate transpose commutes with `kronPower`. -/
theorem conjTranspose_kronPower {ι κ : Type*} [Fintype κ]
    (A : Matrix ι ι ℂ) : (kronPower κ A)ᴴ = kronPower κ Aᴴ := by
  ext v u
  simp [Matrix.conjTranspose_apply, kronPower]

/-- Multiplication distributes over `kronPower`. -/
theorem kronPower_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι ι ℂ) : kronPower κ (A * B) = kronPower κ A * kronPower κ B := by
  ext v u
  simp only [kronPower, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]

/-- Trace of `kronPower κ A` equals `A.trace ^ Fintype.card κ`. -/
theorem trace_kronPower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) : (kronPower κ A).trace = A.trace ^ Fintype.card κ := by
  simp only [Matrix.trace, Matrix.diag_apply, kronPower, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (_ : κ) (j : ι) ↦ A j j), Finset.prod_const, Finset.card_univ]

/-- The `κ`-fold Kronecker power of a density matrix is a density matrix. -/
theorem isDensityMatrix_kronPower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (kronPower κ ρ) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.posSemidef.nonneg
    have hfac : ρ = Xᴴ * X := by simpa [Matrix.star_eq_conjTranspose] using hX
    rw [hfac, kronPower_mul, ← conjTranspose_kronPower]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · rw [trace_kronPower, hρ.trace_eq_one, one_pow]

/-- Canonical equivalence splitting `Fin (n₁ + n₂) → Bool` into two registers. -/
def bitStringAppendEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) where
  toFun f := (fun i ↦ f (Fin.castAdd n₂ i), fun j ↦ f (Fin.natAdd n₁ j))
  invFun p := Fin.addCases p.1 p.2
  left_inv f := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext k <;> simp

/-- Canonical equivalence splitting `Fin (k * n) → Bool` into `k` registers of `n` qubits. -/
def bitStringProdEquiv (k n : ℕ) :
    (Fin (k * n) → Bool) ≃ (Fin k → Fin n → Bool) where
  toFun f j m := f (finProdFinEquiv (j, m))
  invFun g idx := g (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv f := by
    ext idx
    change f (finProdFinEquiv (finProdFinEquiv.symm idx)) = f idx
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    ext j m
    change g (finProdFinEquiv.symm (finProdFinEquiv (j, m))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, m))).2 = g j m
    rw [Equiv.symm_apply_apply]

/-- Kronecker product of an `n₁`-qubit and `n₂`-qubit density matrix, reindexed onto
`Fin (n₁ + n₂) → Bool`. -/
noncomputable def kroneckerDensity {n₁ n₂ : ℕ}
    (ρ₁ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ)
    (ρ₂ : Matrix (Fin n₂ → Bool) (Fin n₂ → Bool) ℂ) :
    Matrix (Fin (n₁ + n₂) → Bool) (Fin (n₁ + n₂) → Bool) ℂ :=
  Matrix.reindex (bitStringAppendEquiv n₁ n₂).symm (bitStringAppendEquiv n₁ n₂).symm (ρ₁ ⊗ₖ ρ₂)

/-- `kroneckerDensity` of two density matrices is a density matrix. -/
theorem isDensityMatrix_kroneckerDensity {n₁ n₂ : ℕ}
    {ρ₁ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ}
    {ρ₂ : Matrix (Fin n₂ → Bool) (Fin n₂ → Bool) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (kroneckerDensity ρ₁ ρ₂) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kronecker h₁ h₂)

/-- `k`-fold Kronecker power of an `n`-qubit density matrix, reindexed onto
`Fin (k * n) → Bool`. -/
noncomputable def kroneckerPowerDensity (k : ℕ) {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (k * n) → Bool) (Fin (k * n) → Bool) ℂ :=
  Matrix.reindex (bitStringProdEquiv k n).symm (bitStringProdEquiv k n).symm
    (kronPower (Fin k) ρ)

/-- `kroneckerPowerDensity` of a density matrix is a density matrix. -/
theorem isDensityMatrix_kroneckerPowerDensity (k : ℕ) {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (kroneckerPowerDensity k ρ) :=
  isDensityMatrix_reindex (bitStringProdEquiv k n).symm
    (isDensityMatrix_kronPower (κ := Fin k) hρ)

/-- Tensor product of two Pauli labels `P : PauliLabel n₁` and `Q : PauliLabel n₂` on
`n₁ + n₂` qubits. -/
def pauliAppend {n₁ n₂ : ℕ} (P : PauliLabel n₁) (Q : PauliLabel n₂) :
    PauliLabel (n₁ + n₂) where
  x := (bitStringAppendEquiv n₁ n₂).symm (P.x, Q.x)
  z := (bitStringAppendEquiv n₁ n₂).symm (P.z, Q.z)

/-- Embedding a single Pauli label `R : PauliLabel n` into slot `i : Fin k` of `k` registers
(identity on all other slots), corresponding to `I ⊗ ⋯ ⊗ R ⊗ ⋯ ⊗ I` in Eq. (10). -/
def pauliEmbedSlot (k : ℕ) {n : ℕ} (i : Fin k) (R : PauliLabel n) :
    PauliLabel (k * n) where
  x := (bitStringProdEquiv k n).symm (fun j ↦ if j = i then R.x else 0)
  z := (bitStringProdEquiv k n).symm (fun j ↦ if j = i then R.z else 0)

private lemma dotProduct_bitStringAppendEquiv {n₁ n₂ : ℕ}
    (a₁ b₁ : Fin n₁ → Bool) (a₂ b₂ : Fin n₂ → Bool) :
    ((bitStringAppendEquiv n₁ n₂).symm (a₁, a₂)) ⬝ᵥ
      ((bitStringAppendEquiv n₁ n₂).symm (b₁, b₂)) =
      (a₁ ⬝ᵥ b₁) + (a₂ ⬝ᵥ b₂) := by
  simp only [dotProduct, bitStringAppendEquiv, Equiv.coe_fn_symm_mk, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

private lemma yCount_pauliAppend {n₁ n₂ : ℕ} (P : PauliLabel n₁) (Q : PauliLabel n₂) :
    (pauliAppend P Q).yCount = P.yCount + Q.yCount := by
  classical
  simp only [PauliLabel.yCount]
  have hcard_eq :
      (Finset.univ.filter fun k : Fin (n₁ + n₂) ↦
        (pauliAppend P Q).x k && (pauliAppend P Q).z k).card =
      ∑ k : Fin (n₁ + n₂), if (pauliAppend P Q).x k && (pauliAppend P Q).z k then 1 else 0 := by
    simp
  have h1 : (Finset.univ.filter fun k : Fin n₁ ↦ P.x k && P.z k).card =
      ∑ k : Fin n₁, if P.x k && P.z k then 1 else 0 := by
    simp
  have h2 : (Finset.univ.filter fun k : Fin n₂ ↦ Q.x k && Q.z k).card =
      ∑ k : Fin n₂, if Q.x k && Q.z k then 1 else 0 := by
    simp
  rw [hcard_eq, h1, h2, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
    simp [pauliAppend, bitStringAppendEquiv]

/-- Reindexing `pauliMatrix (pauliAppend P Q)` yields `pauliMatrix P ⊗ₖ pauliMatrix Q`. -/
theorem reindex_pauliMatrix_pauliAppend {n₁ n₂ : ℕ} (P : PauliLabel n₁) (Q : PauliLabel n₂) :
    Matrix.reindex (bitStringAppendEquiv n₁ n₂) (bitStringAppendEquiv n₁ n₂)
      (pauliMatrix (pauliAppend P Q)) = pauliMatrix P ⊗ₖ pauliMatrix Q := by
  ext ⟨y₁, y₂⟩ ⟨z₁, z₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pauliMatrix, pauliPhase,
    Matrix.smul_apply, kroneckerMap_apply, pauliString_apply, smul_eq_mul, yCount_pauliAppend,
    pow_add]
  have hadd : (bitStringAppendEquiv n₁ n₂).symm (y₁, y₂) + (pauliAppend P Q).x =
      (bitStringAppendEquiv n₁ n₂).symm (y₁ + P.x, y₂ + Q.x) := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
      simp [pauliAppend, bitStringAppendEquiv]
  have heq_iff :
      (bitStringAppendEquiv n₁ n₂).symm (z₁, z₂) =
        (bitStringAppendEquiv n₁ n₂).symm (y₁, y₂) + (pauliAppend P Q).x ↔
      (z₁ = y₁ + P.x ∧ z₂ = y₂ + Q.x) := by
    rw [hadd, (bitStringAppendEquiv n₁ n₂).symm.injective.eq_iff, Prod.mk.injEq]
  have hdot : (pauliAppend P Q).z ⬝ᵥ (bitStringAppendEquiv n₁ n₂).symm (z₁, z₂) =
      (P.z ⬝ᵥ z₁) + (Q.z ⬝ᵥ z₂) :=
    dotProduct_bitStringAppendEquiv P.z z₁ Q.z z₂
  simp only [heq_iff, hdot]
  by_cases h1 : z₁ = y₁ + P.x <;> by_cases h2 : z₂ = y₂ + Q.x
  · simp only [h1, h2, and_self, ↓reduceIte]
    have hxor : signVal (P.z ⬝ᵥ (y₁ + P.x) + Q.z ⬝ᵥ (y₂ + Q.x)) =
        signVal (P.z ⬝ᵥ (y₁ + P.x)) * signVal (Q.z ⬝ᵥ (y₂ + Q.x)) :=
      signVal_xor _ _
    rw [hxor]
    push_cast
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Expectation value of `pauliAppend P Q` on `kroneckerDensity ρ₁ ρ₂` factors as the product of
expectations. -/
theorem trace_kroneckerDensity_mul_pauliAppend {n₁ n₂ : ℕ}
    (ρ₁ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ)
    (ρ₂ : Matrix (Fin n₂ → Bool) (Fin n₂ → Bool) ℂ)
    (P : PauliLabel n₁) (Q : PauliLabel n₂) :
    (kroneckerDensity ρ₁ ρ₂ * pauliMatrix (pauliAppend P Q)).trace =
      (ρ₁ * pauliMatrix P).trace * (ρ₂ * pauliMatrix Q).trace := by
  let e := bitStringAppendEquiv n₁ n₂
  have hre : pauliMatrix (pauliAppend P Q) =
      Matrix.reindex e.symm e.symm (pauliMatrix P ⊗ₖ pauliMatrix Q) := by
    rw [← reindex_pauliMatrix_pauliAppend P Q]
    ext y z
    simp [Matrix.reindex_apply, e]
  rw [kroneckerDensity, hre, reindex_mul_eq, trace_reindex_eq,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Symplectic inner product of `pauliAppend` splits additively. -/
theorem symp_pauliAppend {n₁ n₂ : ℕ} (P₁ Q₁ : PauliLabel n₁) (P₂ Q₂ : PauliLabel n₂) :
    (pauliAppend P₁ P₂).symp (pauliAppend Q₁ Q₂) = P₁.symp Q₁ + P₂.symp Q₂ := by
  simp only [PauliLabel.symp, pauliAppend, dotProduct_bitStringAppendEquiv]
  abel

private lemma dotProduct_bitStringProdEquiv {k n : ℕ}
    (a b : Fin k → Fin n → Bool) :
    ((bitStringProdEquiv k n).symm a) ⬝ᵥ ((bitStringProdEquiv k n).symm b) =
      ∑ j : Fin k, a j ⬝ᵥ b j := by
  simp only [dotProduct, bitStringProdEquiv, Equiv.coe_fn_symm_mk]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Equiv.symm_apply_apply]

/-- Symplectic inner product of two slot-embedded Paulis is `0` on distinct slots and equals
`R₁.symp R₂` on the same slot. -/
theorem symp_pauliEmbedSlot {k n : ℕ} (i j : Fin k) (R₁ R₂ : PauliLabel n) :
    (pauliEmbedSlot k i R₁).symp (pauliEmbedSlot k j R₂) =
      if i = j then R₁.symp R₂ else false := by
  simp only [PauliLabel.symp, pauliEmbedSlot, dotProduct_bitStringProdEquiv]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have h1 : (∑ m : Fin k, (if m = i then R₁.x else 0) ⬝ᵥ (if m = i then R₂.z else 0)) =
        R₁.x ⬝ᵥ R₂.z := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ m : Fin k, (if m = i then R₁.z else 0) ⬝ᵥ (if m = i then R₂.x else 0)) =
        R₁.z ⬝ᵥ R₂.x := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  · rw [ite_eq_right hij]
    have h1 : (∑ m : Fin k, (if m = i then R₁.x else 0) ⬝ᵥ (if m = j then R₂.z else 0)) =
        false := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmi : m = i
      · subst hmi; simp [hij]
      · simp [hmi]
    have h2 : (∑ m : Fin k, (if m = i then R₁.z else 0) ⬝ᵥ (if m = j then R₂.x else 0)) =
        false := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmi : m = i
      · subst hmi; simp [hij]
      · simp [hmi]
    rw [h1, h2]
    rfl

private lemma yCount_pauliEmbedSlot {k n : ℕ} (i : Fin k) (R : PauliLabel n) :
    (pauliEmbedSlot k i R).yCount = R.yCount := by
  classical
  simp only [PauliLabel.yCount]
  have h1 : (Finset.univ.filter fun idx : Fin (k * n) ↦
      (pauliEmbedSlot k i R).x idx && (pauliEmbedSlot k i R).z idx).card =
      ∑ idx : Fin (k * n),
        if (pauliEmbedSlot k i R).x idx && (pauliEmbedSlot k i R).z idx then 1 else 0 := by
    simp
  have h2 : (Finset.univ.filter fun m : Fin n ↦ R.x m && R.z m).card =
      ∑ m : Fin n, if R.x m && R.z m then 1 else 0 := by
    simp
  rw [h1, h2, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [pauliEmbedSlot, bitStringProdEquiv, Equiv.coe_fn_symm_mk,
      Equiv.symm_apply_apply, ↓reduceIte]
  · intro j _ hji
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [pauliEmbedSlot, bitStringProdEquiv, Equiv.coe_fn_symm_mk,
      Equiv.symm_apply_apply, ite_eq_right hji]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Expectation value of `pauliEmbedSlot k i R` on a `k`-fold product state `ρ^{⊗ k}` equals
`tr(ρ R)`. -/
theorem trace_kroneckerPowerDensity_mul_pauliEmbedSlot {k n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (i : Fin k) (R : PauliLabel n) :
    (kroneckerPowerDensity k ρ * pauliMatrix (pauliEmbedSlot k i R)).trace =
      (ρ * pauliMatrix R).trace := by
  let e := bitStringProdEquiv k n
  let M : Matrix (Fin k → Fin n → Bool) (Fin k → Fin n → Bool) ℂ :=
    Matrix.of fun y z ↦ ∏ j : Fin k,
      if j = i then pauliMatrix R (y j) (z j) else (1 : Matrix (Fin n → Bool) _ ℂ) (y j) (z j)
  have hre : pauliMatrix (pauliEmbedSlot k i R) = Matrix.reindex e.symm e.symm M := by
    apply (Matrix.reindex e e).injective
    have hleft : Matrix.reindex e e (Matrix.reindex e.symm e.symm M) = M := by
      ext y z; simp [Matrix.reindex_apply]
    rw [hleft]
    ext y z
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pauliMatrix, pauliPhase,
      Matrix.smul_apply, pauliString_apply, smul_eq_mul, yCount_pauliEmbedSlot, M,
      Matrix.of_apply, Matrix.one_apply]
    have hadd : e.symm y + (pauliEmbedSlot k i R).x =
        e.symm (fun j ↦ y j + if j = i then R.x else 0) := by
      ext idx
      simp only [e, Pi.add_apply, pauliEmbedSlot, bitStringProdEquiv, Equiv.coe_fn_symm_mk]
    have heq_iff :
        e.symm z = e.symm y + (pauliEmbedSlot k i R).x ↔
          ∀ j : Fin k, z j = y j + (if j = i then R.x else 0) := by
      rw [hadd, e.symm.injective.eq_iff, funext_iff]
    have hdot : (pauliEmbedSlot k i R).z ⬝ᵥ e.symm z = R.z ⬝ᵥ z i := by
      simp only [pauliEmbedSlot, e, dotProduct_bitStringProdEquiv]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [heq_iff, hdot]
    by_cases hall : ∀ j : Fin k, z j = y j + (if j = i then R.x else 0)
    · rw [ite_eq_left hall]
      have hprod :
          (∏ j : Fin k,
            if j = i then Complex.I ^ R.yCount *
              (if z j = y j + R.x then (signVal (R.z ⬝ᵥ z j) : ℂ) else 0)
            else if y j = z j then 1 else 0) =
          Complex.I ^ R.yCount * (signVal (R.z ⬝ᵥ z i) : ℂ) := by
        rw [Finset.prod_eq_single i]
        · have hi := hall i
          simp only [↓reduceIte] at hi
          simp [hi]
        · intro j _ hji
          have hj := hall j
          simp only [ite_eq_right hji, add_zero] at hj
          simp [hji, hj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hprod.symm
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      refine (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_).symm
      by_cases hji : j₀ = i
      · subst hji
        simp only [↓reduceIte] at hj₀ ⊢
        simp [hj₀]
      · simp only [ite_eq_right hji, add_zero] at hj₀
        have hne : y j₀ ≠ z j₀ := Ne.symm hj₀
        simp [hji, hne]
  rw [kroneckerPowerDensity, hre, reindex_mul_eq, trace_reindex_eq]
  have hmul_tr :
      (kronPower (Fin k) ρ * M).trace =
        ∏ j : Fin k,
          (ρ * if j = i then pauliMatrix R else (1 : Matrix (Fin n → Bool) _ ℂ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kronPower,
      M, Matrix.of_apply]
    have hpoint (y : Fin k → Fin n → Bool) :
        (∑ z : Fin k → Fin n → Bool,
          (∏ j : Fin k, ρ (y j) (z j)) *
            ∏ j : Fin k, if j = i then pauliMatrix R (z j) (y j)
              else (1 : Matrix (Fin n → Bool) _ ℂ) (z j) (y j)) =
        ∏ j : Fin k, ∑ z : Fin n → Bool,
          ρ (y j) z * (if j = i then pauliMatrix R else 1) z (y j) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> rfl
    simp_rw [hpoint]
    rw [← Fintype.prod_sum
      (fun (j : Fin k) (y : Fin n → Bool) ↦
        ∑ z : Fin n → Bool, ρ y z * (if j = i then pauliMatrix R else 1) z y)]
  rw [hmul_tr, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, hρ.trace_eq_one]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Generic lexicographic product Pauli realization `T [R]`** (Eq. (10) / `eq:lex_operators` of
`arXiv:2608.20113`): given injective Pauli realizations `T` of `G` on `n₁` qubits and `R` of `H`
on `n₂` qubits, constructs an injective Pauli realization of `lexProd G H` on
`n₁ + |V| * n₂` qubits. -/
noncomputable def lexRealization {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {n₁ n₂ : ℕ}
    (T : G ↪g pauliAnticommGraph n₁) (R : H ↪g pauliAnticommGraph n₂) :
    lexProd G H ↪g pauliAnticommGraph (n₁ + Fintype.card V * n₂) where
  toFun p :=
    pauliAppend (T p.1) (pauliEmbedSlot (Fintype.card V) (Fintype.equivFin V p.1) (R p.2))
  inj' := by
    rintro ⟨i, j⟩ ⟨k, l⟩ hEq
    have hx := congrArg (fun L ↦ (bitStringAppendEquiv n₁ (Fintype.card V * n₂)) L.x) hEq
    have hz := congrArg (fun L ↦ (bitStringAppendEquiv n₁ (Fintype.card V * n₂)) L.z) hEq
    simp only [pauliAppend, Equiv.apply_symm_apply, Prod.mk.injEq] at hx hz
    have hT : T i = T k := PauliLabel.ext hx.1 hz.1
    have hik : i = k := T.injective hT
    subst hik
    have hx2 :=
      congrArg (fun f ↦ (bitStringProdEquiv (Fintype.card V) n₂) f (Fintype.equivFin V i)) hx.2
    have hz2 :=
      congrArg (fun f ↦ (bitStringProdEquiv (Fintype.card V) n₂) f (Fintype.equivFin V i)) hz.2
    simp only [pauliEmbedSlot, Equiv.apply_symm_apply, ↓reduceIte] at hx2 hz2
    have hR : R j = R l := PauliLabel.ext hx2 hz2
    exact Prod.ext rfl (R.injective hR)
  map_rel_iff' := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [lexProd_adj]
    change (pauliAppend (T i)
      (pauliEmbedSlot (Fintype.card V) (Fintype.equivFin V i) (R j))).symp
      (pauliAppend (T k)
        (pauliEmbedSlot (Fintype.card V) (Fintype.equivFin V k) (R l))) = true ↔
      G.Adj i k ∨ (i = k ∧ H.Adj j l)
    rw [symp_pauliAppend, symp_pauliEmbedSlot]
    by_cases hik : i = k
    · subst hik
      have hsympT : (T i).symp (T i) = false := PauliLabel.symp_self _
      have hnotG : ¬ G.Adj i i := G.loopless.irrefl i
      simp only [↓reduceIte, hsympT, hnotG, false_or, true_and]
      change (false ^^ (R j).symp (R l)) = true ↔ H.Adj j l
      simp only [Bool.false_xor]
      exact R.map_rel_iff
    · have hene : Fintype.equivFin V i ≠ Fintype.equivFin V k :=
        (Fintype.equivFin V).injective.ne hik
      simp only [ite_eq_right hene, hik, false_and, or_false]
      change ((T i).symp (T k) ^^ false) = true ↔ G.Adj i k
      simp only [Bool.xor_false]
      exact T.map_rel_iff

/-- Exact product expectation formula for `lexRealization`: on `ρ₁ ⊗ ρ₂^{⊗ |V|}`, every
observable `(T [R])_{(i, j)}` has expectation `tr(ρ₁ T_i) * tr(ρ₂ R_j)`. -/
theorem trace_lexRealization {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {n₁ n₂ : ℕ}
    (T : G ↪g pauliAnticommGraph n₁) (R : H ↪g pauliAnticommGraph n₂)
    (ρ₁ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ)
    {ρ₂ : Matrix (Fin n₂ → Bool) (Fin n₂ → Bool) ℂ} (hρ₂ : IsDensityMatrix ρ₂)
    (i : V) (j : W) :
    (kroneckerDensity ρ₁ (kroneckerPowerDensity (Fintype.card V) ρ₂) *
      pauliMatrix (lexRealization T R (i, j))).trace =
      (ρ₁ * pauliMatrix (T i)).trace * (ρ₂ * pauliMatrix (R j)).trace := by
  change (kroneckerDensity ρ₁ (kroneckerPowerDensity (Fintype.card V) ρ₂) *
    pauliMatrix (pauliAppend (T i)
      (pauliEmbedSlot (Fintype.card V) (Fintype.equivFin V i) (R j)))).trace = _
  rw [trace_kroneckerDensity_mul_pauliAppend,
    trace_kroneckerPowerDensity_mul_pauliEmbedSlot hρ₂]

/-- Real expectation value formula for `lexRealization`. -/
theorem pauliExpect_lexRealization {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {n₁ n₂ : ℕ}
    (T : G ↪g pauliAnticommGraph n₁) (R : H ↪g pauliAnticommGraph n₂)
    {ρ₁ : Matrix (Fin n₁ → Bool) (Fin n₁ → Bool) ℂ} (hρ₁ : IsDensityMatrix ρ₁)
    {ρ₂ : Matrix (Fin n₂ → Bool) (Fin n₂ → Bool) ℂ} (hρ₂ : IsDensityMatrix ρ₂)
    (i : V) (j : W) :
    pauliExpect (kroneckerDensity ρ₁ (kroneckerPowerDensity (Fintype.card V) ρ₂))
      (lexRealization T R (i, j)) =
      pauliExpect ρ₁ (T i) * pauliExpect ρ₂ (R j) := by
  have htr := trace_lexRealization T R ρ₁ hρ₂ i j
  have h1 := trace_mul_pauliMatrix_eq_ofReal hρ₁.posSemidef.isHermitian (T i)
  have h2 := trace_mul_pauliMatrix_eq_ofReal hρ₂.posSemidef.isHermitian (R j)
  rw [h1, h2] at htr
  simp only [pauliExpect, htr, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Number of qubits used by the `m`-fold lexicographic power Pauli realization `T^{lex m}` of a
graph on `N` vertices with base realization on `n` qubits. -/
def lexPowQubits (N n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => lexPowQubits N n m + N ^ m * n

/-- Transport isomorphism between `pauliAnticommGraph n` and `pauliAnticommGraph m` along
`h : n = m`. -/
def pauliAnticommGraphCast {n m : ℕ} (h : n = m) :
    pauliAnticommGraph n ≃g pauliAnticommGraph m := by
  subst h
  exact RelIso.refl _

/-- Recursive `m`-fold lexicographic power Pauli realization `T^{lex m}` (`main.tex:475-476`). -/
noncomputable def lexPowRealization {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (T : G ↪g pauliAnticommGraph n) :
    ∀ m : ℕ, lexPow G m ↪g pauliAnticommGraph (lexPowQubits (Fintype.card V) n m)
  | 0 => {
      toFun := fun _ ↦ PauliLabel.id 0
      inj' := fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
      map_rel_iff' := fun {u v} ↦ by
        change (PauliLabel.id 0).symp (PauliLabel.id 0) = true ↔ (lexPow G 0).Adj u v
        simp only [PauliLabel.symp_self, Bool.false_eq_true, false_iff, lexPow_adj, not_exists]
        intro k
        exact Fin.elim0 k
    }
  | m + 1 =>
      have hcard : lexPowQubits (Fintype.card V) n m + Fintype.card (Fin m → V) * n =
          lexPowQubits (Fintype.card V) n (m + 1) := by
        simp [lexPowQubits, Fintype.card_fin]
      ((lexPowSuccIso G m).toEmbedding.trans
        (lexRealization (lexPowRealization T m) T)).trans
        (pauliAnticommGraphCast hcard).toEmbedding

/-- Recursive `m`-fold product state `ρ^{⊗ K_m}` matching `lexPowRealization`
(`eq:amp_state`, `main.tex:525-529`). -/
noncomputable def lexPowState (N : ℕ) {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∀ m : ℕ, Matrix (Fin (lexPowQubits N n m) → Bool) (Fin (lexPowQubits N n m) → Bool) ℂ
  | 0 => (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ)
  | m + 1 => kroneckerDensity (lexPowState N ρ m) (kroneckerPowerDensity (N ^ m) ρ)

/-- `lexPowState` is always a density matrix. -/
theorem isDensityMatrix_lexPowState (N : ℕ) {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ m : ℕ, IsDensityMatrix (lexPowState N ρ m)
  | 0 => by
      refine ⟨Matrix.PosSemidef.one, ?_⟩
      change (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ).trace = 1
      rw [Matrix.trace_one]
      simp
  | m + 1 =>
      isDensityMatrix_kroneckerDensity (isDensityMatrix_lexPowState N hρ m)
        (isDensityMatrix_kroneckerPowerDensity (N ^ m) hρ)

private lemma pauliExpect_lexPow_step {a b c d : ℕ} (hbc : b = c)
    (h : a + b * d = a + c * d)
    (ρ₁ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (ρ₂ : Matrix (Fin d → Bool) (Fin d → Bool) ℂ)
    (P : PauliLabel (a + b * d)) :
    pauliExpect (kroneckerDensity ρ₁ (kroneckerPowerDensity c ρ₂))
      (pauliAnticommGraphCast h P) =
    pauliExpect (kroneckerDensity ρ₁ (kroneckerPowerDensity b ρ₂)) P := by
  subst hbc
  rfl

/-- Product expectation formula for `lexPowRealization` on `lexPowState`:
`tr(ρ_m A_x) = ∏ k, tr(ρ T_{x k})`. -/
theorem pauliExpect_lexPowRealization {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (T : G ↪g pauliAnticommGraph n)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∀ (m : ℕ) (x : Fin m → V),
      pauliExpect (lexPowState (Fintype.card V) ρ m) (lexPowRealization T m x) =
        ∏ k : Fin m, pauliExpect ρ (T (x k))
  | 0, x => by
      change (((1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) *
        pauliMatrix (PauliLabel.id 0)).trace).re = ∏ k : Fin 0, pauliExpect ρ (T (x k))
      rw [Matrix.one_mul, pauliMatrix_id, Matrix.trace_one]
      simp
  | m + 1, x => by
      have hcard_nat : Fintype.card (Fin m → V) = Fintype.card V ^ m := by
        simp [Fintype.card_fin]
      have hcard : lexPowQubits (Fintype.card V) n m + Fintype.card (Fin m → V) * n =
          lexPowQubits (Fintype.card V) n (m + 1) := by
        simp [lexPowQubits, hcard_nat]
      have hstep :
          pauliExpect (lexPowState (Fintype.card V) ρ (m + 1))
            (lexPowRealization T (m + 1) x) =
          pauliExpect (lexPowState (Fintype.card V) ρ m)
            (lexPowRealization T m (Fin.init x)) *
          pauliExpect ρ (T (x (Fin.last m))) := by
        have hstep_raw :=
          pauliExpect_lexRealization (lexPowRealization T m) T
            (isDensityMatrix_lexPowState (Fintype.card V) hρ m) hρ
            (Fin.init x) (x (Fin.last m))
        have hval : lexPowRealization T (m + 1) x =
            pauliAnticommGraphCast hcard
              (lexRealization (lexPowRealization T m) T (Fin.init x, x (Fin.last m))) := by
          simp [lexPowRealization, lexPowSuccIso_apply]
        rw [hval]
        change pauliExpect
            (kroneckerDensity (lexPowState (Fintype.card V) ρ m)
              (kroneckerPowerDensity (Fintype.card V ^ m) ρ))
            (pauliAnticommGraphCast hcard _) = _
        exact (pauliExpect_lexPow_step hcard_nat hcard _ _ _).trans hstep_raw
      rw [hstep, pauliExpect_lexPowRealization T hρ m (Fin.init x), Fin.prod_univ_castSucc]
      rfl

end LexRealization

/-! ### 5. Example `lexicographic_example` (`L_3 [C_3]` on 5 Qubits) -/

section ExampleL3C3

/-- The 3-vertex line graph `L_3` (`0 — 1 — 2`). -/
def lineGraphThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Realization `T = {XI, ZZ, IX}` of `L_3` on 2 qubits (`main.tex:439`). -/
def exampleTLabel : Fin 3 → PauliLabel 2
  | 0 => PauliLabel.ofWord ![.X, .I]
  | 1 => PauliLabel.ofWord ![.Z, .Z]
  | 2 => PauliLabel.ofWord ![.I, .X]

/-- `T = {XI, ZZ, IX}` realizes `L_3` (`main.tex:439`). -/
def exampleTRealization : lineGraphThree ↪g pauliAnticommGraph 2 where
  toFun := exampleTLabel
  inj' := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  map_rel_iff' := fun {i j} ↦ by
    change (exampleTLabel i).symp (exampleTLabel j) = true ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    fin_cases i <;> fin_cases j <;> decide

/-- Realization `R = {X, Y, Z}` of the triangle `K_3` on 1 qubit (`main.tex:441`). -/
def exampleRLabel : Fin 3 → PauliLabel 1
  | 0 => PauliLabel.ofWord ![.X]
  | 1 => PauliLabel.ofWord ![.Y]
  | 2 => PauliLabel.ofWord ![.Z]

/-- `R = {X, Y, Z}` realizes `K_3` (`⊤ : SimpleGraph (Fin 3)`, `main.tex:441`). -/
def exampleRRealization : (⊤ : SimpleGraph (Fin 3)) ↪g pauliAnticommGraph 1 where
  toFun := exampleRLabel
  inj' := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  map_rel_iff' := fun {i j} ↦ by
    change (exampleRLabel i).symp (exampleRLabel j) = true ↔ i ≠ j
    fin_cases i <;> fin_cases j <;> decide

/-- **Example `lexicographic_example` (`main.tex:436-453`)**: `T [R]` realizes `L_3 [C_3]` on
`2 + 3 * 1 = 5` qubits with 9 distinct Pauli strings. -/
noncomputable def exampleL3C3Realization :
    lexProd lineGraphThree (⊤ : SimpleGraph (Fin 3)) ↪g pauliAnticommGraph (2 + 3 * 1) :=
  lexRealization exampleTRealization exampleRRealization

end ExampleL3C3

end Papers.arxiv_2608_20113
