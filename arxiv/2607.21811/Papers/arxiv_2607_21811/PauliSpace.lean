module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyoon Ragavan, "Efficient Unclonable
   Encryption from Pauli Eigenstates", arXiv:2607.21811, https://arxiv.org/abs/2607.21811.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.Clifford
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli Symplectic Space and Character Matrix

Formalization of Section 3.1 ("Pauli Symplectic Space") and the single-qubit tensor
factorization of Section 4.1 ("The Pauli Instantiation") of *Efficient Unclonable Encryption
from Pauli Eigenstates* (`arXiv:2607.21811`).

## Main definitions

* `Papers.arxiv_2607_21811.PauliLabel`: the symplectic label space `V_n = F_2^n × F_2^n`
  represented as `(Fin n → Bool) × (Fin n → Bool)`.
* `Papers.arxiv_2607_21811.NonIdPauliLabel`: the key space `Θ_n = V_n \ {(0, 0)}` of size
  `4^n - 1`.
* `Papers.arxiv_2607_21811.pauliSymplecticForm`: the symplectic form
  `[v, w] = ⟪x, z'⟫ + ⟪z, x'⟫ ∈ F_2`.
* `Papers.arxiv_2607_21811.pauliOp`: the phase-free Hermitian `n`-qubit Pauli operator
  `P_{(x, z)} = i^{|x ∧ z|} X^x Z^z`, built on `Cslib.Quantum.pauliString`.
* `Papers.arxiv_2607_21811.symplecticCharMatrix`: the `(4^n - 1) × (4^n - 1)` sign matrix
  `Γ^{Pauli}_{v, w} = (-1)^{[v, w]}`.

## Main results

* `Papers.arxiv_2607_21811.pauliOp_comm` and `Papers.arxiv_2607_21811.trace_pauliOp_mul`:
  Lemma 3.2 (`lem:paulibasic`), `P_v P_w = (-1)^{[v, w]} P_w P_v` and
  `Tr(P_v P_w) = 2^n · 1[v = w]`.
* `Papers.arxiv_2607_21811.norm_symplecticCharMatrix`: Lemma 3.4 (`lem:symplectic-matrix`),
  `‖Γ^{Pauli}‖ = 2^n` for `n ≥ 1`.
* `Papers.arxiv_2607_21811.pauliOp_apply_eq_prod`: tensor-product entry formula expressing
  `P_{(x, z)}` as the `n`-fold tensor product of single-qubit Paulis `I, X, Y, Z`.
-/

public section

namespace Papers.arxiv_2607_21811

open Matrix Cslib.BitString Cslib.Quantum
open scoped ComplexOrder

/-- The `n`-qubit Pauli label space `V_n = F_2^n × F_2^n`, with `Bool` carrying its
`BooleanRing` (`F_2`) structure. -/
abbrev PauliLabel (n : ℕ) : Type := (Fin n → Bool) × (Fin n → Bool)

/-- The non-identity Pauli key space `Θ_n = V_n \ {(0, 0)}`. -/
abbrev NonIdPauliLabel (n : ℕ) : Type := { v : PauliLabel n // v ≠ 0 }

/-- Cardinality of `PauliLabel n` is `4^n`. -/
theorem card_pauliLabel (n : ℕ) : Fintype.card (PauliLabel n) = 4 ^ n := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h : 2 ^ n * 2 ^ n = (2 * 2) ^ n := (mul_pow 2 2 n).symm
  simpa using h

/-- Cardinality of `NonIdPauliLabel n` is `4^n - 1`. -/
theorem card_nonIdPauliLabel (n : ℕ) : Fintype.card (NonIdPauliLabel n) = 4 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, card_pauliLabel]
  have h1 : Fintype.card { v : PauliLabel n // v = 0 } = 1 :=
    Fintype.card_unique
  rw [h1]

/-- `NonIdPauliLabel n` is nonempty whenever `1 ≤ n`. -/
theorem nonempty_nonIdPauliLabel {n : ℕ} (hn : 1 ≤ n) : Nonempty (NonIdPauliLabel n) := by
  refine ⟨⟨(0, Pi.single ⟨0, hn⟩ true), ?_⟩⟩
  intro h
  have := congrArg (fun p : PauliLabel n => p.2 ⟨0, hn⟩) h
  simp at this

/-- The Pauli symplectic form `[v, w] = ⟨x, z'⟩ + ⟨z, x'⟩ ∈ F_2` for
`v = (x, z)` and `w = (x', z')` (Definition 3.1). -/
def pauliSymplecticForm {n : ℕ} (v w : PauliLabel n) : Bool :=
  v.1 ⬝ᵥ w.2 + v.2 ⬝ᵥ w.1

theorem pauliSymplecticForm_apply {n : ℕ} (v w : PauliLabel n) :
    pauliSymplecticForm v w = (v.1 ⬝ᵥ w.2) + (v.2 ⬝ᵥ w.1) := by
  rfl

theorem pauliSymplecticForm_comm {n : ℕ} (v w : PauliLabel n) :
    pauliSymplecticForm v w = pauliSymplecticForm w v := by
  simp only [pauliSymplecticForm, dotProduct_comm, add_comm]

theorem pauliSymplecticForm_self {n : ℕ} (v : PauliLabel n) :
    pauliSymplecticForm v v = false := by
  simp only [pauliSymplecticForm, dotProduct_comm v.2 v.1]
  exact Bool.xor_self _

/-- Number of coordinates where both `x` and `z` are `true`, written `|x ∧ z|`. -/
def overlapWeight {n : ℕ} (x z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => x j && z j).card

/-- Parity relation between `overlapWeight x z` and the `F_2` inner product `x ⬝ᵥ z`. -/
theorem neg_one_pow_overlapWeight {n : ℕ} (x z : Fin n → Bool) :
    ((-1 : ℂ) ^ overlapWeight x z) = (signVal (x ⬝ᵥ z) : ℂ) := by
  have hmod : (∑ j : Fin n, if x j && z j then (1 : ZMod 2) else 0) =
      if x ⬝ᵥ z then 1 else 0 := by
    have hdot : ∀ s : Finset (Fin n),
        (∑ j ∈ s, if x j && z j then (1 : ZMod 2) else 0) =
          if (∑ j ∈ s, x j * z j) then 1 else 0 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        cases hx : x a <;> cases hz : z a <;> cases hs : (∑ j ∈ s, x j * z j) <;> decide
    exact hdot Finset.univ
  have hcast : ((overlapWeight x z : ℕ) : ZMod 2) = if x ⬝ᵥ z then 1 else 0 := by
    rw [overlapWeight, Finset.card_filter, Nat.cast_sum]
    simpa using hmod
  cases h : x ⬝ᵥ z
  · rw [h] at hcast
    simp only [Bool.false_eq_true, ↓reduceIte] at hcast
    have heven : Even (overlapWeight x z) := by
      rw [Nat.even_iff]
      have := (ZMod.natCast_eq_zero_iff (overlapWeight x z) 2).mp hcast
      omega
    rw [heven.neg_one_pow, signVal_false]
    simp
  · rw [h] at hcast
    simp only [↓reduceIte] at hcast
    have hodd : Odd (overlapWeight x z) := by
      rw [Nat.odd_iff]
      have hne : ((overlapWeight x z : ℕ) : ZMod 2) ≠ 0 := by
        rw [hcast]; decide
      have hndiv : ¬ (2 ∣ overlapWeight x z) := by
        rwa [← ZMod.natCast_eq_zero_iff]
      omega
    rw [hodd.neg_one_pow, signVal_true]
    simp

/-- The phase-free Hermitian `n`-qubit Pauli operator `P_{(x, z)} = i^{|x ∧ z|} X^x Z^z`,
built on `Cslib.Quantum.pauliString`. -/
noncomputable def pauliOp {n : ℕ} (v : PauliLabel n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ overlapWeight v.1 v.2) • pauliString v.1 v.2

theorem pauliOp_eq_smul_pauliString {n : ℕ} (v : PauliLabel n) :
    pauliOp v = (Complex.I ^ overlapWeight v.1 v.2) • pauliString v.1 v.2 := by
  rfl

theorem pauliOp_zero (n : ℕ) : pauliOp (0 : PauliLabel n) = 1 := by
  have hw : overlapWeight (0 : Fin n → Bool) 0 = 0 := by
    simp [overlapWeight]
  simp [pauliOp, hw, pauliString, pauliXPow_zero, pauliZPow_zero]

/-- Pure-`Z` Pauli operators satisfy `P_{(0, z)} = Z^z`. -/
theorem pauliOp_zero_left {n : ℕ} (z : Fin n → Bool) : pauliOp (0, z) = pauliZPow z := by
  have hw : overlapWeight (0 : Fin n → Bool) z = 0 := by
    simp [overlapWeight]
  simp [pauliOp, hw, pauliString, pauliXPow_zero]

/-- Every phase-free `n`-qubit Pauli operator is Hermitian. -/
theorem pauliOp_isHermitian {n : ℕ} (v : PauliLabel n) : (pauliOp v).IsHermitian := by
  rw [Matrix.IsHermitian, pauliOp, conjTranspose_smul, pauliString, conjTranspose_mul,
    (pauliXPow_isHermitian v.1).eq, (pauliZPow_isHermitian v.2).eq,
    pauliZPow_mul_pauliXPow, smul_smul, ← neg_one_pow_overlapWeight]
  have hphase : star (Complex.I ^ overlapWeight v.1 v.2) * (-1 : ℂ) ^ overlapWeight v.1 v.2 =
      Complex.I ^ overlapWeight v.1 v.2 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp
  rw [hphase]

/-- Every phase-free `n`-qubit Pauli operator is a reflection: `P_v^2 = 1`. -/
theorem pauliOp_mul_self {n : ℕ} (v : PauliLabel n) : pauliOp v * pauliOp v = 1 := by
  rw [pauliOp, smul_mul_smul_comm, pauliString]
  have hmul : pauliXPow v.1 * pauliZPow v.2 * (pauliXPow v.1 * pauliZPow v.2) =
      (signVal (v.1 ⬝ᵥ v.2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc pauliXPow v.1 * pauliZPow v.2 * (pauliXPow v.1 * pauliZPow v.2)
        = pauliXPow v.1 * (pauliZPow v.2 * pauliXPow v.1) * pauliZPow v.2 := by
          simp only [Matrix.mul_assoc]
      _ = pauliXPow v.1 * ((signVal (v.1 ⬝ᵥ v.2) : ℂ) • (pauliXPow v.1 * pauliZPow v.2)) *
            pauliZPow v.2 := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (v.1 ⬝ᵥ v.2) : ℂ) •
            ((pauliXPow v.1 * pauliXPow v.1) * (pauliZPow v.2 * pauliZPow v.2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (v.1 ⬝ᵥ v.2) : ℂ) • 1 := by
          rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.mul_one]
  rw [hmul, smul_smul, ← neg_one_pow_overlapWeight]
  have hphase : Complex.I ^ overlapWeight v.1 v.2 * Complex.I ^ overlapWeight v.1 v.2 *
      (-1 : ℂ) ^ overlapWeight v.1 v.2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq, ← mul_pow]
    simp
  rw [hphase, one_smul]

/-- Every phase-free `n`-qubit Pauli operator is unitary. -/
theorem pauliOp_mem_unitaryGroup {n : ℕ} (v : PauliLabel n) :
    pauliOp v ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (pauliOp_isHermitian v).mem_unitaryGroup_of_mul_self (pauliOp_mul_self v)

/-- **Lemma 3.2 (`lem:paulibasic`), part 1**: Pauli commutation relation
`P_v P_w = (-1)^{[v, w]} P_w P_v`. -/
theorem pauliOp_comm {n : ℕ} (v w : PauliLabel n) :
    pauliOp v * pauliOp w = ((signVal (pauliSymplecticForm v w) : ℝ) : ℂ) •
      (pauliOp w * pauliOp v) := by
  have hprod : ∀ a b : PauliLabel n,
      pauliOp a * pauliOp b =
        (Complex.I ^ (overlapWeight a.1 a.2 + overlapWeight b.1 b.2) *
          (signVal (b.1 ⬝ᵥ a.2) : ℂ)) • pauliString (a.1 + b.1) (a.2 + b.2) := by
    intro a b
    rw [pauliOp, pauliOp, smul_mul_smul_comm, pauliString, pauliString]
    have hinner : pauliXPow a.1 * pauliZPow a.2 * (pauliXPow b.1 * pauliZPow b.2) =
        (signVal (b.1 ⬝ᵥ a.2) : ℂ) • pauliString (a.1 + b.1) (a.2 + b.2) := by
      calc pauliXPow a.1 * pauliZPow a.2 * (pauliXPow b.1 * pauliZPow b.2)
          = pauliXPow a.1 * (pauliZPow a.2 * pauliXPow b.1) * pauliZPow b.2 := by
            simp only [Matrix.mul_assoc]
        _ = pauliXPow a.1 * ((signVal (b.1 ⬝ᵥ a.2) : ℂ) • (pauliXPow b.1 * pauliZPow a.2)) *
              pauliZPow b.2 := by rw [pauliZPow_mul_pauliXPow]
        _ = (signVal (b.1 ⬝ᵥ a.2) : ℂ) •
              ((pauliXPow a.1 * pauliXPow b.1) * (pauliZPow a.2 * pauliZPow b.2)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (signVal (b.1 ⬝ᵥ a.2) : ℂ) • pauliString (a.1 + b.1) (a.2 + b.2) := by
            rw [pauliXPow_mul, pauliZPow_mul, pauliString]
    rw [hinner, smul_smul, pow_add]
  rw [hprod v w, hprod w v, smul_smul, add_comm w.1 v.1, add_comm w.2 v.2,
    add_comm (overlapWeight w.1 w.2) (overlapWeight v.1 v.2)]
  congr 1
  have hsign : (signVal (pauliSymplecticForm v w) : ℂ) * (signVal (v.1 ⬝ᵥ w.2) : ℂ) =
      (signVal (w.1 ⬝ᵥ v.2) : ℂ) := by
    have h1 : pauliSymplecticForm v w = ((v.1 ⬝ᵥ w.2) ^^ (w.1 ⬝ᵥ v.2)) := by
      rw [pauliSymplecticForm, dotProduct_comm v.2 w.1]
      rfl
    rw [h1, signVal_xor]
    push_cast
    have hsq : ((signVal (v.1 ⬝ᵥ w.2) : ℂ) * (signVal (v.1 ⬝ᵥ w.2) : ℂ)) = 1 := by
      exact_mod_cast signVal_mul_self (v.1 ⬝ᵥ w.2)
    linear_combination (signVal (w.1 ⬝ᵥ v.2) : ℂ) * hsq
  linear_combination Complex.I ^ (overlapWeight v.1 v.2 + overlapWeight w.1 w.2) * hsign.symm

/-- Trace of `pauliString a b` is `2^n` if `(a, b) = (0, 0)` and `0` otherwise. -/
private theorem trace_pauliString {n : ℕ} (a b : Fin n → Bool) :
    (pauliString a b).trace = if a = 0 ∧ b = 0 then (2 ^ n : ℂ) else 0 := by
  rw [Matrix.trace]
  by_cases ha : a = 0
  · subst ha
    have hdiag : ∀ y : Fin n → Bool, Matrix.diag (pauliString 0 b) y = (signVal (b ⬝ᵥ y) : ℂ) := by
      intro y
      simp [Matrix.diag, pauliString_apply]
    simp_rw [hdiag]
    have hsum : (∑ y : Fin n → Bool, (signVal (b ⬝ᵥ y) : ℂ)) =
        ((∑ y : Fin n → Bool, signVal (b ⬝ᵥ y) * signVal ((0 : Fin n → Bool) ⬝ᵥ y) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      have h0 : ((0 : Fin n → Bool) ⬝ᵥ y) = false := by
        simp [dotProduct]; rfl
      rw [h0, signVal_false]
      simp
    rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct]
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]
  · have hzero : ∀ y : Fin n → Bool, pauliString a b y y = 0 := by
      intro y
      simp only [pauliString_apply]
      have hne : y ≠ y + a := by
        intro heq
        apply ha
        have h2 : a = y + (y + a) := (Cslib.BitString.add_cancel_left y a).symm
        rw [← heq, Cslib.BitString.add_self] at h2
        exact h2
      simp [hne]
    simp [Matrix.diag, ha, hzero]

/-- Every non-identity Pauli operator is traceless. -/
theorem trace_pauliOp_of_ne_zero {n : ℕ} {v : PauliLabel n} (hv : v ≠ 0) :
    (pauliOp v).trace = 0 := by
  rw [pauliOp, Matrix.trace_smul, trace_pauliString]
  have hnot : ¬ (v.1 = 0 ∧ v.2 = 0) := by
    rintro ⟨h1, h2⟩
    apply hv
    exact Prod.ext h1 h2
  simp [hnot]

/-- **Lemma 3.2 (`lem:paulibasic`), part 2**: Pauli Hilbert-Schmidt orthogonality
`Tr(P_v P_w) = 2^n · 1[v = w]`. -/
theorem trace_pauliOp_mul {n : ℕ} (v w : PauliLabel n) :
    (pauliOp v * pauliOp w).trace = if v = w then (2 ^ n : ℂ) else 0 := by
  by_cases h : v = w
  · subst h
    rw [pauliOp_mul_self, ite_eq_left_iff.mpr (fun h' => (h' rfl).elim), Matrix.trace_one,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right_iff.mpr (fun h' => (h h').elim), pauliOp, pauliOp, smul_mul_smul_comm,
      pauliString, pauliString]
    have hinner : pauliXPow v.1 * pauliZPow v.2 * (pauliXPow w.1 * pauliZPow w.2) =
        (signVal (w.1 ⬝ᵥ v.2) : ℂ) • pauliString (v.1 + w.1) (v.2 + w.2) := by
      calc pauliXPow v.1 * pauliZPow v.2 * (pauliXPow w.1 * pauliZPow w.2)
          = pauliXPow v.1 * (pauliZPow v.2 * pauliXPow w.1) * pauliZPow w.2 := by
            simp only [Matrix.mul_assoc]
        _ = pauliXPow v.1 * ((signVal (w.1 ⬝ᵥ v.2) : ℂ) • (pauliXPow w.1 * pauliZPow v.2)) *
              pauliZPow w.2 := by rw [pauliZPow_mul_pauliXPow]
        _ = (signVal (w.1 ⬝ᵥ v.2) : ℂ) •
              ((pauliXPow v.1 * pauliXPow w.1) * (pauliZPow v.2 * pauliZPow w.2)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (signVal (w.1 ⬝ᵥ v.2) : ℂ) • pauliString (v.1 + w.1) (v.2 + w.2) := by
            rw [pauliXPow_mul, pauliZPow_mul, pauliString]
    rw [hinner, smul_smul, Matrix.trace_smul, trace_pauliString]
    have hnot : ¬ (v.1 + w.1 = 0 ∧ v.2 + w.2 = 0) := by
      rintro ⟨h1, h2⟩
      apply h
      refine Prod.ext ?_ ?_
      · calc v.1 = v.1 + w.1 + w.1 := (Cslib.BitString.add_cancel_right v.1 w.1).symm
          _ = 0 + w.1 := by rw [h1]
          _ = w.1 := zero_add _
      · calc v.2 = v.2 + w.2 + w.2 := (Cslib.BitString.add_cancel_right v.2 w.2).symm
          _ = 0 + w.2 := by rw [h2]
          _ = w.2 := zero_add _
    simp [hnot]

/-- The symplectic character matrix `Γ^{Pauli} ∈ {-1, 1}^{(4^n-1) × (4^n-1)}`
with entries `Γ^{Pauli}_{v, w} = (-1)^{[v, w]}` (Definition 3.3). -/
def symplecticCharMatrix (n : ℕ) :
    Matrix (NonIdPauliLabel n) (NonIdPauliLabel n) ℂ :=
  Matrix.of fun v w => (signVal (pauliSymplecticForm v.1 w.1) : ℂ)

theorem symplecticCharMatrix_apply {n : ℕ} (v w : NonIdPauliLabel n) :
    symplecticCharMatrix n v w = (signVal (pauliSymplecticForm v.1 w.1) : ℂ) := by
  rfl

theorem symplecticCharMatrix_entry_pm_one {n : ℕ} (v w : NonIdPauliLabel n) :
    symplecticCharMatrix n v w = 1 ∨ symplecticCharMatrix n v w = -1 := by
  simp only [symplecticCharMatrix_apply]
  cases pauliSymplecticForm v.1 w.1 <;> simp [signVal_false, signVal_true]

/-- Real-valued symplectic character matrix `Γ^{Pauli} ∈ {-1, 1}^{(4^n-1) × (4^n-1)}`. -/
def symplecticCharMatrixReal (n : ℕ) :
    Matrix (NonIdPauliLabel n) (NonIdPauliLabel n) ℝ :=
  Matrix.of fun v w => signVal (pauliSymplecticForm v.1 w.1)

theorem symplecticCharMatrix_eq_map_real (n : ℕ) :
    symplecticCharMatrix n = (symplecticCharMatrixReal n).map Complex.ofReal := by
  ext v w
  rfl

/-- Column-swapped matrix `Γ'_{v, w} = (-1)^{⟪v, w⟫}` obtained by swapping the `(x, z)` halves
of the column index. -/
private def swappedCharMatrix (n : ℕ) :
    Matrix (NonIdPauliLabel n) (NonIdPauliLabel n) ℂ :=
  Matrix.of fun v w => (signVal (v.1.1 ⬝ᵥ w.1.1 + v.1.2 ⬝ᵥ w.1.2) : ℂ)

private def swapLabel {n : ℕ} : NonIdPauliLabel n ≃ NonIdPauliLabel n where
  toFun v := ⟨(v.1.2, v.1.1), fun h => v.2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  invFun v := ⟨(v.1.2, v.1.1), fun h => v.2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl

private theorem swappedCharMatrix_isHermitian (n : ℕ) :
    (swappedCharMatrix n).IsHermitian := by
  ext v w
  simp [swappedCharMatrix, conjTranspose_apply, dotProduct_comm]

/-- Key quadratic identity `(Γ')^2 = 4^n I - 1 1^⊤` (Section 3.1 proof of Lemma 3.4). -/
private theorem swappedCharMatrix_sq_apply (n : ℕ) (v w : NonIdPauliLabel n) :
    (swappedCharMatrix n * swappedCharMatrix n) v w =
      (if v = w then (4 ^ n : ℂ) else 0) - 1 := by
  rw [Matrix.mul_apply]
  have hpair : ∀ u : PauliLabel n,
      (signVal (v.1.1 ⬝ᵥ u.1 + v.1.2 ⬝ᵥ u.2) : ℂ) *
        (signVal (u.1 ⬝ᵥ w.1.1 + u.2 ⬝ᵥ w.1.2) : ℂ) =
      ((signVal (v.1.1 ⬝ᵥ u.1) * signVal (w.1.1 ⬝ᵥ u.1) : ℝ) : ℂ) *
        ((signVal (v.1.2 ⬝ᵥ u.2) * signVal (w.1.2 ⬝ᵥ u.2) : ℝ) : ℂ) := by
    intro u
    rw [Bool.add_eq_xor, Bool.add_eq_xor, signVal_xor, signVal_xor]
    rw [dotProduct_comm u.1 w.1.1, dotProduct_comm u.2 w.1.2]
    push_cast
    ring
  have hsum_all : (∑ u : PauliLabel n,
      (signVal (v.1.1 ⬝ᵥ u.1 + v.1.2 ⬝ᵥ u.2) : ℂ) *
        (signVal (u.1 ⬝ᵥ w.1.1 + u.2 ⬝ᵥ w.1.2) : ℂ)) =
      if v = w then (4 ^ n : ℂ) else 0 := by
    simp_rw [hpair]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hx : (∑ x : Fin n → Bool,
        ((signVal (v.1.1 ⬝ᵥ x) * signVal (w.1.1 ⬝ᵥ x) : ℝ) : ℂ)) =
        if v.1.1 = w.1.1 then (2 ^ n : ℂ) else 0 := by
      have := sum_signVal_dotProduct_mul_signVal_dotProduct v.1.1 w.1.1
      rw [Fintype.card_fin] at this
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) this
      push_cast at hcast
      by_cases h1 : v.1.1 = w.1.1 <;> simp_all
    have hz : (∑ z : Fin n → Bool,
        ((signVal (v.1.2 ⬝ᵥ z) * signVal (w.1.2 ⬝ᵥ z) : ℝ) : ℂ)) =
        if v.1.2 = w.1.2 then (2 ^ n : ℂ) else 0 := by
      have := sum_signVal_dotProduct_mul_signVal_dotProduct v.1.2 w.1.2
      rw [Fintype.card_fin] at this
      have hcast := congrArg (Complex.ofReal : ℝ → ℂ) this
      push_cast at hcast
      by_cases h2 : v.1.2 = w.1.2 <;> simp_all
    rw [hx, hz]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte]
      have h4 : (2 : ℂ) ^ n * (2 : ℂ) ^ n = (4 : ℂ) ^ n := by
        rw [← mul_pow]; norm_num
      exact h4
    · rw [ite_eq_right_iff.mpr (fun h' => (hvw h').elim)]
      by_cases h1 : v.1.1 = w.1.1
      · have h2 : v.1.2 ≠ w.1.2 := fun h2 => hvw (Subtype.ext (Prod.ext h1 h2))
        simp [h1, h2]
      · simp [h1]
  have hsplit : (∑ u : NonIdPauliLabel n,
      swappedCharMatrix n v u * swappedCharMatrix n u w) + 1 =
      ∑ u : PauliLabel n,
        (signVal (v.1.1 ⬝ᵥ u.1 + v.1.2 ⬝ᵥ u.2) : ℂ) *
          (signVal (u.1 ⬝ᵥ w.1.1 + u.2 ⬝ᵥ w.1.2) : ℂ) := by
    have h0 : (signVal (v.1.1 ⬝ᵥ (0 : PauliLabel n).1 + v.1.2 ⬝ᵥ (0 : PauliLabel n).2) : ℂ) *
        (signVal ((0 : PauliLabel n).1 ⬝ᵥ w.1.1 + (0 : PauliLabel n).2 ⬝ᵥ w.1.2) : ℂ) = 1 := by
      have hb1 : v.1.1 ⬝ᵥ (0 : Fin n → Bool) + v.1.2 ⬝ᵥ (0 : Fin n → Bool) = false := by
        simp [dotProduct]; rfl
      have hb2 : (0 : Fin n → Bool) ⬝ᵥ w.1.1 + (0 : Fin n → Bool) ⬝ᵥ w.1.2 = false := by
        simp [dotProduct]; rfl
      change (signVal (v.1.1 ⬝ᵥ (0 : Fin n → Bool) + v.1.2 ⬝ᵥ (0 : Fin n → Bool)) : ℂ) *
          (signVal ((0 : Fin n → Bool) ⬝ᵥ w.1.1 + (0 : Fin n → Bool) ⬝ᵥ w.1.2) : ℂ) = 1
      rw [hb1, hb2, signVal_false]
      norm_num
    rw [← h0, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : PauliLabel n))]
    congr 1
    refine Finset.sum_nbij (fun u : NonIdPauliLabel n => u.1)
      (fun u _ => Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_all] at hsplit
  linear_combination hsplit

/-- Norm identity `‖Γ' x‖^2 = 4^n ‖x‖^2 - |∑_u x_u|^2` for all `x ∈ ℂ^{Θ_n}`. -/
private theorem norm_swappedCharMatrix_mulVec_sq (n : ℕ)
    (x : EuclideanSpace ℂ (NonIdPauliLabel n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖ ^ 2 =
      (4 ^ n : ℝ) * ‖x‖ ^ 2 - ‖∑ u : NonIdPauliLabel n, x.ofLp u‖ ^ 2 := by
  have hinner : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (swappedCharMatrix n * swappedCharMatrix n) x) =
      (((‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖ ^ 2 : ℝ) : ℂ)) := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n * swappedCharMatrix n) x =
        ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x) := by
      have hadj : ContinuousLinearMap.adjoint
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) := by
        change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)) = _
        rw [← map_star, show star (swappedCharMatrix n) = swappedCharMatrix n from
          (swappedCharMatrix_isHermitian n).eq]
      rw [hadj, map_mul, mul_apply_eq_comp]
    rw [h1, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp
  have hcomp : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (swappedCharMatrix n * swappedCharMatrix n) x) =
      (((4 ^ n : ℝ) * ‖x‖ ^ 2 - ‖∑ u : NonIdPauliLabel n, x.ofLp u‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, mulVec, Pi.star_apply]
    have hstep : ∀ v : NonIdPauliLabel n,
        ∑ w : NonIdPauliLabel n,
          (swappedCharMatrix n * swappedCharMatrix n) v w * x.ofLp w =
        (4 ^ n : ℂ) * x.ofLp v - ∑ w : NonIdPauliLabel n, x.ofLp w := by
      intro v
      simp_rw [swappedCharMatrix_sq_apply, sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hmul_sub : (∑ v : NonIdPauliLabel n,
        (∑ w : NonIdPauliLabel n,
          (swappedCharMatrix n * swappedCharMatrix n) v w * x.ofLp w) * star (x.ofLp v)) =
        (∑ v : NonIdPauliLabel n, star (x.ofLp v) * ((4 ^ n : ℂ) * x.ofLp v)) -
        (∑ v : NonIdPauliLabel n, star (x.ofLp v) * ∑ w : NonIdPauliLabel n, x.ofLp w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hstep v]
      ring
    rw [hmul_sub]
    have hfirst : (∑ v : NonIdPauliLabel n, star (x.ofLp v) * ((4 ^ n : ℂ) * x.ofLp v)) =
        (4 ^ n : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Complex.star_def, show (‖x.ofLp v‖ : ℂ) ^ 2 = starRingEnd ℂ (x.ofLp v) * x.ofLp v by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast]
      ring
    have hsecond : (∑ v : NonIdPauliLabel n, star (x.ofLp v) * ∑ w : NonIdPauliLabel n, x.ofLp w) =
        ((‖∑ u : NonIdPauliLabel n, x.ofLp u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_mul, ← star_sum, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hfirst, hsecond]
    push_cast
    rfl
  exact Complex.ofReal_injective (hinner.symm.trans hcomp)

/-- Column permutation preserves the `L²` operator norm: `‖Γ^{Pauli}‖ = ‖Γ'‖`. -/
private theorem norm_symplecticCharMatrix_eq_swapped (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)‖ := by
  have hrel : ∀ x : EuclideanSpace ℂ (NonIdPauliLabel n),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n) x =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)
          (WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))) := by
    intro x
    ext v
    simp only [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct]
    refine Fintype.sum_equiv swapLabel _ _ fun w => ?_
    simp [symplecticCharMatrix, swappedCharMatrix, pauliSymplecticForm, swapLabel]
  have hnorm_swap : ∀ x : EuclideanSpace ℂ (NonIdPauliLabel n),
      ‖WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))‖ = ‖x‖ := by
    intro x
    have hsq : ‖WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv swapLabel _ _ (fun _ => rfl)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))), norm_nonneg x]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [hrel x]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)
            (WithLp.toLp 2 (fun u => x.ofLp (swapLabel u)))‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)‖ *
            ‖WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)‖ * ‖x‖ := by rw [hnorm_swap]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    let y : EuclideanSpace ℂ (NonIdPauliLabel n) := WithLp.toLp 2 (fun u => x.ofLp (swapLabel u))
    have hy : WithLp.toLp 2 (fun u => y.ofLp (swapLabel u)) = x := by
      ext u
      change x.ofLp (swapLabel (swapLabel u)) = x.ofLp u
      have hss : swapLabel (swapLabel u) = u := swapLabel.left_inv u
      rw [hss]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n) y‖ := by rw [hrel y, hy]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ * ‖x‖ := by
          rw [hnorm_swap]

/-- Upper bound part of **Lemma 3.4 (`lem:symplectic-matrix`)**: `‖Γ^{Pauli}‖ ≤ 2^n` for all `n`. -/
theorem norm_symplecticCharMatrix_le (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ ≤ (2 : ℝ) ^ n := by
  rw [norm_symplecticCharMatrix_eq_swapped]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖ ^ 2 ≤
      ((2 : ℝ) ^ n * ‖x‖) ^ 2 := by
    rw [norm_swappedCharMatrix_mulVec_sq]
    have h4 : ((2 : ℝ) ^ n * ‖x‖) ^ 2 = (4 : ℝ) ^ n * ‖x‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4]
    nlinarith [sq_nonneg ‖∑ u : NonIdPauliLabel n, x.ofLp u‖]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x),
    mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity) (norm_nonneg x)]

/-- **Lemma 3.4 (`lem:symplectic-matrix`)**: for every `n ≥ 1`, `‖Γ^{Pauli}‖ = 2^n`. -/
theorem norm_symplecticCharMatrix {n : ℕ} (hn : 1 ≤ n) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (symplecticCharMatrix n)‖ = (2 : ℝ) ^ n := by
  apply le_antisymm (norm_symplecticCharMatrix_le n)
  rw [norm_symplecticCharMatrix_eq_swapped]
  let i0 : Fin n := ⟨0, hn⟩
  let u₁ : NonIdPauliLabel n := ⟨(Pi.single i0 true, 0), by
    intro h
    have := congrArg (fun p : PauliLabel n => p.1 i0) h
    simp at this⟩
  let u₂ : NonIdPauliLabel n := ⟨(0, Pi.single i0 true), by
    intro h
    have := congrArg (fun p : PauliLabel n => p.2 i0) h
    simp at this⟩
  have hne : u₁ ≠ u₂ := by
    intro h
    have := congrArg (fun u : NonIdPauliLabel n => u.1.1 i0) h
    simp [u₁, u₂] at this
  let x : EuclideanSpace ℂ (NonIdPauliLabel n) :=
    WithLp.toLp 2 (fun u => if u = u₁ then (1 : ℂ) else if u = u₂ then (-1 : ℂ) else 0)
  have hsum : ∑ u : NonIdPauliLabel n, x.ofLp u = 0 := by
    have hsplit : ∀ u : NonIdPauliLabel n,
        x.ofLp u = (if u = u₁ then (1 : ℂ) else 0) + (if u = u₂ then (-1 : ℂ) else 0) := by
      intro u
      by_cases h1 : u = u₁
      · subst h1; simp [x, hne]
      · by_cases h2 : u = u₂
        · subst h2; simp [x, hne.symm]
        · simp [x, h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ u : NonIdPauliLabel n,
        ‖x.ofLp u‖ ^ 2 = (if u = u₁ then (1 : ℝ) else 0) + (if u = u₂ then (1 : ℝ) else 0) := by
      intro u
      by_cases h1 : u = u₁
      · subst h1; simp [x, hne]
      · by_cases h2 : u = u₂
        · subst h2; simp [x, hne.symm]
        · simp [x, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    norm_num
  have hx_pos : 0 < ‖x‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖x‖ = 0 := le_antisymm hle (norm_nonneg x)
    rw [h0] at hx_norm_sq
    norm_num at hx_norm_sq
  have hImg_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖ ^ 2 =
      ((2 : ℝ) ^ n * ‖x‖) ^ 2 := by
    rw [norm_swappedCharMatrix_mulVec_sq, hsum, norm_zero, zero_pow two_ne_zero, sub_zero,
      mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hImg : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x‖ = (2 : ℝ) ^ n * ‖x‖ := by
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n) x),
      mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity) (norm_nonneg x)]
  have hle := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (swappedCharMatrix n)) x
  rw [hImg] at hle
  exact le_of_mul_le_mul_right hle hx_pos

/-! ### Single-qubit Pauli decomposition (Section 4.1) -/

/-- Single-qubit phase-free Hermitian Pauli operator indexed by `(x, z) : Bool × Bool`:
`(false, false) ↦ I`, `(true, false) ↦ X`, `(false, true) ↦ Z`, `(true, true) ↦ Y`. -/
noncomputable def singleQubitPauli (x z : Bool) : Matrix Bool Bool ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliX
  | false, true => pauliZ
  | true, true => pauliY

@[simp] theorem singleQubitPauli_false_false : singleQubitPauli false false = 1 := by rfl
@[simp] theorem singleQubitPauli_true_false : singleQubitPauli true false = pauliX := by rfl
@[simp] theorem singleQubitPauli_false_true : singleQubitPauli false true = pauliZ := by rfl
@[simp] theorem singleQubitPauli_true_true : singleQubitPauli true true = pauliY := by rfl

theorem singleQubitPauli_isHermitian (x z : Bool) : (singleQubitPauli x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZ_isHermitian
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian

theorem singleQubitPauli_mul_self (x z : Bool) :
    singleQubitPauli x z * singleQubitPauli x z = 1 := by
  cases x <;> cases z
  · exact Matrix.mul_one 1
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact pauliY_mul_self

/-- Entrywise formula for `singleQubitPauli x z` matching `i^{x ∧ z} δ_{c, b + x} (-1)^{z · c}`. -/
private theorem singleQubitPauli_apply_eq (x z b c : Bool) :
    singleQubitPauli x z b c =
      (if x && z then Complex.I else 1) *
        (if c = b + x then (signVal (z * c) : ℂ) else 0) := by
  cases x <;> cases z <;> cases b <;> cases c <;>
    simp [singleQubitPauli, pauliX_apply, pauliZ_apply, pauliY_apply,
      Bool.add_eq_xor, Bool.mul_eq_and, signVal]

/-- Entrywise tensor-product factorization of the `n`-qubit Pauli operator `P_{(x, z)}`:
`(P_{(x, z)})_{y, y'} = ∏_j (P^{(1)}_{(x_j, z_j)})_{y_j, y'_j}`. -/
theorem pauliOp_apply_eq_prod {n : ℕ} (v : PauliLabel n) (y y' : Fin n → Bool) :
    pauliOp v y y' = ∏ j : Fin n, singleQubitPauli (v.1 j) (v.2 j) (y j) (y' j) := by
  simp_rw [singleQubitPauli_apply_eq, Finset.prod_mul_distrib]
  have hphase : (∏ j : Fin n, if v.1 j && v.2 j then Complex.I else 1) =
      Complex.I ^ overlapWeight v.1 v.2 := by
    rw [overlapWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hphase, pauliOp, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  congr 1
  by_cases hy : y' = y + v.1
  · rw [ite_eq_left_iff.mpr (fun h => (h hy).elim)]
    have hcoord : ∀ j : Fin n, y' j = y j + v.1 j := fun j => congrFun hy j
    have hprod_eq : (∏ j : Fin n, if y' j = y j + v.1 j then (signVal (v.2 j * y' j) : ℂ) else 0) =
        ∏ j : Fin n, (signVal (v.2 j * y' j) : ℂ) :=
      Finset.prod_congr rfl fun j _ => by simp [hcoord j]
    rw [hprod_eq]
    have hdot : ∀ s : Finset (Fin n),
        (signVal (∑ j ∈ s, v.2 j * y' j) : ℂ) = ∏ j ∈ s, (signVal (v.2 j * y' j) : ℂ) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        change (signVal false : ℂ) = 1
        simp [signVal_false]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Bool.add_eq_xor, signVal_xor]
        push_cast
        rw [ih]
    simpa [dotProduct] using hdot Finset.univ
  · rw [ite_eq_right_iff.mpr (fun h => (hy h).elim)]
    have hex : ∃ j : Fin n, y' j ≠ y j + v.1 j := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hex with ⟨j, hj⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end Papers.arxiv_2607_21811
