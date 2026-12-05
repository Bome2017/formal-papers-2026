module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Non-Clifford Gate Minimization via Tensor Decomposition

Core algebraic and quantum-circuit definitions for the Lean 4 formalization of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`,
Secs. 2–3, 5, and Appendix A).

## Main definitions

* `Papers.arxiv_2602_15285.boolToZMod2`, `Papers.arxiv_2602_15285.bitVecEquiv`:
  canonical bijections between `Bool`/`Fin n → Bool` and `ZMod 2`/`Fin n → ZMod 2`.
* `Papers.arxiv_2602_15285.phaseUnitary`, `Papers.arxiv_2602_15285.linearBasisUnitary`,
  `Papers.arxiv_2602_15285.cczGate`: diagonal phase operator `U_f`, CNOT linear basis
  operator `U_E`, and the 3-qubit `CCZ` gate in `Cslib.Quantum`.
* `Papers.arxiv_2602_15285.gateSynthPhase`, `Papers.arxiv_2602_15285.weightedPhasePoly`,
  `Papers.arxiv_2602_15285.IsDiagonalCliffordPhase`: gate-synthesis phase functions,
  weighted cubic polynomials modulo 8, and diagonal Clifford phase equivalence.
* `Papers.arxiv_2602_15285.sigTensor`, `Papers.arxiv_2602_15285.HasWaringRank`,
  `Papers.arxiv_2602_15285.waringRank`: symmetric order-3 signature tensors and Waring rank.
* `Papers.arxiv_2602_15285.IsAltTensor`, `Papers.arxiv_2602_15285.altTensor`,
  `Papers.arxiv_2602_15285.wedge2`, `Papers.arxiv_2602_15285.tripleWedge`,
  `Papers.arxiv_2602_15285.sevenSet`, `Papers.arxiv_2602_15285.CPTerm`,
  `Papers.arxiv_2602_15285.CPDecomp`, `Papers.arxiv_2602_15285.HasCPRank`,
  `Papers.arxiv_2602_15285.cpRank`: alternating 3-tensors, wedge products, seven-sets,
  and skew-symmetric CP decompositions over `𝔽₂`.
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Cslib.Quantum Matrix

/-! ### Bit-Vector Conversions and Basic `ZMod 2` Lifts -/

/-- Canonical equivalence between `Bool` and `ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose]
def boolToZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> rfl
  right_inv a := by fin_cases a <;> rfl

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

@[simp]
theorem boolToZMod2_symm_zero : boolToZMod2.symm 0 = false := rfl

@[simp]
theorem boolToZMod2_symm_one : boolToZMod2.symm 1 = true := rfl

/-- Canonical equivalence between `Fin n → Bool` and `Fin n → ZMod 2`. -/
@[expose]
def bitVecEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToZMod2

@[simp]
theorem bitVecEquiv_apply (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    bitVecEquiv n x i = boolToZMod2 (x i) := rfl

@[simp]
theorem bitVecEquiv_symm_apply (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    (bitVecEquiv n).symm x i = boolToZMod2.symm (x i) := rfl

/-- Standard lift `𝔽₂ → ℤ` sending `0 ↦ 0` and `1 ↦ 1`. -/
@[expose]
def zmod2ToInt (a : ZMod 2) : ℤ := (a.val : ℤ)

/-- Standard lift `𝔽₂ → ℤ/8ℤ` sending `0 ↦ 0` and `1 ↦ 1`. -/
@[expose]
def zmod2ToZMod8 (a : ZMod 2) : ZMod 8 := (a.val : ZMod 8)

@[simp]
theorem zmod2ToInt_zero : zmod2ToInt 0 = 0 := rfl

@[simp]
theorem zmod2ToInt_one : zmod2ToInt 1 = 1 := rfl

@[simp]
theorem zmod2ToZMod8_zero : zmod2ToZMod8 0 = 0 := rfl

@[simp]
theorem zmod2ToZMod8_one : zmod2ToZMod8 1 = 1 := rfl

theorem zmod2ToInt_cast_zmod8 (a : ZMod 2) : (zmod2ToInt a : ZMod 8) = zmod2ToZMod8 a := by
  fin_cases a <;> rfl

theorem zmod2ToInt_mul (a b : ZMod 2) :
    zmod2ToInt (a * b) = zmod2ToInt a * zmod2ToInt b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2ToZMod8_mul (a b : ZMod 2) :
    zmod2ToZMod8 (a * b) = zmod2ToZMod8 a * zmod2ToZMod8 b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> rfl

/-! ### Phase Operators, CNOT Basis Changes, and the `CCZ` Gate (`main.tex` §2) -/

/-- Eighth-root-of-unity phase factor `exp(i * (π / 4) * m)` for `m : ZMod 8`. -/
noncomputable def phaseFactor (m : ZMod 8) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (m.val : ℂ))

theorem phaseFactor_zero : phaseFactor 0 = 1 := by
  simp [phaseFactor]

theorem phaseFactor_four : phaseFactor 4 = -1 := by
  rw [phaseFactor]
  have hval : ((4 : ZMod 8).val : ℂ) = 4 := by
    have h4 : (4 : ZMod 8).val = 4 := rfl
    rw [h4]
    norm_num
  rw [hval]
  have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * 4 = Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_pi_mul_I]

theorem star_phaseFactor_mul_self (m : ZMod 8) :
    star (phaseFactor m) * phaseFactor m = 1 := by
  rw [phaseFactor]
  have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (m.val : ℂ) =
      (((Real.pi / 4 : ℝ) * (m.val : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
  simp

theorem phaseFactor_mul_star_self (m : ZMod 8) :
    phaseFactor m * star (phaseFactor m) = 1 := by
  rw [mul_comm, star_phaseFactor_mul_self]

theorem phaseFactor_add (a b : ZMod 8) :
    phaseFactor (a + b) = phaseFactor a * phaseFactor b := by
  rw [phaseFactor, phaseFactor, phaseFactor, ← Complex.exp_add]
  set q : ℕ := (a.val + b.val) / 8
  have hmod : (a + b).val + 8 * q = a.val + b.val := by
    have h1 : (a + b).val = (a.val + b.val) % 8 := ZMod.val_add a b
    rw [h1]
    exact Nat.mod_add_div (a.val + b.val) 8
  have hcast : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - 8 * (q : ℂ) := by
    have h := congrArg (fun k : ℕ ↦ (k : ℂ)) hmod
    push_cast at h
    linear_combination h
  rw [hcast]
  have hq : ((-(q : ℤ) : ℤ) : ℂ) = -(q : ℂ) := by push_cast; rfl
  have hsplit : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) *
      ((a.val : ℂ) + (b.val : ℂ) - 8 * (q : ℂ)) =
      (Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (a.val : ℂ) +
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (b.val : ℂ)) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hq]
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem phaseFactor_sub (a b : ZMod 8) :
    phaseFactor (a - b) = phaseFactor a * star (phaseFactor b) := by
  have h := phaseFactor_add (a - b) b
  rw [sub_add_cancel] at h
  calc
    phaseFactor (a - b) = phaseFactor (a - b) * (phaseFactor b * star (phaseFactor b)) := by
      rw [phaseFactor_mul_star_self, mul_one]
    _ = (phaseFactor (a - b) * phaseFactor b) * star (phaseFactor b) := by ring
    _ = phaseFactor a * star (phaseFactor b) := by rw [← h]

theorem phaseFactor_injective : Function.Injective phaseFactor := by
  intro a b hab
  have hsub : phaseFactor (a - b) = 1 := by
    rw [phaseFactor_sub, hab, phaseFactor_mul_star_self]
  rw [phaseFactor, Complex.exp_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmul : (((a - b).val : ℂ) - 8 * (k : ℂ)) * (Complex.I * (Real.pi : ℂ) / 4) = 0 := by
    have hk' : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((a - b).val : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    push_cast at hk'
    linear_combination hk'
  have hfac : Complex.I * (Real.pi : ℂ) / 4 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero hI hpi) (by norm_num)
  have hval : ((a - b).val : ℂ) = 8 * (k : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hfac)
  have hval_int : ((a - b).val : ℤ) = 8 * k := by
    exact_mod_cast hval
  have hlt : (a - b).val < 8 := ZMod.val_lt (a - b)
  have hval0 : (a - b).val = 0 := by omega
  have hab0 : a - b = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hval0, Nat.cast_zero]
  exact sub_eq_zero.mp hab0

/-- Diagonal phase matrix `U_f |x⟩ = exp(i (π/4) f(x)) |x⟩` (`main.tex` Eq. `eq:phase-op`). -/
noncomputable def phaseMatrix {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ phaseFactor (f (bitVecEquiv n x))

theorem phaseMatrix_mem_unitaryGroup {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) :
    phaseMatrix f ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  simp only [phaseMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      exact phaseFactor_mul_star_self _
    · simp [hxy, Ne.symm hxy]
  · intro z _ hzx
    simp [hzx.symm]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Diagonal phase unitary `U_f ∈ U(2^n)` associated with `f : 𝔽₂ⁿ → ℤ/8ℤ`
(`main.tex` Eq. `eq:phase-op`). -/
noncomputable def phaseUnitary {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨phaseMatrix f, phaseMatrix_mem_unitaryGroup f⟩

theorem phaseUnitary_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) (y x : Fin n → Bool) :
    (phaseUnitary f : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then phaseFactor (f (bitVecEquiv n x)) else 0 := by
  simp only [phaseUnitary, phaseMatrix, Matrix.diagonal_apply]
  by_cases h : y = x <;> simp [h]

theorem phaseUnitary_eval_ket {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) (x : Fin n → Bool) :
    unitaryEquiv (phaseUnitary f) (ket x) = phaseFactor (f (bitVecEquiv n x)) • ket x := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, phaseUnitary_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x <;> simp [h]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem phaseUnitary_add {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 8) :
    phaseUnitary (fun x ↦ f x + g x) = phaseUnitary f * phaseUnitary g := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseUnitary_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x
    · subst h
      simp [phaseFactor_add]
    · simp [h]
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Permutation of computational basis states induced by `E ∈ GL(n, 2)` via `|x⟩ ↦ |Ex⟩`. -/
def linearBasisPerm {n : ℕ} (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    Equiv.Perm (Fin n → Bool) where
  toFun x := (bitVecEquiv n).symm (E.val *ᵥ bitVecEquiv n x)
  invFun x := (bitVecEquiv n).symm ((E⁻¹).val *ᵥ bitVecEquiv n x)
  left_inv x := by
    simp [Matrix.mulVec_mulVec]
  right_inv x := by
    simp [Matrix.mulVec_mulVec]

/-- Pure-CNOT linear basis transformation unitary `U_E |x⟩ = |E x⟩` for `E ∈ GL(n, 2)`
(`main.tex` Eq. `eq:phase-op`). -/
noncomputable def linearBasisUnitary {n : ℕ} (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm (linearBasisPerm E)

theorem linearBasisUnitary_eval_ket {n : ℕ} (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    unitaryEquiv (linearBasisUnitary E) (ket x) = ket (linearBasisPerm E x) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [linearBasisUnitary, Gate.ofPerm_apply, ket_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem linearBasisUnitary_conj_phaseUnitary {n : ℕ}
    (E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (f : (Fin n → ZMod 2) → ZMod 8) :
    linearBasisUnitary E⁻¹ * phaseUnitary f * linearBasisUnitary E =
      phaseUnitary (fun x ↦ f (E.val *ᵥ x)) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, linearBasisUnitary, Gate.ofPerm_apply,
    phaseUnitary_apply, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero]
  rw [Finset.sum_eq_single (linearBasisPerm E x)]
  · rw [Finset.sum_eq_single (linearBasisPerm E x)]
    · have hinv : linearBasisPerm E⁻¹ (linearBasisPerm E x) = x := by
        simp [linearBasisPerm, Matrix.mulVec_mulVec]
      rw [hinv]
      by_cases h : y = x
      · subst h
        simp [linearBasisPerm]
      · simp [h]
    · intro z _ hzx
      simp [hzx]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- The 3-qubit `CCZ` gate `|a, b, c⟩ ↦ (-1)^(a ∧ b ∧ c) |a, b, c⟩` (`main.tex` §2). -/
noncomputable def cczGate : Gate 3 :=
  phaseUnitary fun x ↦ 4 * zmod2ToZMod8 (x 0 * x 1 * x 2)

theorem cczGate_apply (y x : Fin 3 → Bool) :
    (cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then -1 else 1) else 0 := by
  rw [cczGate, phaseUnitary_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true, bitVecEquiv_apply]
    cases hx0 : y 0 <;> cases hx1 : y 1 <;> cases hx2 : y 2 <;>
      simp [phaseFactor_zero, phaseFactor_four]
  · simp [hyx]

/-! ### Gate Synthesis Phase Function, Weighted Polynomials, and Signature Tensors -/

/-- Phase function `f(x) = ∑_q (⨁_i A_{qi} x_i) mod 8` of a gate synthesis matrix `A`
(`main.tex` Eq. `eq:xor-sum`). -/
def gateSynthPhase {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : ZMod 8 :=
  ∑ q : Fin r, zmod2ToZMod8 (∑ i : Fin n, A q i * x i)

/-- Weighted degree-at-most-3 phase polynomial `f₁ + 2 f₂ + 4 f₃` modulo 8
(`main.tex` Eq. `eq:weighted-poly`). -/
def weightedPhasePoly {n : ℕ} (L : Fin n → ZMod 2) (Q : Fin n → Fin n → ZMod 2)
    (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (x : Fin n → ZMod 2) : ZMod 8 :=
  (∑ i : Fin n, zmod2ToZMod8 (L i * x i)) +
  2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then zmod2ToZMod8 (Q i j * x i * x j) else 0) +
  4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then zmod2ToZMod8 (T i j k * x i * x j * x k) else 0)

/-- A phase function `g : 𝔽₂ⁿ → ℤ/8ℤ` belongs to the diagonal Clifford subgroup if it is
generated by global phases, single-qubit `S` gates (`2 x_i`), and two-qubit `CZ` gates
(`4 x_i x_j`). -/
def IsDiagonalCliffordPhase {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 8) : Prop :=
  ∃ (c₀ : ZMod 8) (c₁ : Fin n → ZMod 4) (c₂ : Fin n → Fin n → ZMod 2),
    ∀ x : Fin n → ZMod 2,
      g x = c₀ + (∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (x i)) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0

/-- Two phase functions `f, f' : 𝔽₂ⁿ → ℤ/8ℤ` are diagonal-Clifford-equivalent if their
difference lies in `IsDiagonalCliffordPhase` (equivalently `U_f` and `U_{f'}` differ by a
diagonal Clifford operator). -/
def CliffordPhaseEquiv {n : ℕ} (f f' : (Fin n → ZMod 2) → ZMod 8) : Prop :=
  IsDiagonalCliffordPhase fun x ↦ f x - f' x

/-- Symmetric order-3 signature tensor `S_{ijk} = ∑_q A_{qi} A_{qj} A_{qk}` over `𝔽₂`
(`main.tex` Eq. `eq:signature-tensor`). -/
def sigTensor {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  fun i j k ↦ ∑ q : Fin r, A q i * A q j * A q k

theorem sigTensor_apply {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (i j k : Fin n) :
    sigTensor A i j k = ∑ q : Fin r, A q i * A q j * A q k := by rfl

theorem sigTensor_diag {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (i : Fin n) :
    sigTensor A i i i = ∑ q : Fin r, A q i := by
  simp only [sigTensor, zmod2_mul_self]

theorem sigTensor_pair {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (i j : Fin n) :
    sigTensor A i i j = ∑ q : Fin r, A q i * A q j := by
  simp only [sigTensor, zmod2_mul_self]

theorem sigTensor_swap12 {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (i j k : Fin n) :
    sigTensor A i j k = sigTensor A j i k := by
  simp only [sigTensor]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

theorem sigTensor_swap23 {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (i j k : Fin n) :
    sigTensor A i j k = sigTensor A i k j := by
  simp only [sigTensor]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- `S` admits a Waring decomposition of rank at most `r` (`main.tex` §3). -/
def HasWaringRank {n : ℕ} (r : ℕ) (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : Prop :=
  ∃ A : Matrix (Fin r) (Fin n) (ZMod 2), sigTensor A = S

/-- Minimum Waring rank `r_w(S)` (equivalently minimum `T`-count) of a signature tensor `S`
(`main.tex` §3). -/
noncomputable def waringRank {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : ℕ :=
  sInf { r : ℕ | HasWaringRank r S }

theorem HasWaringRank.mono {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    {r r' : ℕ} (h : HasWaringRank r S) (hrr' : r ≤ r') : HasWaringRank r' S := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨Matrix.of fun q i ↦ if hq : q.val < r then A ⟨q.val, hq⟩ i else 0, ?_⟩
  funext i j k
  simp only [sigTensor, Matrix.of_apply]
  have hterm : ∀ q : Fin r',
      (if hq : q.val < r then A ⟨q.val, hq⟩ i else 0) *
      (if hq : q.val < r then A ⟨q.val, hq⟩ j else 0) *
      (if hq : q.val < r then A ⟨q.val, hq⟩ k else 0) =
      if hq : q.val < r then A ⟨q.val, hq⟩ i * A ⟨q.val, hq⟩ j * A ⟨q.val, hq⟩ k else 0 := by
    intro q
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hrr')))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Fin.castLEEmb, q.isLt]
  · intro q _ hq
    have hge : ¬ q.val < r := by
      intro hlt
      apply hq
      exact Finset.mem_map.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    simp [hge]

theorem waringRank_le_of_hasWaringRank {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    {r : ℕ} (h : HasWaringRank r S) : waringRank S ≤ r :=
  Nat.sInf_le h

/-! ### Alternating 3-Tensors, Wedge Products, Seven-Sets, and CP Rank -/

/-- A 3-tensor `S` over `𝔽₂` is alternating (skew-symmetric with zero diagonal) if it is
invariant under index swaps and vanishes whenever two indices coincide (`main.tex` App. A). -/
structure IsAltTensor {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : Prop where
  /-- Symmetry in the first two indices. -/
  swap12 : ∀ i j k, S i j k = S j i k
  /-- Symmetry in the last two indices. -/
  swap23 : ∀ i j k, S i j k = S i k j
  /-- Vanishing whenever the first two indices coincide. -/
  diag12 : ∀ i j, S i i j = 0

theorem IsAltTensor.swap13 {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) (i j k : Fin n) : S i j k = S k j i := by
  rw [hS.swap12, hS.swap23, hS.swap12]

theorem IsAltTensor.diag23 {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) (i j : Fin n) : S i j j = 0 := by
  rw [hS.swap13, hS.diag12]

theorem IsAltTensor.diag13 {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) (i j : Fin n) : S i j i = 0 := by
  rw [hS.swap23, hS.diag12]

theorem IsAltTensor.diag123 {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (hS : IsAltTensor S) (i : Fin n) : S i i i = 0 :=
  hS.diag12 i i

theorem isAltTensor_zero (n : ℕ) : IsAltTensor (0 : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem IsAltTensor.add {n : ℕ} {S₁ S₂ : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (h₁ : IsAltTensor S₁) (h₂ : IsAltTensor S₂) : IsAltTensor (S₁ + S₂) where
  swap12 i j k := by simp [h₁.swap12, h₂.swap12]
  swap23 i j k := by simp [h₁.swap23, h₂.swap23]
  diag12 i j := by simp [h₁.diag12, h₂.diag12]

/-- Alternating projection `Alt(T)_{ijk} = ∑_{σ ∈ S₃} T_{σ(i,j,k)}` over `𝔽₂`
(`main.tex` App. A). -/
def altTensor {n : ℕ} (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  fun i j k ↦ T i j k + T i k j + T j k i + T j i k + T k i j + T k j i

theorem altTensor_apply {n : ℕ} (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (i j k : Fin n) :
    altTensor T i j k = T i j k + T i k j + T j k i + T j i k + T k i j + T k j i := by rfl

theorem altTensor_isAltTensor {n : ℕ} (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    IsAltTensor (altTensor T) where
  swap12 i j k := by
    simp only [altTensor]
    ring
  swap23 i j k := by
    simp only [altTensor]
    ring
  diag12 i j := by
    simp only [altTensor]
    have h1 : T i i j + T i i j = 0 := zmod2_add_self _
    have h2 : T i j i + T i j i = 0 := zmod2_add_self _
    have h3 : T j i i + T j i i = 0 := zmod2_add_self _
    linear_combination h1 + h2 + h3

theorem altTensor_zero (n : ℕ) :
    altTensor (0 : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) = 0 := by
  funext i j k
  simp [altTensor]

theorem altTensor_add {n : ℕ} (T₁ T₂ : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    altTensor (T₁ + T₂) = altTensor T₁ + altTensor T₂ := by
  funext i j k
  simp only [altTensor, Pi.add_apply]
  ring

theorem altTensor_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (T : ι → Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    altTensor (∑ q ∈ s, T q) = ∑ q ∈ s, altTensor (T q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [altTensor_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, altTensor_add, ih]

/-- Cubic polynomial `f₃(x) = ∑_{i,j,k} T_{ijk} x_i x_j x_k` over `𝔽₂`
(`main.tex` Eq. `eq:cubic-poly`). -/
def cubicPoly {n : ℕ} (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, T i j k * x i * x j * x k

/-- Strictly cubic polynomial `∑_{i < j < k} S_{ijk} x_i x_j x_k` over `𝔽₂`. -/
def strictCubicPoly {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then S i j k * x i * x j * x k else 0

/-- Exterior wedge product `(u ∧ v)_{ij} = u_i v_j + u_j v_i` as an alternating `n × n` matrix
over `𝔽₂` (`main.tex` App. A). -/
def wedge2 {n : ℕ} (u v : Fin n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ u i * v j + u j * v i

theorem wedge2_apply {n : ℕ} (u v : Fin n → ZMod 2) (i j : Fin n) :
    wedge2 u v i j = u i * v j + u j * v i := by rfl

theorem wedge2_self {n : ℕ} (u : Fin n → ZMod 2) : wedge2 u u = 0 := by
  ext i j
  simp only [wedge2_apply, Matrix.zero_apply]
  have h : u i * u j + u j * u i = u i * u j + u i * u j := by ring
  rw [h, zmod2_add_self]

theorem wedge2_comm {n : ℕ} (u v : Fin n → ZMod 2) : wedge2 u v = wedge2 v u := by
  ext i j
  simp only [wedge2_apply]
  ring

theorem wedge2_diag {n : ℕ} (u v : Fin n → ZMod 2) (i : Fin n) : wedge2 u v i i = 0 := by
  simp only [wedge2_apply, zmod2_add_self]

theorem wedge2_add_left {n : ℕ} (u₁ u₂ v : Fin n → ZMod 2) :
    wedge2 (u₁ + u₂) v = wedge2 u₁ v + wedge2 u₂ v := by
  ext i j
  simp only [wedge2_apply, Pi.add_apply, Matrix.add_apply]
  ring

theorem wedge2_add_right {n : ℕ} (u v₁ v₂ : Fin n → ZMod 2) :
    wedge2 u (v₁ + v₂) = wedge2 u v₁ + wedge2 u v₂ := by
  ext i j
  simp only [wedge2_apply, Pi.add_apply, Matrix.add_apply]
  ring

/-- Triple wedge product `(u ∧ v ∧ w)_{ijk} = Alt(u ⊗ v ⊗ w)_{ijk}` over `𝔽₂`
(`main.tex` App. A). -/
def tripleWedge {n : ℕ} (u v w : Fin n → ZMod 2) :
    Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  altTensor fun i j k ↦ u i * v j * w k

theorem tripleWedge_isAltTensor {n : ℕ} (u v w : Fin n → ZMod 2) :
    IsAltTensor (tripleWedge u v w) :=
  altTensor_isAltTensor _

theorem tripleWedge_apply {n : ℕ} (u v w : Fin n → ZMod 2) (i j k : Fin n) :
    tripleWedge u v w i j k =
      u i * v j * w k + u i * v k * w j + u j * v k * w i +
      u j * v i * w k + u k * v i * w j + u k * v j * w i := by rfl

theorem tripleWedge_eq_wedge2 {n : ℕ} (u v w : Fin n → ZMod 2) (i j k : Fin n) :
    tripleWedge u v w i j k =
      wedge2 u v i j * w k + wedge2 u v j k * w i + wedge2 u v k i * w j := by
  simp only [tripleWedge_apply, wedge2_apply]
  ring

theorem tripleWedge_swap12 {n : ℕ} (u v w : Fin n → ZMod 2) :
    tripleWedge u v w = tripleWedge v u w := by
  funext i j k
  simp only [tripleWedge_apply]
  ring

theorem tripleWedge_swap23 {n : ℕ} (u v w : Fin n → ZMod 2) :
    tripleWedge u v w = tripleWedge u w v := by
  funext i j k
  simp only [tripleWedge_apply]
  ring

theorem tripleWedge_swap13 {n : ℕ} (u v w : Fin n → ZMod 2) :
    tripleWedge u v w = tripleWedge w v u := by
  rw [tripleWedge_swap12, tripleWedge_swap23, tripleWedge_swap12]

theorem tripleWedge_add_left {n : ℕ} (u₁ u₂ v w : Fin n → ZMod 2) :
    tripleWedge (u₁ + u₂) v w = tripleWedge u₁ v w + tripleWedge u₂ v w := by
  funext i j k
  simp only [tripleWedge_apply, Pi.add_apply]
  ring

theorem tripleWedge_add_mid {n : ℕ} (u v₁ v₂ w : Fin n → ZMod 2) :
    tripleWedge u (v₁ + v₂) w = tripleWedge u v₁ w + tripleWedge u v₂ w := by
  rw [tripleWedge_swap12, tripleWedge_add_left,
    tripleWedge_swap12 v₁ u w, tripleWedge_swap12 v₂ u w]

theorem tripleWedge_add_right {n : ℕ} (u v w₁ w₂ : Fin n → ZMod 2) :
    tripleWedge u v (w₁ + w₂) = tripleWedge u v w₁ + tripleWedge u v w₂ := by
  rw [tripleWedge_swap13, tripleWedge_add_left,
    tripleWedge_swap13 w₁ v u, tripleWedge_swap13 w₂ v u]

theorem tripleWedge_zero_left {n : ℕ} (v w : Fin n → ZMod 2) :
    tripleWedge (0 : Fin n → ZMod 2) v w = 0 := by
  funext i j k
  simp [tripleWedge_apply]

theorem tripleWedge_self_left {n : ℕ} (u w : Fin n → ZMod 2) :
    tripleWedge u u w = 0 := by
  funext i j k
  simp [tripleWedge_eq_wedge2, wedge2_self]

theorem tripleWedge_self_right {n : ℕ} (u v : Fin n → ZMod 2) :
    tripleWedge u v v = 0 := by
  rw [tripleWedge_swap13, tripleWedge_self_left]

theorem tripleWedge_self_outer {n : ℕ} (u v : Fin n → ZMod 2) :
    tripleWedge u v u = 0 := by
  rw [tripleWedge_swap23, tripleWedge_self_left]

/-- The seven-set `{u, v, w, u+v, u+w, v+w, u+v+w}` of a rank-1 cubic term (`main.tex`
Eq. `seven-set`). -/
def sevenSet {n : ℕ} (u v w : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  {u, v, w, u + v, u + w, v + w, u + v + w}

/-- A single rank-1 term `(u, v, w)` in a CP decomposition over `𝔽₂ⁿ`. -/
@[ext]
structure CPTerm (n : ℕ) where
  /-- First parity vector `u ∈ 𝔽₂ⁿ`. -/
  u : Fin n → ZMod 2
  /-- Second parity vector `v ∈ 𝔽₂ⁿ`. -/
  v : Fin n → ZMod 2
  /-- Third parity vector `w ∈ 𝔽₂ⁿ`. -/
  w : Fin n → ZMod 2

namespace CPTerm

/-- The alternating rank-1 tensor `u ∧ v ∧ w` represented by `t`. -/
def toTripleWedge {n : ℕ} (t : CPTerm n) : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n) :=
  tripleWedge t.u t.v t.w

/-- The seven-set of `t`. -/
def toSevenSet {n : ℕ} (t : CPTerm n) : Finset (Fin n → ZMod 2) :=
  sevenSet t.u t.v t.w

/-- `t` is linearly independent if its three parity vectors are linearly independent over `𝔽₂`. -/
def IsIndep {n : ℕ} (t : CPTerm n) : Prop :=
  LinearIndependent (ZMod 2) ![t.u, t.v, t.w]

/-- The 3-dimensional subspace `⟨u, v, w⟩ ⊆ 𝔽₂ⁿ` spanned by `t`. -/
def subspace {n : ℕ} (t : CPTerm n) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {t.u, t.v, t.w}

end CPTerm

/-- A CP decomposition of an alternating 3-tensor `S` as a finite list of rank-1 terms
`(u_q, v_q, w_q)` whose triple wedges sum to `S` (`main.tex` §3, App. A). -/
@[ext]
structure CPDecomp {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) where
  /-- The rank-1 terms of the decomposition. -/
  terms : List (CPTerm n)
  /-- The sum of the triple wedges of the terms equals `S`. -/
  sum_eq : (terms.map CPTerm.toTripleWedge).sum = S

/-- `S` admits a skew-symmetric CP decomposition of rank at most `r`. -/
def HasCPRank {n : ℕ} (r : ℕ) (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : Prop :=
  ∃ d : CPDecomp S, d.terms.length ≤ r

/-- Minimum skew-symmetric CP rank `r_cp(S)` (equivalently minimum Toffoli/`CCZ` count) of `S`
(`main.tex` §3). -/
noncomputable def cpRank {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) : ℕ :=
  sInf { r : ℕ | HasCPRank r S }

theorem HasCPRank.mono {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    {r r' : ℕ} (h : HasCPRank r S) (hrr' : r ≤ r') : HasCPRank r' S :=
  let ⟨d, hd⟩ := h
  ⟨d, le_trans hd hrr'⟩

theorem cpRank_le_of_hasCPRank {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    {r : ℕ} (h : HasCPRank r S) : cpRank S ≤ r :=
  Nat.sInf_le h

/-- Exact equivalence between `HasCPRank r S` via `CPDecomp` and the existence of a 3-tensor `T`
with `Alt(T) = S` and `Cslib.Tensor.Rank r T` (`main.tex` Eq. `eq:cp-decomp` & App. A). -/
theorem hasCPRank_iff_exists_tensor_rank {n : ℕ} (r : ℕ)
    (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    HasCPRank r S ↔ ∃ T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n),
      altTensor T = S ∧ Tensor.Rank r T := by
  constructor
  · rintro ⟨⟨terms, hsum⟩, hlen⟩
    let α : Matrix (Fin r) (Fin n) (ZMod 2) :=
      Matrix.of fun q i ↦ if hq : q.val < terms.length then (terms[q.val]'hq).u i else 0
    let β : Matrix (Fin r) (Fin n) (ZMod 2) :=
      Matrix.of fun q j ↦ if hq : q.val < terms.length then (terms[q.val]'hq).v j else 0
    let γ : Matrix (Fin n) (Fin r) (ZMod 2) :=
      Matrix.of fun k q ↦ if hq : q.val < terms.length then (terms[q.val]'hq).w k else 0
    refine ⟨Tensor.restrict α β γ (Tensor.unit r), ?_, ⟨α, β, γ, rfl⟩⟩
    have hT : Tensor.restrict α β γ (Tensor.unit r) =
        ∑ q : Fin r, fun i j k ↦ α q i * β q j * γ k q := by
      funext i j k
      rw [Tensor.restrict_unit]
      simp [Finset.sum_apply]
    rw [hT, altTensor_sum, ← hsum]
    have hsum_fin : (∑ q : Fin r, altTensor fun i j k ↦ α q i * β q j * γ k q) =
        ∑ q : Fin terms.length, (terms[q.val]'q.isLt).toTripleWedge := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hlen)))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        funext i j k
        simp [α, β, γ, CPTerm.toTripleWedge, tripleWedge, altTensor, Fin.castLEEmb, q.isLt]
      · intro q _ hq
        have hge : ¬ q.val < terms.length := by
          intro hlt
          apply hq
          exact Finset.mem_map.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
        funext i j k
        simp [α, β, γ, altTensor, hge]
    rw [hsum_fin, ← Fin.sum_univ_getElem (l := terms.map CPTerm.toTripleWedge)]
    symm
    exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun q ↦ by
      simp [List.getElem_map]
  · rintro ⟨T, rfl, α, β, γ, hT⟩
    let terms : List (CPTerm n) :=
      List.ofFn fun q : Fin r ↦ ⟨fun i ↦ α q i, fun j ↦ β q j, fun k ↦ γ k q⟩
    refine ⟨⟨terms, ?_⟩, by simp [terms]⟩
    have hT' : T = ∑ q : Fin r, fun i j k ↦ α q i * β q j * γ k q := by
      rw [← hT]
      funext i j k
      rw [Tensor.restrict_unit]
      simp [Finset.sum_apply]
    rw [hT', altTensor_sum]
    simp [terms, List.map_ofFn, List.sum_ofFn, CPTerm.toTripleWedge, tripleWedge]

/-! ### Semantic Interface Lemmas for Cross-Module Use -/

/-- Evaluation formula for `gateSynthPhase`. -/
theorem gateSynthPhase_apply {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    gateSynthPhase A x = ∑ q : Fin r, zmod2ToZMod8 (∑ i : Fin n, A q i * x i) := by rfl

/-- Evaluation formula for `weightedPhasePoly`. -/
theorem weightedPhasePoly_apply {n : ℕ} (L : Fin n → ZMod 2) (Q : Fin n → Fin n → ZMod 2)
    (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) (x : Fin n → ZMod 2) :
    weightedPhasePoly L Q T x =
      (∑ i : Fin n, zmod2ToZMod8 (L i * x i)) +
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then zmod2ToZMod8 (Q i j * x i * x j) else 0) +
      4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then zmod2ToZMod8 (T i j k * x i * x j * x k) else 0) := by rfl

/-- Characterization of `IsDiagonalCliffordPhase`. -/
theorem isDiagonalCliffordPhase_iff {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 8) :
    IsDiagonalCliffordPhase g ↔
      ∃ (c₀ : ZMod 8) (c₁ : Fin n → ZMod 4) (c₂ : Fin n → Fin n → ZMod 2),
        ∀ x : Fin n → ZMod 2,
          g x = c₀ + (∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (x i)) +
            ∑ i : Fin n, ∑ j : Fin n,
              if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0 := Iff.rfl

/-- Characterization of `CliffordPhaseEquiv`. -/
theorem cliffordPhaseEquiv_iff {n : ℕ} (f f' : (Fin n → ZMod 2) → ZMod 8) :
    CliffordPhaseEquiv f f' ↔ IsDiagonalCliffordPhase fun x ↦ f x - f' x := Iff.rfl

/-- Characterization of `HasWaringRank`. -/
theorem hasWaringRank_iff {n : ℕ} (r : ℕ) (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    HasWaringRank r S ↔ ∃ A : Matrix (Fin r) (Fin n) (ZMod 2), sigTensor A = S := Iff.rfl

/-- Characterization of `HasCPRank`. -/
theorem hasCPRank_iff {n : ℕ} (r : ℕ) (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    HasCPRank r S ↔ ∃ d : CPDecomp S, d.terms.length ≤ r := Iff.rfl

/-- Evaluation formula for `cubicPoly`. -/
theorem cubicPoly_apply {n : ℕ} (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n))
    (x : Fin n → ZMod 2) :
    cubicPoly T x = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, T i j k * x i * x j * x k := by rfl

/-- Evaluation formula for `strictCubicPoly`. -/
theorem strictCubicPoly_apply {n : ℕ} (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n))
    (x : Fin n → ZMod 2) :
    strictCubicPoly S x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then S i j k * x i * x j * x k else 0 := by rfl

/-- Explicit enumeration of `sevenSet`. -/
theorem sevenSet_eq {n : ℕ} (u v w : Fin n → ZMod 2) :
    sevenSet u v w = {u, v, w, u + v, u + w, v + w, u + v + w} := by rfl

/-- Formula for `CPTerm.toTripleWedge`. -/
theorem CPTerm.toTripleWedge_eq {n : ℕ} (t : CPTerm n) :
    t.toTripleWedge = tripleWedge t.u t.v t.w := by rfl

/-- Formula for `CPTerm.toSevenSet`. -/
theorem CPTerm.toSevenSet_eq {n : ℕ} (t : CPTerm n) :
    t.toSevenSet = sevenSet t.u t.v t.w := by rfl

/-- Characterization of `CPTerm.IsIndep`. -/
theorem CPTerm.isIndep_iff {n : ℕ} (t : CPTerm n) :
    t.IsIndep ↔ LinearIndependent (ZMod 2) ![t.u, t.v, t.w] := Iff.rfl

/-- Formula for `CPTerm.subspace`. -/
theorem CPTerm.subspace_eq {n : ℕ} (t : CPTerm n) :
    t.subspace = Submodule.span (ZMod 2) {t.u, t.v, t.w} := by rfl

/-- Whenever `S` admits a finite CP decomposition, `cpRank S` is attained. -/
theorem hasCPRank_cpRank {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (h : ∃ r, HasCPRank r S) : HasCPRank (cpRank S) S :=
  Nat.sInf_mem (s := { r : ℕ | HasCPRank r S }) h

/-- Whenever `S` admits a finite Waring decomposition, `waringRank S` is attained. -/
theorem hasWaringRank_waringRank {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    (h : ∃ r, HasWaringRank r S) : HasWaringRank (waringRank S) S :=
  Nat.sInf_mem (s := { r : ℕ | HasWaringRank r S }) h

/-- `r ≤ cpRank S` whenever no rank `< r` CP decomposition exists. -/
theorem le_cpRank_of_forall_not_hasCPRank {n : ℕ} {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)}
    {r : ℕ} (hne : ∃ m, HasCPRank m S) (h : ∀ m < r, ¬ HasCPRank m S) : r ≤ cpRank S := by
  by_contra hlt
  exact h (cpRank S) (Nat.lt_of_not_ge hlt) (hasCPRank_cpRank hne)

end Papers.arxiv_2602_15285
