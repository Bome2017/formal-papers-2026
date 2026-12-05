module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yan, "Classical Verification of Quantum
   Advantage via Clifford Obfuscation", arXiv:2608.15963, https://arxiv.org/abs/2608.15963.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Clifford Circuit Obfuscation and Verification

This module establishes the shared mathematical definitions and basic API for our formalization of
Bin Yan, *"Classical Verification of Quantum Advantage via Clifford Obfuscation"*
(`arXiv:2608.15963`).

We build directly on canonical upstream carriers:
- `InformationTheory.Coding.QubitHilbert`, `PauliOp`, and `StabilizerCode` from
  `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`;
- `Matrix.unitaryGroup` from Mathlib;
- `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, and `Cslib.Quantum.measureProb` from
  `CslibFrontier.Foundations.Quantum.Measurement`;
- `Cslib.Probability.PMF.entropy` from `CslibFrontier.Probability.Entropy`.

## Main definitions

- `QubitUnitary`, `applyUnitary`, `ketZero`: `n`-qubit unitaries, state action, and `|0⟩^{⊗ n}`.
- `pauliConjugate`, `MapsToPauli`, `IsClifford`, `cliffordSubgroup`: adjoint Pauli action and
  the multi-qubit Clifford group (`main.tex:436-439`).
- `unitaryStabilizerGroup`, `unitaryStabilizerNullity`: the unitary stabilizer group `𝒫_U` and
  nullity `ν(U) = 2n - dim(𝒫_U)` (`main.tex:441-449`).
- `unitaryFidelity`, `hilbertSchmidtLoss`: normalized process fidelity and Hilbert–Schmidt loss
  (`main.tex:135, 179`).
- `normalizedEntropy`: normalized Shannon entropy of a finite distribution (`main.tex:154`).
- `IsMaximalStabilizerCode`, `IsStabilizerState`, `stateSupport`, `supportIndicator`,
  `ssbStatistic`, `ssbCount`: pure stabilizer states, computational-basis supports, and the
  stabilizer-support benchmarking (SSB) statistic (`main.tex:206-232, 306-351`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_15963

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

/-! ### 1. Multi-qubit unitaries and action on `QubitHilbert` -/

/-- An `|ι|`-qubit unitary operator represented as a unitary matrix on `ι → ZMod 2`. -/
abbrev QubitUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Matrix.unitaryGroup (ι → ZMod 2) ℂ

/-- Action of a multi-qubit unitary on `QubitHilbert ι = EuclideanSpace ℂ (ι → ZMod 2)`. -/
def applyUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : QubitUnitary ι) (ψ : QubitHilbert ι) : QubitHilbert ι :=
  Matrix.toEuclideanLin (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) ψ

/-- The all-zero computational basis state `|0⟩^{⊗ |ι|}` in `QubitHilbert ι`. -/
def ketZero (ι : Type*) [Fintype ι] : QubitHilbert ι :=
  Cslib.Quantum.ket (0 : ι → ZMod 2)

section UnitaryAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_mul_conjTranspose (U : QubitUnitary ι) :
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) * (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ = 1 := by
  exact Matrix.mem_unitaryGroup_iff.mp U.2

theorem unitary_conjTranspose_mul (U : QubitUnitary ι) :
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ * (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 := by
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

theorem applyUnitary_ofLp (U : QubitUnitary ι) (ψ : QubitHilbert ι) :
    (applyUnitary U ψ).ofLp = (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *ᵥ ψ.ofLp := by
  rfl

@[simp]
theorem applyUnitary_one (ψ : QubitHilbert ι) : applyUnitary (1 : QubitUnitary ι) ψ = ψ := by
  ext z
  simp [applyUnitary_ofLp]

theorem applyUnitary_mul (U V : QubitUnitary ι) (ψ : QubitHilbert ι) :
    applyUnitary (U * V) ψ = applyUnitary U (applyUnitary V ψ) := by
  ext z
  simp [applyUnitary_ofLp, Matrix.mulVec_mulVec]

theorem applyUnitary_add (U : QubitUnitary ι) (ψ φ : QubitHilbert ι) :
    applyUnitary U (ψ + φ) = applyUnitary U ψ + applyUnitary U φ := by
  exact map_add (Matrix.toEuclideanLin (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) ψ φ

theorem applyUnitary_smul (U : QubitUnitary ι) (c : ℂ) (ψ : QubitHilbert ι) :
    applyUnitary U (c • ψ) = c • applyUnitary U ψ := by
  exact map_smul (Matrix.toEuclideanLin (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) c ψ

theorem applyUnitary_ket_ofLp (U : QubitUnitary ι) (x y : ι → ZMod 2) :
    (applyUnitary U (Cslib.Quantum.ket x)).ofLp y = (U : Matrix _ _ ℂ) y x := by
  simp [applyUnitary_ofLp, Matrix.mulVec, dotProduct]

theorem inner_applyUnitary (U : QubitUnitary ι) (ψ φ : QubitHilbert ι) :
    inner ℂ (applyUnitary U ψ) (applyUnitary U φ) = inner ℂ ψ φ := by
  let M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := U
  have hM : Mᴴ * M = 1 := unitary_conjTranspose_mul U
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    applyUnitary_ofLp, applyUnitary_ofLp]
  change (M *ᵥ φ.ofLp) ⬝ᵥ star (M *ᵥ ψ.ofLp) = φ.ofLp ⬝ᵥ star ψ.ofLp
  rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM,
    Matrix.vecMul_one, dotProduct_comm]

@[simp]
theorem norm_applyUnitary (U : QubitUnitary ι) (ψ : QubitHilbert ι) :
    ‖applyUnitary U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_applyUnitary]

@[simp]
theorem norm_ketZero : ‖ketZero ι‖ = 1 := by
  exact Cslib.Quantum.norm_ket (0 : ι → ZMod 2)

omit [DecidableEq ι] in
theorem ketZero_ofLp (z : ι → ZMod 2) :
    (ketZero ι).ofLp z = if z = 0 then 1 else 0 := by
  exact Cslib.Quantum.ket_apply 0 z

/-- Scaling a unitary matrix by a unit complex scalar preserves unitarity. -/
def smulUnitUnitary (c : ℂ) (hc : ‖c‖ = 1) (U : QubitUnitary ι) : QubitUnitary ι :=
  ⟨c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hc2 : c * star c = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
        Complex.ofReal_one]
    have hU : (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
        star (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    calc (c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) *
          star (c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ))
        = (c • (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) *
            (star c • star (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) := by rw [star_smul]
      _ = (c * star c) • ((U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) *
            star (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)) := by rw [smul_mul_smul_comm]
      _ = 1 := by rw [hc2, hU, one_smul]⟩

@[simp]
theorem coe_smulUnitUnitary (c : ℂ) (hc : ‖c‖ = 1) (U : QubitUnitary ι) :
    (smulUnitUnitary c hc U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = c • (U : Matrix _ _ ℂ) := by
  rfl

/-- Every multi-qubit Pauli operator `P : PauliOp ι` defines a unitary matrix in
`QubitUnitary ι`. -/
def pauliToUnitary (P : PauliOp ι) : QubitUnitary ι :=
  ⟨P.toMatrix, by
    classical
    rw [Matrix.mem_unitaryGroup_iff]
    exact P.toMatrix_mul_conjTranspose⟩

@[simp]
theorem coe_pauliToUnitary (P : PauliOp ι) :
    (pauliToUnitary P : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = P.toMatrix := by
  rfl

theorem pauliToUnitary_mul (P Q : PauliOp ι) :
    pauliToUnitary (P * Q) = pauliToUnitary P * pauliToUnitary Q := by
  classical
  ext u v
  simp [pauliToUnitary]

theorem pauliToUnitary_one : pauliToUnitary (1 : PauliOp ι) = 1 := by
  ext u v
  simp [pauliToUnitary]

end UnitaryAction

/-! ### 2. Adjoint Pauli action, Clifford group, and unitary stabilizer nullity -/

section PauliSymplectic

variable {ι : Type*} [Fintype ι]

/-- Phase-normalized Hermitian Pauli operator `P_v = ofLocalFactors 0 v` for a binary symplectic
vector `v : ι → ZMod 2 × ZMod 2`. -/
def pauliOfSymplectic (v : ι → ZMod 2 × ZMod 2) : PauliOp ι :=
  PauliOp.ofLocalFactors 0 v

theorem pauliOfSymplectic_xVec (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    (pauliOfSymplectic v).xVec q = (v q).1 := by
  rw [pauliOfSymplectic, PauliOp.ofLocalFactors_def]

theorem pauliOfSymplectic_zVec (v : ι → ZMod 2 × ZMod 2) (q : ι) :
    (pauliOfSymplectic v).zVec q = (v q).2 := by
  rw [pauliOfSymplectic, PauliOp.ofLocalFactors_def]

theorem pauliOfSymplectic_phase (v : ι → ZMod 2 × ZMod 2) :
    (pauliOfSymplectic v).phase = ∑ q : ι, (((v q).1 * (v q).2).val : ZMod 4) := by
  rw [pauliOfSymplectic, PauliOp.ofLocalFactors_def, zero_add]

@[simp]
theorem symplecticVec_pauliOfSymplectic (v : ι → ZMod 2 × ZMod 2) :
    (pauliOfSymplectic v).symplecticVec = v := by
  exact PauliOp.symplecticVec_ofLocalFactors 0 v

@[simp]
theorem pauliOfSymplectic_mul_self (v : ι → ZMod 2 × ZMod 2) :
    pauliOfSymplectic v * pauliOfSymplectic v = 1 := by
  exact PauliOp.ofLocalFactors_zero_mul_self v

@[simp]
theorem pauliOfSymplectic_zero : (pauliOfSymplectic (0 : ι → ZMod 2 × ZMod 2)) = 1 := by
  ext q
  · simp [pauliOfSymplectic_phase]
  · simp [pauliOfSymplectic_xVec]
  · simp [pauliOfSymplectic_zVec]

theorem exists_phase_mul_pauliOfSymplectic (P : PauliOp ι) :
    ∃ α : ZMod 4, P = PauliOp.mk α 0 0 * pauliOfSymplectic P.symplecticVec := by
  refine ⟨P.phase - (pauliOfSymplectic P.symplecticVec).phase, ?_⟩
  ext q
  · simp [PauliOp.phase_mul]
  · simp [PauliOp.xVec_mul, pauliOfSymplectic_xVec]
  · simp [PauliOp.zVec_mul, pauliOfSymplectic_zVec]

theorem toMatrix_mk_phase (α : ZMod 4) :
    (PauliOp.mk α 0 0 : PauliOp ι).toMatrix = (Complex.I ^ α.val) • (1 : Matrix _ _ ℂ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

theorem pauliOfSymplectic_mul_eq_phase (u v : ι → ZMod 2 × ZMod 2) :
    ∃ α : ZMod 4,
      (pauliOfSymplectic u * pauliOfSymplectic v).toMatrix =
        (Complex.I ^ α.val) • (pauliOfSymplectic (u + v)).toMatrix := by
  classical
  obtain ⟨α, hα⟩ := exists_phase_mul_pauliOfSymplectic (pauliOfSymplectic u * pauliOfSymplectic v)
  refine ⟨α, ?_⟩
  rw [hα, PauliOp.toMatrix_mul, toMatrix_mk_phase, smul_mul_assoc, Matrix.one_mul,
    PauliOp.symplecticVec_mul, symplecticVec_pauliOfSymplectic, symplecticVec_pauliOfSymplectic]

/-- Uniqueness of the image symplectic vector in `MapsToPauli`: if `c₁ P_{w₁} = c₂ P_{w₂}` with
`c₁, c₂ ≠ 0`, then `w₁ = w₂`. -/
theorem eq_of_smul_pauliOfSymplectic_eq {c₁ c₂ : ℂ} {w₁ w₂ : ι → ZMod 2 × ZMod 2}
    (hc₁ : c₁ ≠ 0)
    (h : c₁ • (pauliOfSymplectic w₁).toMatrix = c₂ • (pauliOfSymplectic w₂).toMatrix) :
    w₁ = w₂ := by
  classical
  have hmul : c₁ • (pauliOfSymplectic w₁ * pauliOfSymplectic w₂).toMatrix =
      c₂ • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
    calc c₁ • (pauliOfSymplectic w₁ * pauliOfSymplectic w₂).toMatrix
        = (c₁ • (pauliOfSymplectic w₁).toMatrix) * (pauliOfSymplectic w₂).toMatrix := by
            rw [PauliOp.toMatrix_mul, smul_mul_assoc]
      _ = (c₂ • (pauliOfSymplectic w₂).toMatrix) * (pauliOfSymplectic w₂).toMatrix := by rw [h]
      _ = c₂ • (1 : Matrix _ _ ℂ) := by
            rw [smul_mul_assoc, ← PauliOp.toMatrix_mul, pauliOfSymplectic_mul_self,
              PauliOp.toMatrix_one]
  have hc₂ : c₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hmul
    have hinv := congrArg (fun M ↦ c₁⁻¹ • M) hmul
    simp only [smul_smul, inv_mul_cancel₀ hc₁, one_smul, smul_zero] at hinv
    have hdet := congrArg (fun M ↦ M * (pauliOfSymplectic w₁ * pauliOfSymplectic w₂).toMatrixᴴ)
      hinv
    simp only [PauliOp.toMatrix_mul_conjTranspose, Matrix.zero_mul] at hdet
    have h00 := congrFun₂ hdet (0 : ι → ZMod 2) (0 : ι → ZMod 2)
    simp at h00
  have htr := congrArg Matrix.trace hmul
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
    PauliOp.trace_toMatrix, Nat.cast_pow, Nat.cast_ofNat] at htr
  have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne0 : c₂ * (2 : ℂ) ^ Fintype.card ι ≠ 0 := mul_ne_zero hc₂ h2ne
  have hxz : (pauliOfSymplectic w₁ * pauliOfSymplectic w₂).xVec = 0 ∧
      (pauliOfSymplectic w₁ * pauliOfSymplectic w₂).zVec = 0 := by
    by_contra hnot
    simp only [hnot, ↓reduceIte, mul_zero] at htr
    exact hne0 htr.symm
  ext q
  · have hx := congrFun hxz.1 q
    simp only [PauliOp.xVec_mul, Pi.add_apply, Pi.zero_apply, pauliOfSymplectic_xVec] at hx
    have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hadd _ _ hx
  · have hz := congrFun hxz.2 q
    simp only [PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply, pauliOfSymplectic_zVec] at hz
    have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hadd _ _ hz

end PauliSymplectic

section PauliClifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adjoint conjugation `U P U†` of a Pauli operator `P` by a unitary `U`. -/
def pauliConjugate (U : QubitUnitary ι) (P : PauliOp ι) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (U : Matrix _ _ ℂ) * P.toMatrix * (U : Matrix _ _ ℂ)ᴴ

theorem pauliConjugate_eq (U : QubitUnitary ι) (P : PauliOp ι) :
    pauliConjugate U P = (U : Matrix _ _ ℂ) * P.toMatrix * (U : Matrix _ _ ℂ)ᴴ := by
  rfl

theorem pauliConjugate_one_left (P : PauliOp ι) :
    pauliConjugate (1 : QubitUnitary ι) P = P.toMatrix := by
  simp [pauliConjugate]

theorem pauliConjugate_one_right (U : QubitUnitary ι) :
    pauliConjugate U 1 = 1 := by
  simp only [pauliConjugate, PauliOp.toMatrix_one, Matrix.mul_one]
  exact unitary_mul_conjTranspose U

theorem pauliConjugate_mul_right (U : QubitUnitary ι) (P Q : PauliOp ι) :
    pauliConjugate U (P * Q) = pauliConjugate U P * pauliConjugate U Q := by
  have hU := unitary_conjTranspose_mul U
  calc pauliConjugate U (P * Q)
      = (U : Matrix _ _ ℂ) * (P.toMatrix * Q.toMatrix) * (U : Matrix _ _ ℂ)ᴴ := by
          simp [pauliConjugate]
    _ = ((U : Matrix _ _ ℂ) * P.toMatrix) *
          (((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * Q.toMatrix * (U : Matrix _ _ ℂ)ᴴ) := by
          rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = pauliConjugate U P * pauliConjugate U Q := by
          simp only [pauliConjugate, Matrix.mul_assoc]

theorem pauliConjugate_mul_left (U V : QubitUnitary ι) (P : PauliOp ι) :
    pauliConjugate (U * V) P =
      (U : Matrix _ _ ℂ) * pauliConjugate V P * (U : Matrix _ _ ℂ)ᴴ := by
  simp only [pauliConjugate, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem pauliConjugate_smulUnit (c : ℂ) (hc : ‖c‖ = 1) (U : QubitUnitary ι) (P : PauliOp ι) :
    pauliConjugate (smulUnitUnitary c hc U) P = pauliConjugate U P := by
  have hc2 : c * star c = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow,
      Complex.ofReal_one]
  simp only [pauliConjugate, coe_smulUnitUnitary, conjTranspose_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_comm (star c) c, hc2, one_smul]

/-- Predicate asserting that conjugation by `U` maps the quotient Pauli element `v ∈ 𝒫̄_n` back
into the quotient Pauli group `𝒫̄_n` (i.e., `U P_v U† = c P_w` for some nonzero scalar `c` and
symplectic vector `w`). -/
def MapsToPauli (U : QubitUnitary ι) (v : ι → ZMod 2 × ZMod 2) : Prop :=
  ∃ (c : ℂ) (w : ι → ZMod 2 × ZMod 2),
    c ≠ 0 ∧ pauliConjugate U (pauliOfSymplectic v) = c • (pauliOfSymplectic w).toMatrix

theorem mapsToPauli_iff (U : QubitUnitary ι) (v : ι → ZMod 2 × ZMod 2) :
    MapsToPauli U v ↔
      ∃ (c : ℂ) (w : ι → ZMod 2 × ZMod 2),
        c ≠ 0 ∧ pauliConjugate U (pauliOfSymplectic v) = c • (pauliOfSymplectic w).toMatrix := by
  rfl

/-- Equivalence between `MapsToPauli U v` and mapping `P_v` to a signed Pauli `± P_w`
(`main.tex:437-444`). -/
theorem mapsToPauli_iff_exists_sign (U : QubitUnitary ι) (v : ι → ZMod 2 × ZMod 2) :
    MapsToPauli U v ↔
      ∃ (s : Bool) (w : ι → ZMod 2 × ZMod 2),
        pauliConjugate U (pauliOfSymplectic v) =
          (if s then (-1 : ℂ) else 1) • (pauliOfSymplectic w).toMatrix := by
  constructor
  · rintro ⟨c, w, _, hcw⟩
    have hsq : (pauliConjugate U (pauliOfSymplectic v)) *
        (pauliConjugate U (pauliOfSymplectic v)) = 1 := by
      rw [← pauliConjugate_mul_right, pauliOfSymplectic_mul_self, pauliConjugate_one_right]
    rw [hcw, smul_mul_smul_comm, ← PauliOp.toMatrix_mul, pauliOfSymplectic_mul_self,
      PauliOp.toMatrix_one] at hsq
    have h0 : c * c = 1 := by
      have h00 := congrFun₂ hsq (0 : ι → ZMod 2) (0 : ι → ZMod 2)
      simpa using h00
    rcases mul_self_eq_one_iff.mp h0 with rfl | rfl
    · exact ⟨false, w, by simpa using hcw⟩
    · exact ⟨true, w, by simpa using hcw⟩
  · rintro ⟨s, w, hsw⟩
    refine ⟨if s then (-1 : ℂ) else 1, w, ?_, hsw⟩
    cases s <;> norm_num

/-- Equivalent characterization of `MapsToPauli U v` in terms of `PauliOp ι`: conjugation sends
`P_v` into the matrix image of `PauliOp ι`. -/
theorem mapsToPauli_iff_exists_pauliOp (U : QubitUnitary ι) (v : ι → ZMod 2 × ZMod 2) :
    MapsToPauli U v ↔ ∃ Q : PauliOp ι, pauliConjugate U (pauliOfSymplectic v) = Q.toMatrix := by
  constructor
  · intro h
    rw [mapsToPauli_iff_exists_sign] at h
    rcases h with ⟨s, w, hsw⟩
    cases s
    · exact ⟨pauliOfSymplectic w, by simpa using hsw⟩
    · refine ⟨PauliOp.negOne * pauliOfSymplectic w, ?_⟩
      simp [PauliOp.toMatrix_mul, hsw]
  · rintro ⟨Q, hQ⟩
    obtain ⟨α, hα⟩ := exists_phase_mul_pauliOfSymplectic Q
    refine ⟨Complex.I ^ α.val, Q.symplecticVec, pow_ne_zero _ Complex.I_ne_zero, ?_⟩
    rw [hQ]
    conv_lhs => rw [hα]
    rw [PauliOp.toMatrix_mul, toMatrix_mk_phase, smul_mul_assoc, Matrix.one_mul]

/-- A unitary `U` is **Clifford** if it normalizes the `n`-qubit Pauli group modulo global phase
(`main.tex:436-439`). -/
def IsClifford (U : QubitUnitary ι) : Prop :=
  ∀ v : ι → ZMod 2 × ZMod 2, MapsToPauli U v

theorem isClifford_iff (U : QubitUnitary ι) :
    IsClifford U ↔ ∀ v : ι → ZMod 2 × ZMod 2, MapsToPauli U v := by
  rfl

theorem isClifford_iff_forall_pauliOp (U : QubitUnitary ι) :
    IsClifford U ↔ ∀ P : PauliOp ι, ∃ Q : PauliOp ι, pauliConjugate U P = Q.toMatrix := by
  constructor
  · intro hU P
    obtain ⟨α, hα⟩ := exists_phase_mul_pauliOfSymplectic P
    obtain ⟨Q, hQ⟩ := (mapsToPauli_iff_exists_pauliOp U P.symplecticVec).mp (hU P.symplecticVec)
    refine ⟨PauliOp.mk α 0 0 * Q, ?_⟩
    rw [hα, PauliOp.toMatrix_mul, pauliConjugate, PauliOp.toMatrix_mul, toMatrix_mk_phase,
      smul_mul_assoc, Matrix.one_mul, mul_smul_comm, smul_mul_assoc, ← pauliConjugate, hQ,
      smul_mul_assoc, Matrix.one_mul]
  · intro hU v
    exact (mapsToPauli_iff_exists_pauliOp U v).mpr (hU (pauliOfSymplectic v))

theorem isClifford_one : IsClifford (1 : QubitUnitary ι) := by
  intro v
  exact ⟨1, v, one_ne_zero, by simp [pauliConjugate_one_left]⟩

theorem isClifford_mul {U V : QubitUnitary ι} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  intro v
  obtain ⟨c₁, w₁, hc₁, h1⟩ := hV v
  obtain ⟨c₂, w₂, hc₂, h2⟩ := hU w₁
  refine ⟨c₁ * c₂, w₂, mul_ne_zero hc₁ hc₂, ?_⟩
  rw [pauliConjugate_mul_left, h1, mul_smul_comm, smul_mul_assoc, ← pauliConjugate, h2, smul_smul]

private lemma conj_cancel_unitary (U : QubitUnitary ι)
    (M : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)ᴴ) *
      (U : Matrix _ _ ℂ) = M := by
  have hU' := unitary_conjTranspose_mul U
  calc (U : Matrix _ _ ℂ)ᴴ * ((U : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ)ᴴ) * (U : Matrix _ _ ℂ)
      = ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) * M *
          ((U : Matrix _ _ ℂ)ᴴ * (U : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hU', Matrix.one_mul, Matrix.mul_one]

theorem isClifford_inv {U : QubitUnitary ι} (hU : IsClifford U) : IsClifford U⁻¹ := by
  let f : (ι → ZMod 2 × ZMod 2) → (ι → ZMod 2 × ZMod 2) := fun v ↦ (hU v).choose_spec.choose
  have hf_spec (v : ι → ZMod 2 × ZMod 2) :
      ∃ c : ℂ, c ≠ 0 ∧
        pauliConjugate U (pauliOfSymplectic v) = c • (pauliOfSymplectic (f v)).toMatrix := by
    refine ⟨(hU v).choose, ?_⟩
    exact (hU v).choose_spec.choose_spec
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ h12
    obtain ⟨c₁, hc₁, h1⟩ := hf_spec v₁
    obtain ⟨c₂, hc₂, h2⟩ := hf_spec v₂
    rw [h12] at h1
    have hconj1 : (pauliOfSymplectic v₁).toMatrix =
        c₁ • ((U : Matrix _ _ ℂ)ᴴ * (pauliOfSymplectic (f v₂)).toMatrix * (U : Matrix _ _ ℂ)) := by
      have := congrArg (fun M ↦ (U : Matrix _ _ ℂ)ᴴ * M * (U : Matrix _ _ ℂ)) h1
      simp only [pauliConjugate, mul_smul_comm, smul_mul_assoc] at this
      rwa [conj_cancel_unitary] at this
    have hconj2 : (pauliOfSymplectic v₂).toMatrix =
        c₂ • ((U : Matrix _ _ ℂ)ᴴ * (pauliOfSymplectic (f v₂)).toMatrix * (U : Matrix _ _ ℂ)) := by
      have := congrArg (fun M ↦ (U : Matrix _ _ ℂ)ᴴ * M * (U : Matrix _ _ ℂ)) h2
      simp only [pauliConjugate, mul_smul_comm, smul_mul_assoc] at this
      rwa [conj_cancel_unitary] at this
    have hrel : c₂ • (pauliOfSymplectic v₁).toMatrix = c₁ • (pauliOfSymplectic v₂).toMatrix := by
      rw [hconj1, hconj2, smul_smul, smul_smul, mul_comm c₂ c₁]
    exact eq_of_smul_pauliOfSymplectic_eq hc₂ hrel
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  intro w
  obtain ⟨v, rfl⟩ := hf_surj w
  obtain ⟨c, hc, hcv⟩ := hf_spec v
  refine ⟨c⁻¹, v, inv_ne_zero hc, ?_⟩
  have hinv_coe : ((U⁻¹ : QubitUnitary ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) =
      (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)ᴴ :=
    Matrix.UnitaryGroup.inv_apply U
  have hstep := congrArg (fun M ↦ c⁻¹ • ((U : Matrix _ _ ℂ)ᴴ * M * (U : Matrix _ _ ℂ))) hcv
  simp only [pauliConjugate, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc,
    one_smul] at hstep
  rw [conj_cancel_unitary] at hstep
  rw [pauliConjugate, hinv_coe, Matrix.conjTranspose_conjTranspose, ← hstep]

theorem isClifford_smulUnit (c : ℂ) (hc : ‖c‖ = 1) {U : QubitUnitary ι} (hU : IsClifford U) :
    IsClifford (smulUnitUnitary c hc U) := by
  intro v
  obtain ⟨d, w, hd, h⟩ := hU v
  exact ⟨d, w, hd, by rw [pauliConjugate_smulUnit]; exact h⟩

theorem isClifford_pauliToUnitary (P : PauliOp ι) : IsClifford (pauliToUnitary P) := by
  rw [isClifford_iff_forall_pauliOp]
  intro Q
  refine ⟨P * Q * P⁻¹, ?_⟩
  have hinv : P.toMatrixᴴ = (P⁻¹).toMatrix := by
    calc P.toMatrixᴴ = P.toMatrixᴴ * (P * P⁻¹).toMatrix := by simp
      _ = (P.toMatrixᴴ * P.toMatrix) * (P⁻¹).toMatrix := by
            rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
      _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]
  simp [pauliConjugate, hinv]

end PauliClifford

/-- The Clifford group on `|ι|` qubits as a subgroup of `QubitUnitary ι`. -/
def cliffordSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (QubitUnitary ι) where
  carrier := { U | IsClifford U }
  mul_mem' hU hV := isClifford_mul hU hV
  one_mem' := isClifford_one
  inv_mem' hU := isClifford_inv hU

section UnitaryStabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp]
theorem mem_cliffordSubgroup_iff {U : QubitUnitary ι} :
    U ∈ cliffordSubgroup ι ↔ IsClifford U := by
  rfl

/-- The **unitary stabilizer group** `𝒫_U = { P ∈ 𝒫̄_n : U P U† ∈ 𝒫̄_n }`
(`main.tex:443`), realized as an `𝔽₂`-subspace of the
`2n`-dimensional binary symplectic space `ι → ZMod 2 × ZMod 2`. -/
def unitaryStabilizerGroup (U : QubitUnitary ι) :
    Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) where
  carrier := { v | MapsToPauli U v }
  zero_mem' := ⟨1, 0, one_ne_zero, by
    simp [pauliConjugate_one_right, pauliOfSymplectic_zero]⟩
  add_mem' := by
    rintro u v ⟨c₁, w₁, hc₁, h1⟩ ⟨c₂, w₂, hc₂, h2⟩
    obtain ⟨α, hα⟩ := pauliOfSymplectic_mul_eq_phase u v
    obtain ⟨β, hβ⟩ := pauliOfSymplectic_mul_eq_phase w₁ w₂
    have hIα : (Complex.I : ℂ) ^ α.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hIβ : (Complex.I : ℂ) ^ β.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    refine ⟨(Complex.I ^ α.val)⁻¹ * (c₁ * c₂) * Complex.I ^ β.val, w₁ + w₂,
      mul_ne_zero (mul_ne_zero (inv_ne_zero hIα) (mul_ne_zero hc₁ hc₂)) hIβ, ?_⟩
    have hmul : pauliConjugate U (pauliOfSymplectic u * pauliOfSymplectic v) =
        (c₁ * c₂ * Complex.I ^ β.val) • (pauliOfSymplectic (w₁ + w₂)).toMatrix := by
      rw [pauliConjugate_mul_right, h1, h2, smul_mul_smul_comm, ← PauliOp.toMatrix_mul, hβ,
        smul_smul]
    have hlhs : pauliConjugate U (pauliOfSymplectic u * pauliOfSymplectic v) =
        (Complex.I ^ α.val) • pauliConjugate U (pauliOfSymplectic (u + v)) := by
      simp only [pauliConjugate, hα, mul_smul_comm, smul_mul_assoc]
    rw [hlhs] at hmul
    have hscaled := congrArg (fun M ↦ (Complex.I ^ α.val)⁻¹ • M) hmul
    simp only [smul_smul, inv_mul_cancel₀ hIα, one_smul] at hscaled
    simpa only [mul_assoc] using hscaled
  smul_mem' a v hv := by
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · rw [zero_smul]
      exact ⟨1, 0, one_ne_zero, by simp [pauliConjugate_one_right, pauliOfSymplectic_zero]⟩
    · rwa [one_smul]

@[simp]
theorem mem_unitaryStabilizerGroup_iff {U : QubitUnitary ι} {v : ι → ZMod 2 × ZMod 2} :
    v ∈ unitaryStabilizerGroup U ↔ MapsToPauli U v := by
  rfl

/-- The **unitary stabilizer nullity** `ν(U) = 2n - dim(𝒫_U)`
(`main.tex:447`). -/
def unitaryStabilizerNullity (U : QubitUnitary ι) : ℕ :=
  2 * Fintype.card ι - Module.finrank (ZMod 2) (unitaryStabilizerGroup U)

theorem unitaryStabilizerNullity_eq (U : QubitUnitary ι) :
    unitaryStabilizerNullity U =
      2 * Fintype.card ι - Module.finrank (ZMod 2) (unitaryStabilizerGroup U) := by
  rfl

end UnitaryStabilizer

/-! ### 3. Unitary fidelity, Hilbert–Schmidt loss, and normalized Shannon entropy -/

section FidelityEntropy

/-- Normalized unitary process fidelity `F(U, V) = |tr(U† V)|² / d²` on a finite-dimensional
Hilbert space of dimension `d = |α|` (`main.tex:179`). -/
def matrixUnitaryFidelity {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) : ℝ :=
  ‖((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace‖ ^ 2 / ((Fintype.card α : ℝ) ^ 2)

theorem matrixUnitaryFidelity_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U V : Matrix.unitaryGroup α ℂ) :
    matrixUnitaryFidelity U V =
      ‖((U : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ)).trace‖ ^ 2 / ((Fintype.card α : ℝ) ^ 2) := by
  rfl

/-- Unitary fidelity between two `n`-qubit unitaries `F(U_C, U_obf) = |tr(U_C† U_obf)|² / 4^n`
(`main.tex:179`). -/
def unitaryFidelity {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : QubitUnitary ι) : ℝ :=
  matrixUnitaryFidelity U V

theorem unitaryFidelity_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : QubitUnitary ι) :
    unitaryFidelity U V = matrixUnitaryFidelity U V := by
  rfl

/-- Normalized Hilbert–Schmidt loss `ℒ(V, U) = 1 - |tr(V† U)|² / dim(ℋ)²`
(`main.tex:135`). -/
def hilbertSchmidtLoss {ι : Type*} [Fintype ι] [DecidableEq ι] (V U : QubitUnitary ι) : ℝ :=
  1 - unitaryFidelity V U

theorem hilbertSchmidtLoss_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (V U : QubitUnitary ι) :
    hilbertSchmidtLoss V U = 1 - unitaryFidelity V U := by
  rfl

/-- Normalized Shannon entropy `E(p) = -(∑_i p_i ln p_i) / H_unif` of a finite probability
distribution `p : PMF α`, where `H_unif = ln |α|` (`main.tex:154`). -/
def normalizedEntropy {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  (∑ i : α, Real.negMulLog (p i).toReal) / Real.log (Fintype.card α)

theorem normalizedEntropy_eq {α : Type*} [Fintype α] (p : PMF α) :
    normalizedEntropy p = (∑ i : α, Real.negMulLog (p i).toReal) / Real.log (Fintype.card α) := by
  rfl

theorem normalizedEntropy_eq_ratio_cslibEntropy {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) :
    normalizedEntropy p =
      Cslib.Probability.PMF.entropy p /
        Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype α) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [normalizedEntropy, Cslib.Probability.PMF.entropy_eq_sum,
    Cslib.Probability.PMF.entropy_uniform, Real.logb, div_div_div_cancel_right₀ hlog2]

end FidelityEntropy

/-! ### 4. Pure stabilizer states, supports, and SSB statistic -/

section StabilizerSSB

variable {ι : Type*} [Fintype ι]

/-- A stabilizer code `C` is **maximal** (determines a pure stabilizer state) iff it has
`0` logical qubits, i.e., `dim_{𝔽₂}(C.symplecticSubspace) = |ι|` (`main.tex:306`). -/
def IsMaximalStabilizerCode [DecidableEq ι] (C : StabilizerCode ι) : Prop :=
  C.numLogicalQubits = 0

theorem isMaximalStabilizerCode_iff_finrank [DecidableEq ι] (C : StabilizerCode ι) :
    IsMaximalStabilizerCode C ↔ Module.finrank (ZMod 2) C.symplecticSubspace = Fintype.card ι := by
  have hle := C.finrank_symplecticSubspace_le_card
  rw [IsMaximalStabilizerCode, C.numLogicalQubits_def]
  omega

/-- A unit vector `ψ ∈ QubitHilbert ι` is a **pure stabilizer state** if it is a simultaneous
`+1`-eigenstate of a maximal stabilizer subgroup (`main.tex:306`). -/
def IsStabilizerState [DecidableEq ι] (ψ : QubitHilbert ι) : Prop :=
  ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode ι, IsMaximalStabilizerCode C ∧ ψ ∈ C.codeSubspace

theorem isStabilizerState_iff [DecidableEq ι] (ψ : QubitHilbert ι) :
    IsStabilizerState ψ ↔
      ‖ψ‖ = 1 ∧ ∃ C : StabilizerCode ι, IsMaximalStabilizerCode C ∧ ψ ∈ C.codeSubspace := by
  rfl

/-- Computational-basis support `{ z ∈ 𝔽₂^ι : ψ(z) ≠ 0 }` of a quantum state `ψ`
(`main.tex:208, 312`). -/
def stateSupport [DecidableEq ι] (ψ : QubitHilbert ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun z ↦ ψ.ofLp z ≠ 0

@[simp]
theorem mem_stateSupport_iff [DecidableEq ι] {ψ : QubitHilbert ι} {z : ι → ZMod 2} :
    z ∈ stateSupport ψ ↔ ψ.ofLp z ≠ 0 := by
  simp [stateSupport]

/-- Computational-basis support indicator `χ_S(z) = 1` if `z ∈ S` and `0` otherwise
(`main.tex:223, 342`). -/
def supportIndicator (S : Finset (ι → ZMod 2)) (z : ι → ZMod 2) : ℝ :=
  if z ∈ S then 1 else 0

theorem supportIndicator_of_mem {S : Finset (ι → ZMod 2)} {z : ι → ZMod 2} (hz : z ∈ S) :
    supportIndicator S z = 1 := by
  simp [supportIndicator, hz]

theorem supportIndicator_of_notMem {S : Finset (ι → ZMod 2)} {z : ι → ZMod 2} (hz : z ∉ S) :
    supportIndicator S z = 0 := by
  simp [supportIndicator, hz]

/-- Number of samples among `N` draws lying in the support `S`: `N · s = ∑_i χ_S(z_i)`
(`main.tex:374`). -/
def ssbCount {N : ℕ} (S : Finset (ι → ZMod 2)) (samples : Fin N → (ι → ZMod 2)) : ℕ :=
  ∑ i : Fin N, if samples i ∈ S then 1 else 0

theorem ssbCount_eq {N : ℕ} (S : Finset (ι → ZMod 2)) (samples : Fin N → (ι → ZMod 2)) :
    ssbCount S samples = ∑ i : Fin N, if samples i ∈ S then 1 else 0 := by
  rfl

/-- The **stabilizer-support benchmarking (SSB) statistic** `s = (1/N) ∑_{i=1}^N χ_S(z_i)`
(`main.tex:231, 350`). -/
def ssbStatistic {N : ℕ} (S : Finset (ι → ZMod 2)) (samples : Fin N → (ι → ZMod 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, supportIndicator S (samples i)

theorem ssbStatistic_eq {N : ℕ} (S : Finset (ι → ZMod 2)) (samples : Fin N → (ι → ZMod 2)) :
    ssbStatistic S samples = (N : ℝ)⁻¹ * ∑ i : Fin N, supportIndicator S (samples i) := by
  rfl

theorem ssbStatistic_eq_count_div {N : ℕ} (S : Finset (ι → ZMod 2))
    (samples : Fin N → (ι → ZMod 2)) :
    ssbStatistic S samples = (ssbCount S samples : ℝ) / N := by
  rw [ssbStatistic, ssbCount, div_eq_inv_mul, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : samples i ∈ S <;> simp [supportIndicator, h]

theorem mul_ssbStatistic_eq_count {N : ℕ} (hN : N ≠ 0) (S : Finset (ι → ZMod 2))
    (samples : Fin N → (ι → ZMod 2)) :
    (N : ℝ) * ssbStatistic S samples = (ssbCount S samples : ℝ) := by
  rw [ssbStatistic_eq_count_div, mul_div_cancel₀]
  exact Nat.cast_ne_zero.mpr hN

end StabilizerSSB

end Papers.arxiv_2608_15963
