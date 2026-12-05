module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Kliuchnikov, Jendrik Brachter, Marcus
   P. da Silva, "Direct U(2) approximation via repeat-until-success circuits", arXiv:2604.20033,
   https://arxiv.org/abs/2604.20033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_20033/README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_20033.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common Gates, Pauli Correspondence, Isometries, and Repeat-Until-Success Circuits

Formalizes Sections 2.1–2.5 of Kliuchnikov, Brachter, and da Silva,
*Direct U(2) approximation via repeat-until-success circuits* (`arXiv:2604.20033`):

## Main results

* Unitarity, orthogonality, and Clifford group properties for the common gates and controlled
  unitaries (`controlledUnitary_mem_unitaryGroup`, `cliffordGroup`, `gateCNOT_isClifford`,
  `gateCZ_isClifford`, `gateG_isClifford`), plus ring-membership verifications for Table 2.1.
* Section 2.2 identities (`pauliVecToMatrix_mul_conjTranspose`, `matInner_pauliVecToMatrix`,
  `det_pauliVecToMatrix`, `matFrobNorm_pauliVecToMatrix`, `pauliVecEquivSU2`), together with the
  exact range characterization `mem_range_pauliVecToMatrix_iff` and counterexamples
  `pauliZ_not_mem_range_pauliVecToMatrix` and `diag_one_two_not_mem_range_pauliVecToMatrix` to
  the informal prose claim in `main.tex` line 273.
* Section 2.3 matrix isometry characterizations (`isMatrixIsometry_iff_columns_orthonormal`,
  `isMatrixIsometry_iff_toEuclideanLin_isometry`, `isMatrixIsometry_submatrix_cols_of_unitary`).
* Section 2.4 repeat-until-success circuit semantics (`rusBlockIsometry_isMatrixIsometry_iff`,
  `rus_condState`, `rus_outcome_prob`, `rus_postMeasure_state`, `rus_postMeasure_density`,
  `rus_recovery_restores_density`, `rus_multiround_failure_prob_tendsto_zero`).
-/

public section

namespace Papers.arxiv_2604_20033

open Matrix Complex Cslib.Quantum
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Section 2.1: Bridges to Cslib.Quantum, unitarity, orthogonality, and Clifford group -/

/-- Canonical equivalence `Fin 2 ≃ Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- `pauliX` agrees with `Cslib.Quantum.pauliX` under `finTwoEquivBool`. -/
theorem pauliX_eq_cslib_submatrix :
    pauliX = Cslib.Quantum.pauliX.submatrix finTwoEquivBool finTwoEquivBool := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX_apply, Cslib.Quantum.pauliX_apply, finTwoEquivBool]

/-- `pauliZ` agrees with `Cslib.Quantum.pauliZ` under `finTwoEquivBool`. -/
theorem pauliZ_eq_cslib_submatrix :
    pauliZ = Cslib.Quantum.pauliZ.submatrix finTwoEquivBool finTwoEquivBool := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ_apply, Cslib.Quantum.pauliZ_apply, finTwoEquivBool]

/-- Each single-qubit Pauli matrix is Hermitian. -/
theorem pauliByIndex_isHermitian (k : Fin 4) : (pauliByIndex k).IsHermitian := by
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, pauliByIndex_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI_apply]
  · simp only [Fin.mk_one, Fin.isValue, pauliByIndex_one, pauliX_eq]
    exact TauCeti.isHermitian_pauli ![1, 0, 0]
  · simp only [Fin.reduceFinMk, pauliByIndex_two, pauliY_eq]
    exact TauCeti.isHermitian_pauli ![0, 1, 0]
  · simp only [Fin.reduceFinMk, pauliByIndex_three, pauliZ_eq]
    exact TauCeti.isHermitian_pauli ![0, 0, 1]

/-- Each single-qubit Pauli matrix squares to `1`. -/
theorem pauliByIndex_mul_self (k : Fin 4) : pauliByIndex k * pauliByIndex k = 1 := by
  fin_cases k
  · simp [pauliI_eq]
  · simp [pauliX_eq, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliY_eq, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliZ_eq, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]

/-- Each single-qubit Pauli matrix is unitary. -/
theorem pauliByIndex_mem_unitaryGroup (k : Fin 4) :
    pauliByIndex k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (pauliByIndex_isHermitian k).eq, pauliByIndex_mul_self]

/-- The `S` gate is unitary. -/
theorem gateS_mem_unitaryGroup : gateS ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, gateS_apply]

/-- Every `zeta m` lies on the unit circle (`‖zeta m‖ = 1`). -/
theorem norm_zeta (m : ℕ) : ‖zeta m‖ = 1 := by
  rw [zeta_eq_exp]
  have h : Complex.I * (2 * ↑Real.pi / (m : ℂ)) =
      ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Every `zeta m` satisfies `zeta m * star (zeta m) = 1`. -/
theorem zeta_mul_conj_zeta (m : ℕ) : zeta m * star (zeta m) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta]
  simp

/-- The `T` gate is unitary. -/
theorem gateT_mem_unitaryGroup : gateT ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hz := zeta_mul_conj_zeta 8
  rw [Complex.star_def] at hz
  rcases fin_two_cases i with rfl | rfl <;>
    rcases fin_two_cases j with rfl | rfl <;>
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, gateT_apply, hz]

/-- The `√T` gate is unitary. -/
theorem gateSqrtT_mem_unitaryGroup : gateSqrtT ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hz := zeta_mul_conj_zeta 16
  rw [Complex.star_def] at hz
  rcases fin_two_cases i with rfl | rfl <;>
    rcases fin_two_cases j with rfl | rfl <;>
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, gateSqrtT_apply, hz]

/-- `gateSy` belongs to `SO(2)`. -/
theorem gateSy_mem_specialOrthogonalGroup :
    gateSy ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateSy_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, zero_ne_one]
      have h := Real.cos_sq_add_sin_sq (Real.pi / 4); nlinarith
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateSy_apply, Fin.sum_univ_two,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateSy_apply, Fin.sum_univ_two,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateSy_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h := Real.sin_sq_add_cos_sq (Real.pi / 4); nlinarith
  · rw [Matrix.det_fin_two]
    simp only [gateSy_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have h := Real.cos_sq_add_sin_sq (Real.pi / 4)
    nlinarith

/-- `gateTy` belongs to `SO(2)`. -/
theorem gateTy_mem_specialOrthogonalGroup :
    gateTy ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateTy_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, zero_ne_one]
      have h := Real.cos_sq_add_sin_sq (Real.pi / 8); nlinarith
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateTy_apply, Fin.sum_univ_two,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateTy_apply, Fin.sum_univ_two,
        Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateTy_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, one_ne_zero]
      have h := Real.sin_sq_add_cos_sq (Real.pi / 8); nlinarith
  · rw [Matrix.det_fin_two]
    simp only [gateTy_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    have h := Real.cos_sq_add_sin_sq (Real.pi / 8)
    nlinarith

/-- The Hadamard matrix `gateH` belongs to `O(2)`. -/
theorem gateH_mem_orthogonalGroup : gateH ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ext i j
  rcases fin_two_cases i with rfl | rfl <;>
    rcases fin_two_cases j with rfl | rfl
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateH_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, mul_one]
    linarith
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateH_apply, Fin.sum_univ_two,
      Matrix.one_apply, Fin.isValue, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
      mul_one, mul_neg]
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateH_apply, Fin.sum_univ_two,
      Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_neg]
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, gateH_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Fin.isValue, zero_ne_one, and_self, and_false, ↓reduceIte,
      mul_one, mul_neg, neg_mul, neg_neg]
    linarith

/-- Any real orthogonal matrix embeds as a complex unitary matrix. -/
theorem map_ofReal_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ Matrix.orthogonalGroup n ℝ) :
    A.map Complex.ofReal ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hA
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hij := congrFun₂ hA i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
  have hijC := congrArg Complex.ofReal hij
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using hijC

/-- `gateHC`, `gateSyC`, `gateTyC`, and `gateG` are single-qubit unitary matrices. -/
theorem gateHC_mem_unitaryGroup : gateHC ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [gateHC_eq]
  exact map_ofReal_mem_unitaryGroup gateH_mem_orthogonalGroup

/-- Complexified `S_y` is unitary. -/
theorem gateSyC_mem_unitaryGroup : gateSyC ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [gateSyC_eq]
  exact map_ofReal_mem_unitaryGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp gateSy_mem_specialOrthogonalGroup).1

/-- Complexified `T_y` is unitary. -/
theorem gateTyC_mem_unitaryGroup : gateTyC ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [gateTyC_eq]
  exact map_ofReal_mem_unitaryGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp gateTy_mem_specialOrthogonalGroup).1

/-- The Gaussian-dyadic phased Hadamard gate `gateG` is unitary. -/
theorem gateG_mem_unitaryGroup : gateG ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hnorm : (1 + Complex.I)⁻¹ * star (1 + Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, ← mul_inv]
    congr 1
    linear_combination -Complex.I_sq
  ext i j
  rcases fin_two_cases i with rfl | rfl <;>
    rcases fin_two_cases j with rfl | rfl
  · simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      gateG_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Fin.isValue, zero_ne_one, false_and,
      ↓reduceIte, mul_one]
    linear_combination 2 * hnorm
  · simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      gateG_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, zero_ne_one, and_self,
      and_false, false_and, ↓reduceIte, mul_one, mul_neg, star_neg]
    ring
  · simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      gateG_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, mul_one, mul_neg]
    ring
  · simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      gateG_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Fin.isValue, zero_ne_one, and_self,
      and_false, ↓reduceIte, mul_one, mul_neg, star_neg, neg_mul, neg_neg]
    linear_combination 2 * hnorm

/-- `controlledUnitary U` is unitary whenever `U` is unitary (`main.tex` line 266). -/
theorem controlledUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    controlledUnitary U ∈ Matrix.unitaryGroup (Fin 2 × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rcases fin_two_cases a with rfl | rfl <;>
    rcases fin_two_cases c with rfl | rfl
  · rw [Fin.sum_univ_two]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, controlledUnitary_apply,
      Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, false_and, zero_mul,
      Finset.sum_const_zero, add_zero, Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single b]
    · by_cases hbd : b = d
      · subst hbd; simp
      · simp [hbd, Ne.symm hbd]
    · intro x _ hxb; simp [Ne.symm hxb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [Fin.sum_univ_two]
    simp [controlledUnitary_apply]
  · rw [Fin.sum_univ_two]
    simp [controlledUnitary_apply]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, controlledUnitary_apply,
      Fin.isValue, one_ne_zero, zero_ne_one, and_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, and_self, Prod.mk.injEq, true_and]
    have hbd := congrFun₂ hU b d
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hbd

/-- `controlledN U` is unitary whenever `U` is an `n`-qubit unitary. -/
theorem controlledN_mem_unitaryGroup {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    controlledN U ∈ Matrix.unitaryGroup (Fin (n + 1) → Fin 2) ℂ := by
  rw [controlledN_eq]
  have h := (reindexUnitary (qubitSplitEquiv n) ⟨controlledUnitary U,
    controlledUnitary_mem_unitaryGroup hU⟩).2
  have heq : (reindexUnitary (qubitSplitEquiv n) ⟨controlledUnitary U,
      controlledUnitary_mem_unitaryGroup hU⟩ : Matrix _ _ ℂ) =
      (controlledUnitary U).submatrix (qubitSplitEquiv n) (qubitSplitEquiv n) := by
    ext x y; exact reindexUnitary_apply _ _ x y
  rwa [heq] at h

/-- Lifting a single-qubit unitary to `Fin 1 → Fin 2` preserves unitarity. -/
theorem toOneQubit_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    toOneQubit U ∈ Matrix.unitaryGroup (Fin 1 → Fin 2) ℂ := by
  rw [toOneQubit_eq]
  have h := (reindexUnitary oneQubitEquiv ⟨U, hU⟩).2
  have heq : (reindexUnitary oneQubitEquiv ⟨U, hU⟩ : Matrix _ _ ℂ) =
      U.submatrix oneQubitEquiv oneQubitEquiv := by
    ext x y; exact reindexUnitary_apply _ _ x y
  rwa [heq] at h

/-- All controlled gates listed in Section 2.1 (`CT`, `CH`, `CT_y`, `CS_y`, `CZ`, `CNOT`, `CCS_y`,
`CCS`, `CCZ`) are unitary. -/
theorem gateCT_mem_unitaryGroup : gateCT ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCT_eq]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup gateT_mem_unitaryGroup)

/-- Controlled-`H` is unitary. -/
theorem gateCH_mem_unitaryGroup : gateCH ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCH_eq]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup gateHC_mem_unitaryGroup)

/-- Controlled-`T_y` is unitary. -/
theorem gateCTy_mem_unitaryGroup : gateCTy ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCTy_eq]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup gateTyC_mem_unitaryGroup)

/-- Controlled-`S_y` is unitary. -/
theorem gateCSy_mem_unitaryGroup : gateCSy ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCSy_eq]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup gateSyC_mem_unitaryGroup)

/-- Controlled-`Z` is unitary. -/
theorem gateCZ_mem_unitaryGroup : gateCZ ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCZ_eq, ← pauliByIndex_three]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup (pauliByIndex_mem_unitaryGroup 3))

/-- `CNOT` is unitary. -/
theorem gateCNOT_mem_unitaryGroup : gateCNOT ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [gateCNOT_eq, ← pauliByIndex_one]
  exact controlledN_mem_unitaryGroup (toOneQubit_mem_unitaryGroup (pauliByIndex_mem_unitaryGroup 1))

/-- `CCS_y` is unitary. -/
theorem gateCCSy_mem_unitaryGroup : gateCCSy ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ := by
  rw [gateCCSy_eq]
  exact controlledN_mem_unitaryGroup gateCSy_mem_unitaryGroup

/-- `CCS` is unitary. -/
theorem gateCCS_mem_unitaryGroup : gateCCS ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ := by
  rw [gateCCS_eq]
  exact controlledN_mem_unitaryGroup gateCS_mem_unitaryGroup

/-- `CCZ` is unitary. -/
theorem gateCCZ_mem_unitaryGroup : gateCCZ ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ := by
  rw [gateCCZ_eq]
  exact controlledN_mem_unitaryGroup gateCZ_mem_unitaryGroup

/-! ### Clifford group closure and generator verifications -/

/-- The identity matrix is Clifford. -/
theorem isClifford_one (n : ℕ) : IsClifford n (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  rw [isClifford_iff]
  refine ⟨one_mem _, fun p ↦ ⟨true, p, by simp⟩⟩

/-- Product of two Clifford unitaries is Clifford. -/
theorem isClifford_mul {n : ℕ} {A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hA : IsClifford n A) (hB : IsClifford n B) : IsClifford n (A * B) := by
  rw [isClifford_iff]
  refine ⟨mul_mem hA.mem_unitaryGroup hB.mem_unitaryGroup, fun p ↦ ?_⟩
  obtain ⟨s₁, q₁, hq₁⟩ := hB.conj_pauli p
  obtain ⟨s₂, q₂, hq₂⟩ := hA.conj_pauli q₁
  refine ⟨!(s₁ != s₂), q₂, ?_⟩
  have hconj : (A * B) * nQubitPauli n p * (A * B)ᴴ =
      A * (B * nQubitPauli n p * Bᴴ) * Aᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, hq₁, Matrix.mul_smul, Matrix.smul_mul, hq₂, smul_smul]
  cases s₁ <;> cases s₂ <;> simp

/-- The inverse (conjugate transpose) of a Clifford unitary is Clifford. -/
theorem isClifford_conjTranspose {n : ℕ} {C : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hC : IsClifford n C) : IsClifford n Cᴴ := by
  have hCu := hC.mem_unitaryGroup
  have hCstar : Cᴴ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hCu
  have hCC : C * Cᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hCu
  have hC'C : Cᴴ * C = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hCu
  rw [isClifford_iff]
  refine ⟨hCstar, fun p ↦ ?_⟩
  classical
  let f : Bool × (Fin n → Fin 4) → Bool × (Fin n → Fin 4) := fun ⟨s, q⟩ ↦
    let s' := (hC.conj_pauli q).choose
    let q' := (hC.conj_pauli q).choose_spec.choose
    (!(s != s'), q')
  have hf_spec : ∀ x : Bool × (Fin n → Fin 4),
      C * ((if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2) * Cᴴ =
        (if (f x).1 then (1 : ℂ) else -1) • nQubitPauli n (f x).2 := by
    rintro ⟨s, q⟩
    have hspec := (hC.conj_pauli q).choose_spec.choose_spec
    let s' : Bool := (hC.conj_pauli q).choose
    let q' : Fin n → Fin 4 := (hC.conj_pauli q).choose_spec.choose
    change C * ((if s then (1 : ℂ) else -1) • nQubitPauli n q) * Cᴴ =
      (if !(s != s') then (1 : ℂ) else -1) • nQubitPauli n q'
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have hspec' : C * nQubitPauli n q * Cᴴ = (if s' then (1 : ℂ) else -1) • nQubitPauli n q' :=
      hspec
    rw [hspec', smul_smul]
    cases s <;> cases s' <;> simp
  have hdistinct : ∀ (s₁ s₂ : Bool) (q₁ q₂ : Fin n → Fin 4),
      (if s₁ then (1 : ℂ) else -1) • nQubitPauli n q₁ =
        (if s₂ then (1 : ℂ) else -1) • nQubitPauli n q₂ → s₁ = s₂ ∧ q₁ = q₂ := by
    intro s₁ s₂ q₁ q₂ heq
    have hmul_tr : ∀ a b : Fin n → Fin 4,
        (nQubitPauli n a * nQubitPauli n b).trace =
          if a = b then (2 : ℂ) ^ n else 0 := by
      intro a b
      have hfact : (nQubitPauli n a * nQubitPauli n b).trace =
          ∏ i : Fin n, (pauliByIndex (a i) * pauliByIndex (b i)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, nQubitPauli_apply]
        have h1 : ∀ x : Fin n → Fin 2,
            ∑ y : Fin n → Fin 2, (∏ i, pauliByIndex (a i) (x i) (y i)) *
              (∏ i, pauliByIndex (b i) (y i) (x i)) =
            ∏ i : Fin n, ∑ c : Fin 2,
              pauliByIndex (a i) (x i) c * pauliByIndex (b i) c (x i) := by
          intro x
          simp only [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum fun i c ↦
            pauliByIndex (a i) (x i) c * pauliByIndex (b i) c (x i)).symm
        simp_rw [h1]
        exact (Fintype.prod_sum fun i c ↦
          ∑ d : Fin 2, pauliByIndex (a i) c d * pauliByIndex (b i) d c).symm
      rw [hfact]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, pauliByIndex_mul_self]
        have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
          simp [Matrix.trace]
        simp [htr1]
      · simp only [hab, ↓reduceIte]
        have hex : ∃ i, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        generalize ha : a i = u at hi
        generalize hb : b i = v at hi
        fin_cases u <;> fin_cases v <;>
          simp_all [Matrix.trace, Matrix.mul_apply, pauliI_apply, pauliX_apply,
            pauliY_apply, pauliZ_apply]
    have htr_eq := congrArg (fun M ↦ (M * nQubitPauli n q₁).trace) heq
    simp only [Matrix.smul_mul, Matrix.trace_smul, hmul_tr, ↓reduceIte, smul_eq_mul] at htr_eq
    have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    by_cases hq : q₂ = q₁
    · subst hq
      simp only [↓reduceIte] at htr_eq
      have hs : (if s₁ then (1 : ℂ) else -1) = (if s₂ then (1 : ℂ) else -1) :=
        mul_right_cancel₀ h2n htr_eq
      refine ⟨?_, rfl⟩
      cases s₁ <;> cases s₂ <;> simp at hs ⊢
      · norm_num at hs
      · norm_num at hs
    · simp only [hq, ↓reduceIte, mul_zero] at htr_eq
      exfalso
      have hs0 : (if s₁ then (1 : ℂ) else -1) = 0 := (mul_eq_zero.mp htr_eq).resolve_right h2n
      cases s₁ <;> norm_num at hs0
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 := hf_spec x
    have h2 := hf_spec y
    rw [hxy] at h1
    have h3 : C * ((if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2) * Cᴴ =
        C * ((if y.1 then (1 : ℂ) else -1) • nQubitPauli n y.2) * Cᴴ := h1.trans h2.symm
    have h4 : (if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2 =
        (if y.1 then (1 : ℂ) else -1) • nQubitPauli n y.2 := by
      calc (if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2
          = (Cᴴ * C) * ((if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2) * (Cᴴ * C) := by
            rw [hC'C, one_mul, mul_one]
        _ = Cᴴ * (C * ((if x.1 then (1 : ℂ) else -1) • nQubitPauli n x.2) * Cᴴ) * C := by
            simp only [Matrix.mul_assoc]
        _ = Cᴴ * (C * ((if y.1 then (1 : ℂ) else -1) • nQubitPauli n y.2) * Cᴴ) * C := by
            rw [h3]
        _ = (Cᴴ * C) * ((if y.1 then (1 : ℂ) else -1) • nQubitPauli n y.2) * (Cᴴ * C) := by
            simp only [Matrix.mul_assoc]
        _ = (if y.1 then (1 : ℂ) else -1) • nQubitPauli n y.2 := by
            rw [hC'C, one_mul, mul_one]
    have ⟨hs, hq⟩ := hdistinct x.1 y.1 x.2 y.2 h4
    exact Prod.ext hs hq
  obtain ⟨⟨s, q⟩, hsq⟩ := Finite.surjective_of_injective hf_inj (true, p)
  have hspec := hf_spec (s, q)
  rw [hsq] at hspec
  simp only [↓reduceIte, one_smul] at hspec
  refine ⟨s, q, ?_⟩
  rw [Matrix.conjTranspose_conjTranspose]
  calc Cᴴ * nQubitPauli n p * C
      = Cᴴ * (C * ((if s then (1 : ℂ) else -1) • nQubitPauli n q) * Cᴴ) * C := by rw [hspec]
    _ = (Cᴴ * C) * ((if s then (1 : ℂ) else -1) • nQubitPauli n q) * (Cᴴ * C) := by
        simp only [Matrix.mul_assoc]
    _ = (if s then (1 : ℂ) else -1) • nQubitPauli n q := by rw [hC'C, one_mul, mul_one]

/-- The `n`-qubit Clifford group as a subgroup of `Matrix.unitaryGroup (Fin n → Fin 2) ℂ`
(`main.tex` lines 231–234). -/
def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Fin 2) ℂ) where
  carrier := {U | IsClifford n U.1}
  mul_mem' hA hB := isClifford_mul hA hB
  one_mem' := isClifford_one n
  inv_mem' hA := by
    change IsClifford n (star _ : Matrix _ _ ℂ)
    rw [Matrix.star_eq_conjTranspose]
    exact isClifford_conjTranspose hA

/-- Single-qubit tensor-product Clifford lifting: if `A` and `B` conjugate single-qubit Paulis to
signed single-qubit Paulis, then `A ⊗ B` (indexed on `Fin 2 → Fin 2`) is 2-qubit Clifford. -/
theorem isClifford_twoQubit_kron {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hAp : ∀ k : Fin 4, ∃ (s : Bool) (l : Fin 4),
      A * pauliByIndex k * Aᴴ = (if s then (1 : ℂ) else -1) • pauliByIndex l)
    (hBp : ∀ k : Fin 4, ∃ (s : Bool) (l : Fin 4),
      B * pauliByIndex k * Bᴴ = (if s then (1 : ℂ) else -1) • pauliByIndex l) :
    IsClifford 2 ((A ⊗ₖ B).submatrix twoQubitEquiv twoQubitEquiv) := by
  have hABu : (A ⊗ₖ B) ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hA, hB,
      Matrix.one_kronecker_one]
  have hABsub : (A ⊗ₖ B).submatrix twoQubitEquiv twoQubitEquiv ∈
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
    have h := (reindexUnitary twoQubitEquiv ⟨A ⊗ₖ B, hABu⟩).2
    have heq : (reindexUnitary twoQubitEquiv ⟨A ⊗ₖ B, hABu⟩ : Matrix _ _ ℂ) =
        (A ⊗ₖ B).submatrix twoQubitEquiv twoQubitEquiv := by
      ext x y; exact reindexUnitary_apply _ _ x y
    rwa [heq] at h
  rw [isClifford_iff]
  refine ⟨hABsub, fun p ↦ ?_⟩
  obtain ⟨s₀, q₀, hq₀⟩ := hAp (p 0)
  obtain ⟨s₁, q₁, hq₁⟩ := hBp (p 1)
  refine ⟨!(s₀ != s₁), ![q₀, q₁], ?_⟩
  have hP : nQubitPauli 2 p =
      (pauliByIndex (p 0) ⊗ₖ pauliByIndex (p 1)).submatrix twoQubitEquiv twoQubitEquiv := by
    ext x y
    simp [nQubitPauli_apply, Fin.prod_univ_two]
  have hQ : nQubitPauli 2 ![q₀, q₁] =
      (pauliByIndex q₀ ⊗ₖ pauliByIndex q₁).submatrix twoQubitEquiv twoQubitEquiv := by
    ext x y
    simp [nQubitPauli_apply, Fin.prod_univ_two]
  have hsub_mul : ∀ M N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      M.submatrix twoQubitEquiv twoQubitEquiv * N.submatrix twoQubitEquiv twoQubitEquiv =
        (M * N).submatrix twoQubitEquiv twoQubitEquiv := fun M N ↦ by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv twoQubitEquiv _ _ (fun _ ↦ rfl)
  rw [hP, hQ, Matrix.conjTranspose_submatrix, hsub_mul, hsub_mul,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hq₀, hq₁, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  ext x y
  cases s₀ <;> cases s₁ <;> simp

/-- Single-qubit Pauli matrices `I`, `X`, `Y`, `Z` conjugate Pauli matrices to signed Paulis. -/
theorem pauliByIndex_conj_pauli (k m : Fin 4) :
    ∃ (s : Bool) (l : Fin 4),
      pauliByIndex k * pauliByIndex m * (pauliByIndex k)ᴴ =
        (if s then (1 : ℂ) else -1) • pauliByIndex l := by
  have h : ∀ k m : Fin 4, ∃ s : Bool,
      pauliByIndex k * pauliByIndex m * (pauliByIndex k)ᴴ =
        (if s then (1 : ℂ) else -1) • pauliByIndex m := by
    intro k m
    fin_cases k <;> fin_cases m
    all_goals first
      | (refine ⟨true, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, pauliI_apply, pauliX_apply, pauliY_apply, pauliZ_apply];
          done)
      | (refine ⟨false, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, pauliX_apply, pauliY_apply, pauliZ_apply])
  obtain ⟨s, hs⟩ := h k m
  exact ⟨s, m, hs⟩

/-- Single-qubit `gateS` conjugates Paulis to signed Paulis. -/
theorem gateS_conj_pauli (m : Fin 4) :
    ∃ (s : Bool) (l : Fin 4),
      gateS * pauliByIndex m * gateSᴴ = (if s then (1 : ℂ) else -1) • pauliByIndex l := by
  fin_cases m
  · refine ⟨true, 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, gateS_apply, pauliI_apply]
  · refine ⟨true, 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, gateS_apply, pauliX_apply, pauliY_apply]
  · refine ⟨false, 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, gateS_apply, pauliX_apply, pauliY_apply]
  · refine ⟨true, 3, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, gateS_apply, pauliZ_apply]

/-- Single-qubit `gateG` (phased Hadamard `e^{-iπ/4} H`) conjugates Paulis to signed Paulis. -/
theorem gateG_conj_pauli (m : Fin 4) :
    ∃ (s : Bool) (l : Fin 4),
      gateG * pauliByIndex m * gateGᴴ = (if s then (1 : ℂ) else -1) • pauliByIndex l := by
  have hnorm : (1 + Complex.I)⁻¹ * star (1 + Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, ← mul_inv]
    congr 1; linear_combination -Complex.I_sq
  match m with
  | 0 =>
    refine ⟨true, 0, ?_⟩
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, gateG_apply,
        pauliByIndex_zero, pauliI_apply, ↓reduceIte, one_smul, Fin.isValue, zero_ne_one,
        one_ne_zero, and_self, and_false, false_and, mul_one, mul_zero, mul_neg, add_zero,
        zero_add, star_neg]
    · linear_combination 2 * hnorm
    · ring
    · ring
    · linear_combination 2 * hnorm
  | 1 =>
    refine ⟨true, 3, ?_⟩
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, gateG_apply,
        pauliByIndex_one, pauliByIndex_three, pauliX_apply, pauliZ_apply, ↓reduceIte, one_smul,
        Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, mul_one, mul_zero,
        mul_neg, add_zero, zero_add, star_neg]
    · linear_combination 2 * hnorm
    · ring
    · ring
    · linear_combination -2 * hnorm
  | 2 =>
    refine ⟨false, 2, ?_⟩
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, gateG_apply,
        pauliByIndex_two, pauliY_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, mul_one, mul_zero, mul_neg,
        add_zero, zero_add, star_neg, neg_mul, neg_neg, Bool.false_eq_true]
    · ring
    · linear_combination (2 * Complex.I) * hnorm
    · linear_combination -(2 * Complex.I) * hnorm
    · ring
  | 3 =>
    refine ⟨true, 1, ?_⟩
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, gateG_apply,
        pauliByIndex_three, pauliByIndex_one, pauliZ_apply, pauliX_apply, ↓reduceIte, one_smul,
        Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, false_and, mul_one, mul_zero,
        mul_neg, add_zero, zero_add, star_neg]
    · ring
    · linear_combination 2 * hnorm
    · linear_combination 2 * hnorm
    · ring

/-- Helper for 2-qubit Clifford verification via explicit action on all 16 two-qubit Paulis. -/
private theorem isClifford_two_of_conj (C : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    (hCu : C ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    (h16 : ∀ a b : Fin 4, ∃ (s : Bool) (c d : Fin 4),
      C * nQubitPauli 2 ![a, b] * Cᴴ = (if s then (1 : ℂ) else -1) • nQubitPauli 2 ![c, d]) :
    IsClifford 2 C := by
  rw [isClifford_iff]
  refine ⟨hCu, fun p ↦ ?_⟩
  have hp : p = ![p 0, p 1] := by funext i; fin_cases i <;> rfl
  rw [hp]
  obtain ⟨s, c, d, h⟩ := h16 (p 0) (p 1)
  exact ⟨s, ![c, d], h⟩

/-- `gateCZ` is a 2-qubit Clifford unitary. -/
theorem gateCZ_isClifford : IsClifford 2 gateCZ := by
  have hCZ : ∀ x y : Fin 2 → Fin 2, gateCZ x y =
      if x = y then (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) else 0 := by
    intro x y
    rw [gateCZ_eq, controlledN_apply]
    have hx : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    have h1 : (fun i : Fin 1 ↦ x i.succ) = (fun i : Fin 1 ↦ y i.succ) ↔ x 1 = y 1 := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; funext i; fin_cases i; exact h
    simp only [hx, h1, toOneQubit_apply, pauliZ_apply]
    change (if x 0 = 0 ∧ y 0 = 0 then if x 1 = y 1 then 1 else 0
      else if x 0 = 1 ∧ y 0 = 1 then if x 1 = y 1 then if x 1 = 0 then 1 else -1 else 0
      else 0) = if x 0 = y 0 ∧ x 1 = y 1 then if x 0 = 1 ∧ x 1 = 1 then -1 else 1 else 0
    generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
  have hconj : ∀ (p : Fin 2 → Fin 4) (x y : Fin 2 → Fin 2),
      (gateCZ * nQubitPauli 2 p * gateCZᴴ) x y =
        (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) *
          nQubitPauli 2 p x y * (if y 0 = 1 ∧ y 1 = 1 then (-1 : ℂ) else 1) := by
    intro p x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [hCZ, ↓reduceIte, apply_ite star, star_neg, star_one]
      · intro z _ hzx; simp [hCZ, Ne.symm hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro z _ hzy; simp [hCZ, Ne.symm hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  refine isClifford_two_of_conj gateCZ gateCZ_mem_unitaryGroup fun a b ↦ ?_
  have hcheck : ∀ (s : Bool) (c d : Fin 4),
      (∀ x0 x1 y0 y1 : Fin 2,
        (if x0 = 1 ∧ x1 = 1 then (-1 : ℂ) else 1) *
          (pauliByIndex a x0 y0 * pauliByIndex b x1 y1) *
          (if y0 = 1 ∧ y1 = 1 then (-1 : ℂ) else 1) =
        (if s then (1 : ℂ) else -1) * (pauliByIndex c x0 y0 * pauliByIndex d x1 y1)) →
      gateCZ * nQubitPauli 2 ![a, b] * gateCZᴴ =
        (if s then (1 : ℂ) else -1) • nQubitPauli 2 ![c, d] := by
    intro s c d hxy
    ext x y
    rw [hconj]
    simp only [nQubitPauli_apply, Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hxy (x 0) (x 1) (y 0) (y 1)
  fin_cases a <;> fin_cases b
  · exact ⟨true, 0, 0, hcheck true 0 0 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> simp [pauliI_apply]⟩
  · exact ⟨true, 3, 1, hcheck true 3 1 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliX_apply, pauliZ_apply]⟩
  · exact ⟨true, 3, 2, hcheck true 3 2 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliY_apply, pauliZ_apply]⟩
  · exact ⟨true, 0, 3, hcheck true 0 3 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliZ_apply]⟩
  · exact ⟨true, 1, 3, hcheck true 1 3 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliX_apply, pauliZ_apply]⟩
  · exact ⟨true, 2, 2, hcheck true 2 2 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliX_apply, pauliY_apply]⟩
  · exact ⟨false, 2, 1, hcheck false 2 1 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliX_apply, pauliY_apply]⟩
  · exact ⟨true, 1, 0, hcheck true 1 0 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliX_apply, pauliZ_apply]⟩
  · exact ⟨true, 2, 3, hcheck true 2 3 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliY_apply, pauliZ_apply]⟩
  · exact ⟨false, 1, 2, hcheck false 1 2 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliX_apply, pauliY_apply]⟩
  · exact ⟨true, 1, 1, hcheck true 1 1 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliX_apply, pauliY_apply]⟩
  · exact ⟨true, 2, 0, hcheck true 2 0 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliY_apply, pauliZ_apply]⟩
  · exact ⟨true, 3, 0, hcheck true 3 0 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliZ_apply]⟩
  · exact ⟨true, 0, 1, hcheck true 0 1 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliX_apply, pauliZ_apply]⟩
  · exact ⟨true, 0, 2, hcheck true 0 2 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliI_apply, pauliY_apply, pauliZ_apply]⟩
  · exact ⟨true, 3, 3, hcheck true 3 3 fun x0 x1 y0 y1 ↦ by
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        simp [pauliZ_apply]⟩

/-- The two-qubit `CNOT` gate equals `(I ⊗ G) * CZ * (I ⊗ G)ᴴ` and is therefore 2-qubit Clifford. -/
theorem gateCNOT_isClifford : IsClifford 2 gateCNOT := by
  let IG : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    (pauliI ⊗ₖ gateG).submatrix twoQubitEquiv twoQubitEquiv
  have hIG : IsClifford 2 IG :=
    isClifford_twoQubit_kron (pauliByIndex_zero ▸ pauliByIndex_mem_unitaryGroup 0)
      gateG_mem_unitaryGroup (pauliByIndex_zero ▸ pauliByIndex_conj_pauli 0) gateG_conj_pauli
  have hnorm : (1 + Complex.I)⁻¹ * star (1 + Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, map_one, Complex.conj_I, ← mul_inv]
    congr 1; linear_combination -Complex.I_sq
  have heq : gateCNOT = IG * gateCZ * IGᴴ := by
    have hCZ : ∀ x y : Fin 2 → Fin 2, gateCZ x y =
        if x = y then (if x 0 = 1 ∧ x 1 = 1 then (-1 : ℂ) else 1) else 0 := by
      intro x y
      rw [gateCZ_eq, controlledN_apply]
      have hx : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
      have h1 : (fun i : Fin 1 ↦ x i.succ) = (fun i : Fin 1 ↦ y i.succ) ↔ x 1 = y 1 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; fin_cases i; exact h
      simp only [hx, h1, toOneQubit_apply, pauliZ_apply]
      change (if x 0 = 0 ∧ y 0 = 0 then if x 1 = y 1 then 1 else 0
        else if x 0 = 1 ∧ y 0 = 1 then if x 1 = y 1 then if x 1 = 0 then 1 else -1 else 0
        else 0) = if x 0 = y 0 ∧ x 1 = y 1 then if x 0 = 1 ∧ x 1 = 1 then -1 else 1 else 0
      generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
      fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
    have hCNOT : ∀ x y : Fin 2 → Fin 2, gateCNOT x y =
        if x 0 = y 0 then (if x 0 = 0 then (if x 1 = y 1 then 1 else 0)
          else (if x 1 = y 1 then 0 else 1)) else 0 := by
      intro x y
      rw [gateCNOT_eq, controlledN_apply]
      have h1 : (fun i : Fin 1 ↦ x i.succ) = (fun i : Fin 1 ↦ y i.succ) ↔ x 1 = y 1 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h; funext i; fin_cases i; exact h
      simp only [h1, toOneQubit_apply, pauliX_apply]
      change (if x 0 = 0 ∧ y 0 = 0 then if x 1 = y 1 then 1 else 0
        else if x 0 = 1 ∧ y 0 = 1 then if x 1 = y 1 then 0 else 1 else 0) = _
      generalize x 0 = a0; generalize x 1 = a1; generalize y 0 = b0; generalize y 1 = b1
      fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
    ext x y
    rw [hCNOT]
    have hmul : (IG * gateCZ * IGᴴ) x y =
        ∑ z : Fin 2 → Fin 2, IG x z * (if z 0 = 1 ∧ z 1 = 1 then (-1 : ℂ) else 1) *
          star (IG y z) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z]
      · simp only [hCZ, ↓reduceIte]
      · intro w _ hwz; simp [hCZ, hwz]
      · intro hz; exact absurd (Finset.mem_univ z) hz
    rw [hmul]
    have hsum : ∑ z : Fin 2 → Fin 2,
        IG x z * (if z 0 = 1 ∧ z 1 = 1 then (-1 : ℂ) else 1) * star (IG y z) =
        ∑ z0 : Fin 2, ∑ z1 : Fin 2,
          IG x ![z0, z1] * (if z0 = 1 ∧ z1 = 1 then (-1 : ℂ) else 1) * star (IG y ![z0, z1]) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv twoQubitEquiv _ _ fun z ↦ ?_
      have hz : ![z 0, z 1] = z := by funext i; fin_cases i <;> rfl
      simp [hz]
    rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [IG, Matrix.submatrix_apply, twoQubitEquiv_apply, kroneckerMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, pauliI_apply, gateG_apply]
    generalize x 0 = x0; generalize x 1 = x1; generalize y 0 = y0; generalize y 1 = y1
    have hnorm2 : (1 + Complex.I)⁻¹ * star (1 + Complex.I)⁻¹ * 2 = 1 := by
      rw [hnorm]; norm_num
    rcases fin_two_cases x0 with rfl | rfl <;> rcases fin_two_cases x1 with rfl | rfl <;>
      rcases fin_two_cases y0 with rfl | rfl <;> rcases fin_two_cases y1 with rfl | rfl <;>
      simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
        mul_one, mul_zero, zero_mul, one_mul, mul_neg, add_zero, zero_add, star_neg, star_zero]
    all_goals first | linear_combination -hnorm2 | ring
  rw [heq]
  exact isClifford_mul (isClifford_mul hIG gateCZ_isClifford) (isClifford_conjTranspose hIG)

/-- The SWAP gate exchanging the two qubits is 2-qubit Clifford. -/
def gateSWAP : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- Entrywise formula for `gateSWAP`. -/
theorem gateSWAP_apply (x y : Fin 2 → Fin 2) :
    gateSWAP x y = if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0 := by rfl

/-- `gateSWAP` is unitary. -/
theorem gateSWAP_mem_unitaryGroup : gateSWAP ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  let z0 : Fin 2 → Fin 2 := ![x 1, x 0]
  rw [Finset.sum_eq_single z0]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateSWAP,
      Matrix.of_apply, z0, Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ↓reduceIte,
      one_mul]
    have hxy : (y 0 = x 0 ∧ y 1 = x 1) ↔ x = y := by
      constructor
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]
      · rintro rfl; exact ⟨rfl, rfl⟩
    by_cases h : x = y
    · subst h; simp
    · have h' : ¬(y 0 = x 0 ∧ y 1 = x 1) := mt hxy.mp h
      simp [h, h']
  · intro z _ hne
    have hfalse : ¬(x 0 = z 1 ∧ x 1 = z 0) := by
      rintro ⟨h0, h1⟩
      apply hne
      funext i; fin_cases i <;> simp [z0, h0, h1]
    simp [gateSWAP, hfalse]
  · intro hz; exact absurd (Finset.mem_univ z0) hz

/-- `gateSWAP` is 2-qubit Clifford. -/
theorem gateSWAP_isClifford : IsClifford 2 gateSWAP := by
  refine isClifford_two_of_conj gateSWAP gateSWAP_mem_unitaryGroup fun a b ↦ ⟨true, b, a, ?_⟩
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ↓reduceIte, one_smul]
  rw [Finset.sum_eq_single (![y 1, y 0] : Fin 2 → Fin 2)]
  · rw [Finset.sum_eq_single (![x 1, x 0] : Fin 2 → Fin 2)]
    · simp only [gateSWAP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, ↓reduceIte, one_mul, star_one, mul_one, nQubitPauli_apply, Fin.prod_univ_two]
      ring
    · intro z _ hne
      have hfalse : ¬(x 0 = z 1 ∧ x 1 = z 0) := by
        rintro ⟨h0, h1⟩; apply hne; funext i; fin_cases i <;> simp [h0, h1]
      simp [gateSWAP, hfalse]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hne
    have hfalse : ¬(y 0 = w 1 ∧ y 1 = w 0) := by
      rintro ⟨h0, h1⟩; apply hne; funext i; fin_cases i <;> simp [h0, h1]
    simp [gateSWAP, hfalse]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 2.5 (Table 2.1): Gate-set ring memberships -/

/-- `gateG`, `gateS`, `gateCS`, `gateCZ`, `gateCNOT`, `gateCCS`, and `gateCCZ` have all entries in
`gaussianDyadicSubring` (`ℤ[i, 1/(1+i)]`, Table 2.1 rows 3 & 8). -/
theorem gateG_entries_mem_gaussianDyadic (i j : Fin 2) :
    gateG i j ∈ gaussianDyadicSubring := by
  rw [gateG_apply]
  refine mul_mem inv_one_add_I_mem_gaussianDyadicSubring ?_
  split_ifs
  · exact neg_mem (one_mem _)
  · exact one_mem _

/-- Every entry of `gateCS` lies in `ℤ[i, 1/(1+i)]`. -/
theorem gateCS_entries_mem_gaussianDyadic (x y : Fin 2 → Fin 2) :
    gateCS x y ∈ gaussianDyadicSubring := by
  rw [gateCS_apply]
  split_ifs
  · exact I_mem_gaussianDyadicSubring
  · exact one_mem _
  · exact zero_mem _

/-- Every entry of `gateH` lies in `ℤ[√2, 1/√2]` (Table 2.1 rows 4 & 9). -/
theorem gateH_entries_mem_sqrtTwoDyadic (i j : Fin 2) :
    gateH i j ∈ sqrtTwoDyadicSubring := by
  rw [gateH_apply]
  refine mul_mem inv_sqrt_two_mem_sqrtTwoDyadicSubring ?_
  split_ifs
  · exact neg_mem (one_mem _)
  · exact one_mem _

/-- Every entry of `gateSy` lies in `ℤ[√2, 1/√2]` (Table 2.1 row 9). -/
theorem gateSy_entries_mem_sqrtTwoDyadic (i j : Fin 2) :
    gateSy i j ∈ sqrtTwoDyadicSubring := by
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, div_eq_mul_inv]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, hcos]
  rw [gateSy_apply, hcos, hsin]
  split_ifs
  · exact inv_sqrt_two_mem_sqrtTwoDyadicSubring
  · exact neg_mem inv_sqrt_two_mem_sqrtTwoDyadicSubring
  · exact inv_sqrt_two_mem_sqrtTwoDyadicSubring

/-- Every entry of `gateT` lies in `ℤ[ζ_8, 1/(1+ζ_8)]` (Table 2.1 row 1). -/
theorem gateT_entries_mem_zetaEight (i j : Fin 2) :
    gateT i j ∈ zetaEightSubring := by
  rw [gateT_apply]
  split_ifs
  · exact one_mem _
  · exact zeta_eight_mem_zetaEightSubring
  · exact zero_mem _

/-- Every entry of `gateSqrtT` lies in `ℤ[ζ_16, 1/(1+ζ_16)]` (Table 2.1 row 2). -/
theorem gateSqrtT_entries_mem_zetaSixteen (i j : Fin 2) :
    gateSqrtT i j ∈ zetaSixteenSubring := by
  rw [gateSqrtT_apply]
  split_ifs
  · exact one_mem _
  · exact zeta_sixteen_mem_zetaSixteenSubring
  · exact zero_mem _

/-! ### Section 2.2: Vector-to-matrix Pauli correspondence identities & Discrepancy 2 -/

/-- `U U† = ⟨u, u⟩ · I` for `U = pauliVecToMatrix u` (`main.tex` line 280). -/
theorem pauliVecToMatrix_mul_conjTranspose (u : EuclideanSpace ℝ (Fin 4)) :
    pauliVecToMatrix u * (pauliVecToMatrix u)ᴴ =
      ((⟪u, u⟫_ℝ : ℝ) : ℂ) • pauliI := by
  have hinner : ⟪u, u⟫_ℝ =
      u.ofLp 0 * u.ofLp 0 + u.ofLp 1 * u.ofLp 1 + u.ofLp 2 * u.ofLp 2 + u.ofLp 3 * u.ofLp 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp
  rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply, hinner]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `U† U = ⟨u, u⟩ · I` for `U = pauliVecToMatrix u`. -/
theorem pauliVecToMatrix_conjTranspose_mul (u : EuclideanSpace ℝ (Fin 4)) :
    (pauliVecToMatrix u)ᴴ * pauliVecToMatrix u =
      ((⟪u, u⟫_ℝ : ℝ) : ℂ) • pauliI := by
  have hinner : ⟪u, u⟫_ℝ =
      u.ofLp 0 * u.ofLp 0 + u.ofLp 1 * u.ofLp 1 + u.ofLp 2 * u.ofLp 2 + u.ofLp 3 * u.ofLp 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp
  rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.toComplexMatrix_apply, hinner]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, pauliI_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `Tr(U V†) = 2 ⟨u, v⟩` for `U = pauliVecToMatrix u`, `V = pauliVecToMatrix v`
(`main.tex` line 280 and eq. `eq:matrix-vector-ip`, line 289). -/
theorem matInner_pauliVecToMatrix (u v : EuclideanSpace ℝ (Fin 4)) :
    matInner (pauliVecToMatrix u) (pauliVecToMatrix v) = ((2 * ⟪u, v⟫_ℝ : ℝ) : ℂ) := by
  have hinner : ⟪u, v⟫_ℝ =
      u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp [mul_comm]
  rw [matInner_eq_trace, pauliVecToMatrix_eq_toComplexMatrix, pauliVecToMatrix_eq_toComplexMatrix,
    Quaternion.toComplexMatrix_apply, Quaternion.toComplexMatrix_apply, hinner]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.star_def, map_add, map_sub, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination (-2 * ((u.ofLp 1 : ℂ) * v.ofLp 1 + (u.ofLp 3 : ℂ) * v.ofLp 3)) * Complex.I_sq

/-- `det U = ⟨u, u⟩` for `U = pauliVecToMatrix u` (`main.tex` line 280). -/
theorem det_pauliVecToMatrix (u : EuclideanSpace ℝ (Fin 4)) :
    (pauliVecToMatrix u).det = ((⟪u, u⟫_ℝ : ℝ) : ℂ) := by
  rw [pauliVecToMatrix_eq_toComplexMatrix, Quaternion.det_toComplexMatrix, Quaternion.normSq_def']
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp only [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK, Pi.star_apply,
    star_trivial]
  congr 1
  ring

/-- `‖U‖₂ = √2 · ‖u‖` for `U = pauliVecToMatrix u`
(`main.tex` eq. `eq:matrix-vector-ip`, line 289). -/
theorem matFrobNorm_pauliVecToMatrix (u : EuclideanSpace ℝ (Fin 4)) :
    matFrobNorm (pauliVecToMatrix u) = Real.sqrt 2 * ‖u‖ := by
  rw [matFrobNorm_eq_sqrt, matInner_pauliVecToMatrix, Complex.ofReal_re,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (norm_nonneg u)]

/-- `pauliVecToMatrix u ∈ SU(2)` iff `‖u‖ = 1` (`main.tex` line 291). -/
theorem pauliVecToMatrix_mem_specialUnitaryGroup_iff (u : EuclideanSpace ℝ (Fin 4)) :
    pauliVecToMatrix u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖u‖ = 1 := by
  rw [pauliVecToMatrix_eq_toComplexMatrix]
  constructor
  · intro h
    have hdet : ((⟪u, u⟫_ℝ : ℝ) : ℂ) = 1 := by
      rw [← det_pauliVecToMatrix, pauliVecToMatrix_eq_toComplexMatrix]
      exact (Matrix.mem_specialUnitaryGroup_iff.mp h).2
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact Complex.ofReal_injective hdet
    nlinarith [norm_nonneg u]
  · intro hu
    refine Quaternion.mem_specialUnitaryGroup_toComplexMatrix ?_
    rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_def']
    have hsq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; ring
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four] at hsq
    simp only [vecToQuat_re, vecToQuat_imI, vecToQuat_imJ, vecToQuat_imK, Pi.star_apply,
      star_trivial] at hsq ⊢
    linarith

/-- For any nonzero `u ∈ ℝ⁴`, the rescaled matrix `pauliVecToMatrix u / ‖u‖` belongs to `SU(2)`
(and hence is unitary) (`main.tex` line 291). -/
theorem rescaled_pauliVecToMatrix_mem_specialUnitaryGroup {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ≠ 0) :
    ((‖u‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hsmul : ((‖u‖⁻¹ : ℝ) : ℂ) • pauliVecToMatrix u = pauliVecToMatrix (‖u‖⁻¹ • u) := by
    rw [map_smul]
    ext i j
    simp [Complex.real_smul]
  rw [hsmul, pauliVecToMatrix_mem_specialUnitaryGroup_iff, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (norm_nonneg u)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)

/-- `pauliVecToMatrix` is injective. -/
theorem pauliVecToMatrix_injective : Function.Injective pauliVecToMatrix := by
  intro u v huv
  have hq : vecToQuat u = vecToQuat v := by
    apply Quaternion.toComplexMatrix_injective
    rwa [← pauliVecToMatrix_eq_toComplexMatrix, ← pauliVecToMatrix_eq_toComplexMatrix]
  ext i
  fin_cases i
  · simpa using congrArg QuaternionAlgebra.re hq
  · simpa using congrArg QuaternionAlgebra.imK hq
  · simpa using congrArg QuaternionAlgebra.imJ hq
  · simpa using congrArg QuaternionAlgebra.imI hq

/-- Exact characterization of the range of `pauliVecToMatrix` (`eq:vector-matrix`): a `2 × 2`
complex matrix `M` lies in the image iff `M 1 1 = star (M 0 0)` and `M 1 0 = -star (M 0 1)`
(equivalently, `M` is a nonnegative real multiple of a matrix in `SU(2)`). -/
theorem mem_range_pauliVecToMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ Set.range pauliVecToMatrix ↔ M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) := by
  rw [← Quaternion.mem_range_toComplexMatrix_iff]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨vecToQuat u, (pauliVecToMatrix_eq_toComplexMatrix u).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI], ?_⟩
    rw [pauliVecToMatrix_eq_toComplexMatrix]
    congr 1
    ext <;> simp

/-- Counterexample to the literal prose statement in `main.tex` line 273 ("any two-by-two complex
matrix with real determinant can be associated with a real 4-vector via `eq:vector-matrix`"):
even the unitary Pauli `Z` matrix has real determinant `-1` yet lies outside
`Set.range pauliVecToMatrix`. -/
theorem pauliZ_not_mem_range_pauliVecToMatrix :
    pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ pauliZ.det = (-1 : ℝ) ∧
      pauliZ ∉ Set.range pauliVecToMatrix := by
  refine ⟨pauliByIndex_three ▸ pauliByIndex_mem_unitaryGroup 3, ?_, ?_⟩
  · simp [Matrix.det_fin_two, pauliZ_apply]
  · rw [mem_range_pauliVecToMatrix_iff]
    intro h
    have h11 := h.1
    simp [pauliZ_apply] at h11
    norm_num at h11

/-- Second counterexample to `main.tex` line 273, even with strictly positive real determinant:
`diag(1, 2)` has determinant `2 > 0` yet lies outside `Set.range pauliVecToMatrix`. -/
theorem diag_one_two_not_mem_range_pauliVecToMatrix :
    (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ).det = (2 : ℝ) ∧
      (Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ) ∉ Set.range pauliVecToMatrix := by
  refine ⟨by simp, ?_⟩
  rw [mem_range_pauliVecToMatrix_iff]
  intro h
  have h11 := h.1
  simp at h11

/-- Bijection between unit vectors in `ℝ⁴` and `SU(2)` via `pauliVecToMatrix`
(`main.tex` line 291), built on `TauCeti`'s `Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
noncomputable def pauliVecEquivSU2 :
    {u : EuclideanSpace ℝ (Fin 4) // ‖u‖ = 1} ≃ Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun u := ⟨pauliVecToMatrix u.1, (pauliVecToMatrix_mem_specialUnitaryGroup_iff u.1).mpr u.2⟩
  invFun U :=
    let q : Quaternion ℝ := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1
    ⟨WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI], by
      have hq : Quaternion.normSq q = 1 :=
        Quaternion.normSq_coe_unitary_eq_one (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U)
      rw [Quaternion.normSq_def'] at hq
      have hsq : ‖(WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
          1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_four]
        simp only [Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI] :
        EuclideanSpace ℝ (Fin 4))]⟩
  left_inv u := by
    apply Subtype.ext
    apply pauliVecToMatrix_injective
    let U : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨pauliVecToMatrix u.1, (pauliVecToMatrix_mem_specialUnitaryGroup_iff u.1).mpr u.2⟩
    let q : Quaternion ℝ := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1
    have hq : Quaternion.toComplexMatrix q = U.1 :=
      Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply U
    change pauliVecToMatrix (WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI]) = U.1
    rw [pauliVecToMatrix_eq_toComplexMatrix]
    have hvec : vecToQuat (WithLp.toLp 2 ![q.re, q.imK, q.imJ, q.imI]) = q := by
      ext <;> simp
    rw [hvec]
    exact hq
  right_inv U := by
    apply Subtype.ext
    dsimp only
    have hq := Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply U
    rw [pauliVecToMatrix_eq_toComplexMatrix]
    have hvec : vecToQuat (WithLp.toLp 2
        ![(Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1.re,
          (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1.imK,
          (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1.imJ,
          (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1.imI]) =
        (Quaternion.unitaryEquivSpecialUnitaryGroup.symm U).1 := by
      ext <;> simp
    rw [hvec]
    exact hq

/-- Applying `pauliVecEquivSU2` recovers `pauliVecToMatrix`. -/
theorem coe_pauliVecEquivSU2_apply (u : {u : EuclideanSpace ℝ (Fin 4) // ‖u‖ = 1}) :
    (pauliVecEquivSU2 u : Matrix (Fin 2) (Fin 2) ℂ) = pauliVecToMatrix u.1 := by rfl

/-- Applying `pauliVecToMatrix` to `pauliVecEquivSU2.symm U` recovers `U`. -/
theorem pauliVecToMatrix_pauliVecEquivSU2_symm (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    pauliVecToMatrix (pauliVecEquivSU2.symm U).1 = U.1 :=
  congrArg Subtype.val (pauliVecEquivSU2.apply_symm_apply U)

/-! ### Section 2.3: Isometries as sub-matrices of unitaries -/

/-- A complex `m × k` matrix `V` is an isometry iff its columns have unit Euclidean norm and are
mutually orthogonal (`main.tex` Section 2.3, line 294). -/
theorem isMatrixIsometry_iff_columns_orthonormal {m k : Type*} [Fintype m] [DecidableEq k]
    (V : Matrix m k ℂ) :
    IsMatrixIsometry V ↔
      Orthonormal ℂ (fun j : k ↦ (WithLp.toLp 2 (fun i : m ↦ V i j) : EuclideanSpace ℂ m)) := by
  rw [isMatrixIsometry_iff, orthonormal_iff_ite]
  constructor
  · intro h i j
    have hij := congrFun₂ h i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa only [Pi.star_apply, WithLp.ofLp_toLp, star_eq_conjTranspose] using
      (by simpa [mul_comm] using hij)
  · intro h
    ext i j
    have hij := h i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hij
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    simpa [Pi.star_apply, WithLp.ofLp_toLp, mul_comm] using hij

/-- A complex `m × k` matrix `V` is an isometry iff its linear map `Matrix.toEuclideanLin V` is a
metric isometry on Euclidean space (`main.tex` Section 2.3; bridges to `Cslib.Quantum`). -/
theorem isMatrixIsometry_iff_toEuclideanLin_isometry {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] (V : Matrix m k ℂ) :
    IsMatrixIsometry V ↔ Isometry (Matrix.toEuclideanLin V) := by
  classical
  rw [isMatrixIsometry_iff, AddMonoidHomClass.isometry_iff_norm]
  constructor
  · intro hV x
    have hsq : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hinner : inner ℂ (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V x) =
          inner ℂ x x := by
        calc inner ℂ (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V x)
            = inner ℂ (LinearMap.adjoint (Matrix.toEuclideanLin V) (Matrix.toEuclideanLin V x)) x :=
              (LinearMap.adjoint_inner_left (Matrix.toEuclideanLin V) x _).symm
          _ = inner ℂ ((Matrix.toEuclideanLin Vᴴ).comp (Matrix.toEuclideanLin V) x) x := by
              rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
          _ = inner ℂ (Matrix.toEuclideanLin (Vᴴ * V) x) x := by
              rw [show Matrix.toEuclideanLin = Matrix.toLpLin 2 2 from rfl,
                Matrix.toLpLin_mul_same]
          _ = inner ℂ x x := by
              rw [hV, show Matrix.toEuclideanLin = Matrix.toLpLin 2 2 from rfl,
                Matrix.toLpLin_one 2]; rfl
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
      exact_mod_cast hinner
    nlinarith [norm_nonneg (Matrix.toEuclideanLin V x), norm_nonneg x]
  · intro hiso
    let U : EuclideanSpace ℂ k →ₗᵢ[ℂ] EuclideanSpace ℂ m :=
      { toLinearMap := Matrix.toEuclideanLin V
        norm_map' := hiso }
    have h := Cslib.Quantum.matrix_isometry U
    simpa [U] using h

/-- Restricting a unitary matrix to any injective subset of its columns yields an isometry
(`main.tex` Section 2.3, line 295). -/
theorem isMatrixIsometry_submatrix_cols_of_unitary {m k : Type*}
    [Fintype m] [DecidableEq m] [DecidableEq k]
    {W : Matrix m m ℂ} (hW : W ∈ Matrix.unitaryGroup m ℂ) (f : k ↪ m) :
    IsMatrixIsometry (W.submatrix id f) := by
  rw [isMatrixIsometry_iff]
  have hW' : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext i j
  have hij := congrFun₂ hW' (f i) (f j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, f.injective.eq_iff] at hij ⊢
  exact hij

/-! ### Section 2.4: Repeat-until-success circuit semantics (Figure 2.1) -/

/-- `rusBlockIsometry α R` is an isometry iff `∑ j, ‖α j‖^2 = 1`
(`main.tex` Figure 2.1(b), lines 390–403). -/
theorem rusBlockIsometry_isMatrixIsometry_iff {m : ℕ} (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ) :
    IsMatrixIsometry (rusBlockIsometry α R) ↔ ∑ j : Fin m → Fin 2, ‖α j‖ ^ 2 = 1 := by
  rw [isMatrixIsometry_iff]
  have hprod : (rusBlockIsometry α R)ᴴ * rusBlockIsometry α R =
      ((∑ j : Fin m → Fin 2, ‖α j‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ j : Fin m → Fin 2,
        ∑ r : Fin 2, (rusBlockIsometry α R)ᴴ a (j, r) * rusBlockIsometry α R (j, r) b =
          ((‖α j‖ ^ 2 : ℝ) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
      intro j
      have hRj : (R j).1ᴴ * (R j).1 = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (R j).2
      have hRab := congrFun₂ hRj a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rusBlockIsometry_apply] at hRab ⊢
      have hpull : ∑ r : Fin 2, star (α j * (R j).1 r a) * (α j * (R j).1 r b) =
          (star (α j) * α j) * ∑ r : Fin 2, star ((R j).1 r a) * (R j).1 r b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [star_mul']
        ring
      rw [hpull, hRab, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    simp_rw [hterm]
    rw [← Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rfl
  rw [hprod]
  constructor
  · intro h
    have h00 := congrFun₂ h 0 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h00
    exact Complex.ofReal_injective h00
  · intro h
    rw [h]
    simp

/-- Conditional state of the main qubit upon measuring ancilla outcome `j` after applying a
repeat-until-success unitary `W` to `|0⟩^{⊗m} ⊗ |ψ⟩` (`main.tex` Figure 2.1, lines 406–410). -/
theorem rus_condState {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : IsRUSUnitary W α R) (ψ : EuclideanSpace ℂ (Fin 2)) (j : Fin m → Fin 2) :
    condState j (unitaryEquiv W (prodState (ket (ancZero m)) ψ)) =
      α j • unitaryEquiv (R j) ψ := by
  ext r
  simp only [condState_apply, unitaryEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, prodState_apply, ket_apply]
  rw [Finset.sum_eq_single (ancZero m)]
  · simp only [↓reduceIte, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hW.first_two_cols j r c, rusBlockIsometry_apply, mul_assoc]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Measuring the `m` ancilla qubits after applying `W` to `|0⟩^{⊗m} ⊗ |ψ⟩` (for any normalized
main-qubit state `‖ψ‖ = 1`) yields outcome `j` with probability `|α_j|^2`, independent of `|ψ⟩`;
in particular, success (`j = 0`) occurs with probability `|α_0|^2` (`main.tex` line 408). -/
theorem rus_outcome_prob {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : IsRUSUnitary W α R) (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (j : Fin m → Fin 2) :
    let Ψ := unitaryEquiv W (prodState (ket (ancZero m)) ψ)
    have hΨ : ‖Ψ‖ = 1 := by
      simp [Ψ, norm_prodState, norm_ket, hψ]
    (measure Ψ hΨ).map Prod.fst j = ENNReal.ofReal (‖α j‖ ^ 2) := by
  intro Ψ hΨ
  rw [measure_map_fst_apply Ψ hΨ j, rus_condState W α R hW ψ j, norm_smul,
    LinearIsometryEquiv.norm_map, hψ, mul_one]

/-- When outcome `j` has nonzero amplitude `α_j ≠ 0`, the post-measurement state of the main qubit
is `(α_j / |α_j|) · R_j |ψ⟩` (`R_j |ψ⟩` up to input-independent global phase `α_j / |α_j|`)
(`main.tex` Figure 2.1, lines 406–410). -/
theorem rus_postMeasure_state {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : IsRUSUnitary W α R) (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (j : Fin m → Fin 2) :
    postMeasure j (unitaryEquiv W (prodState (ket (ancZero m)) ψ)) =
      (((‖α j‖⁻¹ : ℝ) : ℂ) * α j) • unitaryEquiv (R j) ψ := by
  rw [postMeasure_def, rus_condState W α R hW ψ j, norm_smul, LinearIsometryEquiv.norm_map,
    hψ, mul_one, smul_smul]

/-- On density matrices, the post-measurement state for any outcome `j` with `α_j ≠ 0` is
**exactly** `R_j |ψ⟩⟨ψ| R_j†` (global phase cancels identically). -/
theorem rus_postMeasure_density {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : IsRUSUnitary W α R) (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (j : Fin m → Fin 2) (hα : α j ≠ 0) :
    pureState (postMeasure j (unitaryEquiv W (prodState (ket (ancZero m)) ψ))) =
      densityConj (R j).1 (pureState ψ) := by
  rw [rus_postMeasure_state W α R hW ψ hψ j]
  have hphase : ‖(((‖α j‖⁻¹ : ℝ) : ℂ) * α j)‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα)
  have hmul_conj :
      (((‖α j‖⁻¹ : ℝ) : ℂ) * α j) * (star (((‖α j‖⁻¹ : ℝ) : ℂ)) * star (α j)) = 1 := by
    have h1 : (((‖α j‖⁻¹ : ℝ) : ℂ) * α j) * star (((‖α j‖⁻¹ : ℝ) : ℂ) * α j) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase]
      simp
    rw [star_mul'] at h1
    linear_combination h1
  rw [densityConj_pureState]
  have hlin : (R j).1.toEuclideanLin ψ = unitaryEquiv (R j) ψ := by
    ext r
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, unitaryEquiv_apply]
  rw [hlin]
  ext a b
  simp only [pureState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination (unitaryEquiv (R j) ψ).ofLp a * star ((unitaryEquiv (R j) ψ).ofLp b) *
    hmul_conj

/-- Applying the recovery gate `R_j†` (`(R j)⁻¹`) upon failure outcome `j` (with `α_j ≠ 0`)
restores the main qubit state to `|ψ⟩` up to global phase, and restores `|ψ⟩⟨ψ|` identically
(`main.tex` Figure 2.1(a), line 337). -/
theorem rus_recovery_restores_density {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : IsRUSUnitary W α R) (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1)
    (j : Fin m → Fin 2) (hα : α j ≠ 0) :
    densityConj (R j).1ᴴ
      (pureState (postMeasure j (unitaryEquiv W (prodState (ket (ancZero m)) ψ)))) =
      pureState ψ := by
  rw [rus_postMeasure_density W α R hW ψ hψ j hα, ← densityConj_mul]
  have hRj : (R j).1ᴴ * (R j).1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (R j).2
  rw [hRj, densityConj_one]

/-- Failure probability after `k` independent repeat-until-success rounds is `(1 - |α_0|^2)^k`,
which decreases geometrically to `0` whenever `α_0 ≠ 0` and `|α_0|^2 ≤ 1`. -/
theorem rus_multiround_failure_prob_tendsto_zero {p_succ : ℝ}
    (hp0 : 0 < p_succ) (hp1 : p_succ ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (1 - p_succ) ^ k) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

end Papers.arxiv_2604_20033
