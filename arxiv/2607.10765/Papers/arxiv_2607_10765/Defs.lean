module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Lee-Yang Hamiltonians, Trotterized Partition Functions, and Correlation Operators

This module formalizes the core definitions and structural API for Chaithanya Rayudu and Jun
Takahashi, *"Spectral gap of Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), Sections 1–2 and
Appendices A–B.

## Main declarations

* `Papers.arxiv_2607_10765.QubitMat`, `siteX`, `siteY`, `siteZ`, `pauliZProd`, `totalZ`:
  multi-qubit matrices on `Fin n → Bool`, sitewise Pauli operators, products $Z_S$, and
  $\sum_i Z_i$.
* `Papers.arxiv_2607_10765.TwoQubitCoupling`, `IsLeeYang`, `TwoQubitBond`, `TwoQubitSystem`,
  `TwoQubitSystem.IsLeeYang`: 2-local Heisenberg couplings and the Lee-Yang condition
  (`def:LY_Hamiltonians`, `eq:LY_condition`).
* `Papers.arxiv_2607_10765.bondTransverse`, `bondHamiltonian`, `TwoQubitSystem.bondWeight`,
  `gammaBound`, `TwoQubitSystem.hamiltonian`, `fieldHamiltonian`, `bondHalfStep`,
  `trotterHalfStep`, `trotterHalfStepInv`: $H_{ij}$, $W$, $\Gamma$, $H$, $H_h$, and $L^{\pm 1}$.
* `Papers.arxiv_2607_10765.diagLayerOp`, `siteDiagOp`, `trotterPartFn`, `reflectionMask`,
  `fieldStepOp`, `trotterStep`, `trotterInsertStep`, `conjPauliZProd`, `trotterCorr`,
  `trotterMomentOne`, `trotterMomentTwo`, `partitionFn`, `thermalState`, `exactExpectation`,
  `exactTwoPoint`, `exactCorr`, `exactMomentOne`, `exactMomentTwo`, `constCStar`, `constCT`,
  `constG`, `constK`: Trotterized and exact partition functions, moments, correlators, and scaling
  constants.

## Source correspondence

* `def:LY_Hamiltonians`, `eq:LY_Hamiltonians`, `eq:LY_condition`: `TwoQubitCoupling`, `IsLeeYang`,
  `TwoQubitBond`, `TwoQubitSystem`, `bondHamiltonian`, `TwoQubitSystem.hamiltonian`.
* `eq:Trotter_Z_expansion_1`, `eq:trotter_operator`: `trotterHalfStep`, `diagLayerOp`,
  `trotterPartFn`.
* `eq:LY_with_field_Hamiltonian`, `eq:Gamma_def`: `fieldHamiltonian`, `TwoQubitSystem.bondWeight`,
  `gammaBound`.
* `eq:two_point_def`, `eq:fS_def`, `eq:Trotter_two-point_correlation_function`, `eq:S_epsilon_def`,
  `eq:moment_def`, `eq:G_K_def`: exact/Trotterized correlators, moments, and constants.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_10765

/-! ### Multi-Qubit Matrix Space and Sitewise Pauli Operators -/

/-- Complex matrices acting on `n`-qubit computational-basis bitstrings `Fin n → Bool`. -/
abbrev QubitMat (n : ℕ) : Type :=
  Matrix (Fin n → Bool) (Fin n → Bool) ℂ

section PauliOps

variable {n : ℕ}

/-- Site-`i` Pauli-`X` matrix on `Fin n → Bool`, from `QuantumInformation.pauliSiteX`. -/
noncomputable def siteX (i : Fin n) : QubitMat n :=
  (QuantumInformation.pauliSiteX i : QubitMat n)

/-- Definitional unfolding of `siteX`. -/
theorem siteX_def (i : Fin n) :
    siteX i = (QuantumInformation.pauliSiteX i : QubitMat n) := by
  rw [siteX]

/-- Site-`i` Pauli-`Y` matrix on `Fin n → Bool`, from `QuantumInformation.pauliSiteY`. -/
noncomputable def siteY (i : Fin n) : QubitMat n :=
  (QuantumInformation.pauliSiteY i : QubitMat n)

/-- Definitional unfolding of `siteY`. -/
theorem siteY_def (i : Fin n) :
    siteY i = (QuantumInformation.pauliSiteY i : QubitMat n) := by
  rw [siteY]

/-- Site-`i` Pauli-`Z` matrix on `Fin n → Bool`, from `QuantumInformation.pauliSiteZ`. -/
noncomputable def siteZ (i : Fin n) : QubitMat n :=
  (QuantumInformation.pauliSiteZ i : QubitMat n)

/-- Definitional unfolding of `siteZ`. -/
theorem siteZ_def (i : Fin n) :
    siteZ i = (QuantumInformation.pauliSiteZ i : QubitMat n) := by
  rw [siteZ]

/-- Bridge from `siteX i` to `QuantumInformation.pauliXOp i`. -/
theorem toEuclideanLin_siteX (i : Fin n) :
    (siteX i).toEuclideanLin = QuantumInformation.pauliXOp i := by
  rw [siteX_def]; exact QuantumInformation.toEuclideanLin_pauliSiteX i

/-- Bridge from `siteY i` to `QuantumInformation.pauliYOp i`. -/
theorem toEuclideanLin_siteY (i : Fin n) :
    (siteY i).toEuclideanLin = QuantumInformation.pauliYOp i := by
  rw [siteY_def]; exact QuantumInformation.toEuclideanLin_pauliSiteY i

/-- Bridge from `siteZ i` to `QuantumInformation.pauliZOp i`. -/
theorem toEuclideanLin_siteZ (i : Fin n) :
    (siteZ i).toEuclideanLin = QuantumInformation.pauliZOp i := by
  rw [siteZ_def]; exact QuantumInformation.toEuclideanLin_pauliSiteZ i

/-- `siteX i` is unitary. -/
theorem siteX_mem_unitaryGroup (i : Fin n) : siteX i ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [siteX_def]; exact (QuantumInformation.pauliSiteX i).2

/-- `siteY i` is unitary. -/
theorem siteY_mem_unitaryGroup (i : Fin n) : siteY i ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [siteY_def]; exact (QuantumInformation.pauliSiteY i).2

/-- `siteZ i` is unitary. -/
theorem siteZ_mem_unitaryGroup (i : Fin n) : siteZ i ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [siteZ_def]; exact (QuantumInformation.pauliSiteZ i).2

/-- `siteX i` is Hermitian. -/
theorem siteX_isHermitian (i : Fin n) : (siteX i).IsHermitian := by
  rw [Matrix.IsHermitian, siteX_def, QuantumInformation.pauliSiteX_def,
    QuantumInformation.coe_pauliNUnitary, QuantumInformation.pauliNMat_conjTranspose, neg_zero]

/-- `siteY i` is Hermitian. -/
theorem siteY_isHermitian (i : Fin n) : (siteY i).IsHermitian := by
  rw [Matrix.IsHermitian, siteY_def, QuantumInformation.pauliSiteY_def,
    QuantumInformation.coe_pauliNUnitary, QuantumInformation.pauliNMat_conjTranspose, neg_zero]

/-- `siteZ i` is Hermitian. -/
theorem siteZ_isHermitian (i : Fin n) : (siteZ i).IsHermitian := by
  rw [Matrix.IsHermitian, siteZ_def, QuantumInformation.pauliSiteZ_def,
    QuantumInformation.coe_pauliNUnitary, QuantumInformation.pauliNMat_conjTranspose, neg_zero]

/-- Exact operator norm `‖siteX i‖ = 1`. -/
@[simp]
theorem norm_siteX (i : Fin n) : ‖siteX i‖ = 1 := by
  rw [siteX_def]; exact CStarRing.norm_coe_unitary (QuantumInformation.pauliSiteX i)

/-- Exact operator norm `‖siteY i‖ = 1`. -/
@[simp]
theorem norm_siteY (i : Fin n) : ‖siteY i‖ = 1 := by
  rw [siteY_def]; exact CStarRing.norm_coe_unitary (QuantumInformation.pauliSiteY i)

/-- Exact operator norm `‖siteZ i‖ = 1`. -/
@[simp]
theorem norm_siteZ (i : Fin n) : ‖siteZ i‖ = 1 := by
  rw [siteZ_def]; exact CStarRing.norm_coe_unitary (QuantumInformation.pauliSiteZ i)

/-- `siteX i * siteX i = 1`. -/
@[simp]
theorem siteX_mul_self (i : Fin n) : siteX i * siteX i = 1 := by
  have h := siteX_mem_unitaryGroup i
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (siteX_isHermitian i).eq] at h
  exact h

/-- `siteY i * siteY i = 1`. -/
@[simp]
theorem siteY_mul_self (i : Fin n) : siteY i * siteY i = 1 := by
  have h := siteY_mem_unitaryGroup i
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (siteY_isHermitian i).eq] at h
  exact h

/-- `siteZ i * siteZ i = 1`. -/
@[simp]
theorem siteZ_mul_self (i : Fin n) : siteZ i * siteZ i = 1 := by
  have h := siteZ_mem_unitaryGroup i
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (siteZ_isHermitian i).eq] at h
  exact h

/-- Product of `Z_i` over `i ∈ S ⊆ [n]` (`Z_S := ∏_{i ∈ S} Z_i`). -/
noncomputable def pauliZProd (S : Finset (Fin n)) : QubitMat n :=
  Matrix.diagonal fun x : Fin n → Bool ↦ ∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ)

/-- Definitional unfolding of `pauliZProd`. -/
theorem pauliZProd_def (S : Finset (Fin n)) :
    pauliZProd S =
      Matrix.diagonal fun x : Fin n → Bool ↦ ∏ i ∈ S, (QuantumInformation.bitSpin (x i) : ℂ) := by
  rw [pauliZProd]

/-- `pauliZProd S` is diagonal in the computational basis. -/
@[simp]
theorem pauliZProd_apply (S : Finset (Fin n)) (a b : Fin n → Bool) :
    pauliZProd S a b =
      if a = b then ∏ i ∈ S, (QuantumInformation.bitSpin (a i) : ℂ) else 0 := by
  rw [pauliZProd_def, Matrix.diagonal_apply]

/-- Total longitudinal field `∑_{i : Fin n} Z_i`. -/
noncomputable def totalZ (n : ℕ) : QubitMat n :=
  ∑ i : Fin n, siteZ i

/-- Definitional unfolding of `totalZ`. -/
theorem totalZ_def (n : ℕ) : totalZ n = ∑ i : Fin n, siteZ i := by
  rw [totalZ]

end PauliOps

/-! ### Lee-Yang Couplings, Hamiltonians, and Trotter Operators (`def:LY_Hamiltonians`) -/

/-- Coupling parameters for a single 2-qubit Heisenberg-type bond term
`-w^z Z_i Z_j + w^x X_i X_j + w^y Y_i Y_j + w^{xy} X_i Y_j + w^{yx} Y_i X_j`
(`eq:LY_Hamiltonians`). -/
@[ext]
structure TwoQubitCoupling where
  /-- Longitudinal Ising coupling $w^z_{ij}$. -/
  wz : ℝ
  /-- Transverse $XX$ coupling $w^x_{ij}$. -/
  wx : ℝ
  /-- Transverse $YY$ coupling $w^y_{ij}$. -/
  wy : ℝ
  /-- Cross $XY$ coupling $w^{xy}_{ij}$. -/
  wxy : ℝ
  /-- Cross $YX$ coupling $w^{yx}_{ij}$. -/
  wyx : ℝ

/-- The Lee-Yang condition (`eq:LY_condition`, `def:LY_Hamiltonians`) on a 2-qubit coupling:
`w^z ≥ (1/2) * √((w^x - w^y)² + (w^{xy} + w^{yx})²) + (1/2) * √((w^x + w^y)² + (w^{xy} - w^{yx})²)`.
-/
def IsLeeYang (c : TwoQubitCoupling) : Prop :=
  (1 / 2 : ℝ) * Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) +
    (1 / 2 : ℝ) * Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) ≤ c.wz

/-- Definitional unfolding of `IsLeeYang`. -/
theorem isLeeYang_def (c : TwoQubitCoupling) :
    IsLeeYang c = ((1 / 2 : ℝ) * Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) ≤ c.wz) := by
  rw [IsLeeYang]

/-- Logical characterization of `IsLeeYang`. -/
@[simp]
theorem isLeeYang_iff (c : TwoQubitCoupling) :
    IsLeeYang c ↔ (1 / 2 : ℝ) * Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) ≤ c.wz := by
  rw [isLeeYang_def]

/-- Any Lee-Yang coupling has nonnegative $w^z$. -/
theorem IsLeeYang.wz_nonneg {c : TwoQubitCoupling} (hc : IsLeeYang c) : 0 ≤ c.wz := by
  have h1 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((c.wx - c.wy) ^ 2 + (c.wxy + c.wyx) ^ 2) := by
    positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((c.wx + c.wy) ^ 2 + (c.wxy - c.wyx) ^ 2) := by
    positivity
  linarith [(isLeeYang_iff c).mp hc]

/-- A 2-local interaction bond acting on distinct qubits `site₁ ≠ site₂` (`eq:LY_Hamiltonians`). -/
@[ext]
structure TwoQubitBond (n : ℕ) where
  /-- First qubit index $i$. -/
  site₁ : Fin n
  /-- Second qubit index $j$. -/
  site₂ : Fin n
  /-- Distinctness condition $i \ne j$ for genuine 2-local Hermitian bonds. -/
  ne : site₁ ≠ site₂
  /-- Coupling parameters $(w^z, w^x, w^y, w^{xy}, w^{yx})$. -/
  coupling : TwoQubitCoupling

/-- An ordered list of 2-qubit bonds defining a 2-local Heisenberg-type Hamiltonian
$H = \sum_{ij} H_{ij}$ and Trotter factor ordering $L = \prod_{ij} e^{-\frac{\epsilon}{2} H_{ij}}$.
-/
@[ext]
structure TwoQubitSystem (n : ℕ) where
  /-- Ordered list of 2-local bonds. -/
  bonds : List (TwoQubitBond n)

/-- A 2-qubit system satisfies the Lee-Yang property (`def:LY_Hamiltonians`) when every bond
coupling satisfies `eq:LY_condition`. -/
def TwoQubitSystem.IsLeeYang {n : ℕ} (sys : TwoQubitSystem n) : Prop :=
  ∀ b ∈ sys.bonds, Papers.arxiv_2607_10765.IsLeeYang b.coupling

/-- Definitional unfolding of `TwoQubitSystem.IsLeeYang`. -/
theorem TwoQubitSystem.isLeeYang_def {n : ℕ} (sys : TwoQubitSystem n) :
    sys.IsLeeYang = ∀ b ∈ sys.bonds, Papers.arxiv_2607_10765.IsLeeYang b.coupling := by
  rw [TwoQubitSystem.IsLeeYang]

/-- Logical characterization of `TwoQubitSystem.IsLeeYang`. -/
@[simp]
theorem TwoQubitSystem.isLeeYang_iff {n : ℕ} (sys : TwoQubitSystem n) :
    sys.IsLeeYang ↔ ∀ b ∈ sys.bonds, Papers.arxiv_2607_10765.IsLeeYang b.coupling := by
  rw [TwoQubitSystem.isLeeYang_def]

/-- Canonical system constructor from an arbitrary all-pairs coupling matrix
`c : Fin n → Fin n → TwoQubitCoupling` summed over all distinct pairs `(i, j)` (`i ≠ j`). -/
def TwoQubitSystem.ofCouplingMatrix (n : ℕ) (c : Fin n → Fin n → TwoQubitCoupling) :
    TwoQubitSystem n where
  bonds :=
    ((List.finRange n).flatMap fun i ↦
      (List.finRange n).filterMap fun j ↦
        if hij : i ≠ j then some ⟨i, j, hij, c i j⟩ else none)

/-- If every off-diagonal coupling `c i j` (`i ≠ j`) is Lee-Yang, then
`TwoQubitSystem.ofCouplingMatrix n c` is Lee-Yang. -/
theorem TwoQubitSystem.isLeeYang_ofCouplingMatrix {n : ℕ}
    {c : Fin n → Fin n → TwoQubitCoupling}
    (hc : ∀ i j : Fin n, i ≠ j → Papers.arxiv_2607_10765.IsLeeYang (c i j)) :
    (TwoQubitSystem.ofCouplingMatrix n c).IsLeeYang := by
  intro b hb
  simp only [TwoQubitSystem.ofCouplingMatrix, List.mem_flatMap, List.mem_filterMap,
    List.mem_finRange, true_and] at hb
  rcases hb with ⟨i, j, hj⟩
  split_ifs at hj with hij
  · cases hj
    exact hc i j hij

section BondAndSystemOps

variable {n : ℕ}

/-- Transverse component of a bond Hamiltonian:
`w^x X_i X_j + w^y Y_i Y_j + w^{xy} X_i Y_j + w^{yx} Y_i X_j`. -/
noncomputable def bondTransverse (b : TwoQubitBond n) : QubitMat n :=
  (b.coupling.wx : ℂ) • (siteX b.site₁ * siteX b.site₂) +
    (b.coupling.wy : ℂ) • (siteY b.site₁ * siteY b.site₂) +
    (b.coupling.wxy : ℂ) • (siteX b.site₁ * siteY b.site₂) +
    (b.coupling.wyx : ℂ) • (siteY b.site₁ * siteX b.site₂)

/-- Definitional unfolding of `bondTransverse`. -/
theorem bondTransverse_def (b : TwoQubitBond n) :
    bondTransverse b =
      (b.coupling.wx : ℂ) • (siteX b.site₁ * siteX b.site₂) +
        (b.coupling.wy : ℂ) • (siteY b.site₁ * siteY b.site₂) +
        (b.coupling.wxy : ℂ) • (siteX b.site₁ * siteY b.site₂) +
        (b.coupling.wyx : ℂ) • (siteY b.site₁ * siteX b.site₂) := by
  rw [bondTransverse]

/-- Local 2-qubit bond Hamiltonian $H_{ij}$ (`eq:LY_Hamiltonians`). -/
noncomputable def bondHamiltonian (b : TwoQubitBond n) : QubitMat n :=
  -(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) + bondTransverse b

/-- Definitional unfolding of `bondHamiltonian`. -/
theorem bondHamiltonian_def (b : TwoQubitBond n) :
    bondHamiltonian b = -(b.coupling.wz : ℂ) • (siteZ b.site₁ * siteZ b.site₂) +
      (b.coupling.wx : ℂ) • (siteX b.site₁ * siteX b.site₂) +
      (b.coupling.wy : ℂ) • (siteY b.site₁ * siteY b.site₂) +
      (b.coupling.wxy : ℂ) • (siteX b.site₁ * siteY b.site₂) +
      (b.coupling.wyx : ℂ) • (siteY b.site₁ * siteX b.site₂) := by
  rw [bondHamiltonian, bondTransverse_def]
  abel

/-- Total coupling strength $W := \sum_{ij} w^z_{ij}$ (`eq:Gamma_def`). -/
def TwoQubitSystem.bondWeight (sys : TwoQubitSystem n) : ℝ :=
  (sys.bonds.map (fun b ↦ b.coupling.wz)).sum

/-- Definitional unfolding of `TwoQubitSystem.bondWeight`. -/
theorem TwoQubitSystem.bondWeight_def (sys : TwoQubitSystem n) :
    sys.bondWeight = (sys.bonds.map (fun b ↦ b.coupling.wz)).sum := by
  rw [TwoQubitSystem.bondWeight]

/-- For a Lee-Yang system, `0 ≤ W`. -/
theorem TwoQubitSystem.IsLeeYang.bondWeight_nonneg {sys : TwoQubitSystem n}
    (hsys : sys.IsLeeYang) : 0 ≤ sys.bondWeight := by
  rw [TwoQubitSystem.bondWeight_def]
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact (hsys b hb).wz_nonneg

/-- Norm upper bound $\Gamma := 3 W + n h$ (`eq:Gamma_def`). -/
def gammaBound (sys : TwoQubitSystem n) (h : ℝ) : ℝ :=
  3 * sys.bondWeight + (n : ℝ) * h

/-- Definitional unfolding of `gammaBound`. -/
theorem gammaBound_def (sys : TwoQubitSystem n) (h : ℝ) :
    gammaBound sys h = 3 * sys.bondWeight + (n : ℝ) * h := by
  rw [gammaBound]

/-- `gammaBound sys h` is nonnegative whenever `sys` is Lee-Yang and `0 ≤ h`. -/
theorem gammaBound_nonneg {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ gammaBound sys h := by
  rw [gammaBound_def]
  have hw := hsys.bondWeight_nonneg
  positivity

/-- Zero-field Hamiltonian $H = \sum_{ij} H_{ij}$ (`eq:LY_Hamiltonians`). -/
noncomputable def TwoQubitSystem.hamiltonian (sys : TwoQubitSystem n) : QubitMat n :=
  (sys.bonds.map bondHamiltonian).sum

/-- Definitional unfolding of `TwoQubitSystem.hamiltonian`. -/
theorem TwoQubitSystem.hamiltonian_def (sys : TwoQubitSystem n) :
    sys.hamiltonian = (sys.bonds.map bondHamiltonian).sum := by
  rw [TwoQubitSystem.hamiltonian]

/-- Lee-Yang Hamiltonian in a uniform longitudinal field: $H_h := H - h \sum_i Z_i$
(`eq:LY_with_field_Hamiltonian`). -/
noncomputable def fieldHamiltonian (sys : TwoQubitSystem n) (h : ℝ) : QubitMat n :=
  sys.hamiltonian - (h : ℂ) • totalZ n

/-- Definitional unfolding of `fieldHamiltonian`. -/
theorem fieldHamiltonian_def (sys : TwoQubitSystem n) (h : ℝ) :
    fieldHamiltonian sys h = sys.hamiltonian - (h : ℂ) • totalZ n := by
  rw [fieldHamiltonian]

/-- Local bond Trotter factor $e^{-(\epsilon/2) H_{ij}}$. -/
noncomputable def bondHalfStep (b : TwoQubitBond n) (ε : ℝ) : QubitMat n :=
  NormedSpace.exp (-(ε / 2 : ℂ) • bondHamiltonian b)

/-- Definitional unfolding of `bondHalfStep`. -/
theorem bondHalfStep_def (b : TwoQubitBond n) (ε : ℝ) :
    bondHalfStep b ε = NormedSpace.exp (-(ε / 2 : ℂ) • bondHamiltonian b) := by
  rw [bondHalfStep]

/-- Trotter half-step operator $L := \prod_{ij} e^{-(\epsilon/2) H_{ij}}$ (`eq:trotter_operator`).
-/
noncomputable def trotterHalfStep (sys : TwoQubitSystem n) (ε : ℝ) : QubitMat n :=
  (sys.bonds.map (fun b ↦ bondHalfStep b ε)).prod

/-- Definitional unfolding of `trotterHalfStep`. -/
theorem trotterHalfStep_def (sys : TwoQubitSystem n) (ε : ℝ) :
    trotterHalfStep sys ε = (sys.bonds.map (fun b ↦ bondHalfStep b ε)).prod := by
  rw [trotterHalfStep]

/-- Inverse of `trotterHalfStep sys ε`, obtained by reversing the bond order and negating `ε`. -/
noncomputable def trotterHalfStepInv (sys : TwoQubitSystem n) (ε : ℝ) : QubitMat n :=
  (sys.bonds.reverse.map (fun b ↦ bondHalfStep b (-ε))).prod

/-- Definitional unfolding of `trotterHalfStepInv`. -/
theorem trotterHalfStepInv_def (sys : TwoQubitSystem n) (ε : ℝ) :
    trotterHalfStepInv sys ε = (sys.bonds.reverse.map (fun b ↦ bondHalfStep b (-ε))).prod := by
  rw [trotterHalfStepInv]

end BondAndSystemOps

/-! ### Partition Functions, Trotter Steps, and Correlation Functions -/

section PartitionAndCorrelators

variable {n : ℕ}

/-- Layer diagonal operator $\prod_{i=1}^n (|0\rangle\langle 0|_i + y_i |1\rangle\langle 1|_i)$
on computational basis bitstrings `Fin n → Bool`. -/
noncomputable def diagLayerOp (y : Fin n → ℂ) : QubitMat n :=
  Matrix.diagonal fun x : Fin n → Bool ↦ ∏ i : Fin n, if x i then y i else 1

/-- Definitional unfolding of `diagLayerOp`. -/
theorem diagLayerOp_def (y : Fin n → ℂ) :
    diagLayerOp y =
      Matrix.diagonal fun x : Fin n → Bool ↦ ∏ i : Fin n, if x i then y i else 1 := by
  rw [diagLayerOp]

/-- Computational-basis entry of `diagLayerOp y`. -/
@[simp]
theorem diagLayerOp_apply (y : Fin n → ℂ) (a b : Fin n → Bool) :
    diagLayerOp y a b = if a = b then ∏ i : Fin n, if a i then y i else 1 else 0 := by
  rw [diagLayerOp_def, Matrix.diagonal_apply]

/-- Single-site diagonal projector $|0\rangle\langle 0|_i + y_i |1\rangle\langle 1|_i$. -/
noncomputable def siteDiagOp (i : Fin n) (y : ℂ) : QubitMat n :=
  Matrix.diagonal fun x : Fin n → Bool ↦ if x i then y else 1

/-- Definitional unfolding of `siteDiagOp`. -/
theorem siteDiagOp_def (i : Fin n) (y : ℂ) :
    siteDiagOp i y = Matrix.diagonal fun x : Fin n → Bool ↦ if x i then y else 1 := by
  rw [siteDiagOp]

/-- Trotterized partition function `Z_ε(y)` (`eq:Trotter_Z_expansion_1`):
`Tr [ ∏_{m ∈ Fin M} L (diagLayerOp (fun i ↦ y i m)) L† ]`. -/
noncomputable def trotterPartFn (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ)
    (y : Fin n → Fin M → ℂ) : ℂ :=
  let L := trotterHalfStep sys ε
  ((List.finRange M).map fun m ↦ L * diagLayerOp (fun i ↦ y i m) * Lᴴ).prod.trace

/-- Definitional unfolding of `trotterPartFn`. -/
theorem trotterPartFn_def (sys : TwoQubitSystem n) (ε : ℝ) (M : ℕ) (y : Fin n → Fin M → ℂ) :
    trotterPartFn sys ε M y =
      ((List.finRange M).map fun m ↦
        trotterHalfStep sys ε * diagLayerOp (fun i ↦ y i m) *
          (trotterHalfStep sys ε)ᴴ).prod.trace := by
  rw [trotterPartFn]

/-- Layer sign-flip reflection `σ_{m₀}` reversing `y_{i, m₀}` for `i ∈ S` (`lem:log_derivative`).
-/
def reflectionMask {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M) (y : Fin n → Fin M → ℂ) :
    Fin n → Fin M → ℂ :=
  fun i m ↦ if m = m₀ ∧ i ∈ S then -y i m else y i m

/-- Definitional unfolding of `reflectionMask`. -/
theorem reflectionMask_def {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M) (y : Fin n → Fin M → ℂ) :
    reflectionMask S m₀ y = fun i m ↦ if m = m₀ ∧ i ∈ S then -y i m else y i m := by
  ext i m; rw [reflectionMask]

/-- Evaluation of `reflectionMask` at coordinates `(i, m)`. -/
@[simp]
theorem reflectionMask_apply {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M)
    (y : Fin n → Fin M → ℂ) (i : Fin n) (m : Fin M) :
    reflectionMask S m₀ y i m = if m = m₀ ∧ i ∈ S then -y i m else y i m := by
  rw [reflectionMask_def]

/-- Exponential longitudinal field factor `exp (ε h ∑_j Z_j)`. -/
noncomputable def fieldStepOp (n : ℕ) (ε h : ℝ) : QubitMat n :=
  NormedSpace.exp ((ε * h : ℂ) • totalZ n)

/-- Definitional unfolding of `fieldStepOp`. -/
theorem fieldStepOp_def (n : ℕ) (ε h : ℝ) :
    fieldStepOp n ε h = NormedSpace.exp ((ε * h : ℂ) • totalZ n) := by
  rw [fieldStepOp]

/-- Single Trotter step `S_ε := L exp(ε h ∑_j Z_j) L†` (`eq:S_epsilon_def`). -/
noncomputable def trotterStep (sys : TwoQubitSystem n) (ε h : ℝ) : QubitMat n :=
  trotterHalfStep sys ε * fieldStepOp n ε h * (trotterHalfStep sys ε)ᴴ

/-- Definitional unfolding of `trotterStep`. -/
theorem trotterStep_def (sys : TwoQubitSystem n) (ε h : ℝ) :
    trotterStep sys ε h =
      trotterHalfStep sys ε * fieldStepOp n ε h * (trotterHalfStep sys ε)ᴴ := by
  rw [trotterStep]

/-- Inserted Trotter step `S_ε^(S) := L exp(ε h ∑_j Z_j) Z_S L†` (`eq:S_epsilon_def`). -/
noncomputable def trotterInsertStep (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) : QubitMat n :=
  trotterHalfStep sys ε * (fieldStepOp n ε h * pauliZProd S) * (trotterHalfStep sys ε)ᴴ

/-- Definitional unfolding of `trotterInsertStep`. -/
theorem trotterInsertStep_def (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ) :
    trotterInsertStep sys S ε h =
      trotterHalfStep sys ε * (fieldStepOp n ε h * pauliZProd S) * (trotterHalfStep sys ε)ᴴ := by
  rw [trotterInsertStep]

/-- Conjugated insertion operator `Ztilde_S := L Z_S L⁻¹` (`lem:one_step`). -/
noncomputable def conjPauliZProd (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε : ℝ) :
    QubitMat n :=
  trotterHalfStep sys ε * pauliZProd S * trotterHalfStepInv sys ε

/-- Definitional unfolding of `conjPauliZProd`. -/
theorem conjPauliZProd_def (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε : ℝ) :
    conjPauliZProd sys S ε = trotterHalfStep sys ε * pauliZProd S * trotterHalfStepInv sys ε := by
  rw [conjPauliZProd]

/-- Trotterized two-point connected correlation function `f_{S,ε}(k)`
(`eq:Trotter_two-point_correlation_function`). -/
noncomputable def trotterCorr (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) (M k : ℕ) : ℂ :=
  let Se := trotterStep sys ε h
  let SSe := trotterInsertStep sys S ε h
  (SSe * Se ^ (k - 1) * SSe * Se ^ (M - k - 1)).trace / (Se ^ M).trace -
    ((SSe * Se ^ (M - 1)).trace / (Se ^ M).trace) ^ 2

/-- Definitional unfolding of `trotterCorr`. -/
theorem trotterCorr_def (sys : TwoQubitSystem n) (S : Finset (Fin n)) (ε h : ℝ) (M k : ℕ) :
    trotterCorr sys S ε h M k =
      (trotterInsertStep sys S ε h * trotterStep sys ε h ^ (k - 1) *
        trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - k - 1)).trace /
        (trotterStep sys ε h ^ M).trace -
        ((trotterInsertStep sys S ε h * trotterStep sys ε h ^ (M - 1)).trace /
          (trotterStep sys ε h ^ M).trace) ^ 2 := by
  rw [trotterCorr]

/-- Trotterized one-insertion moment `G_{1,ε}` (`eq:moment_def`). -/
noncomputable def trotterMomentOne (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) (M : ℕ) : ℂ :=
  (conjPauliZProd sys S ε * trotterStep sys ε h ^ M).trace / (trotterStep sys ε h ^ M).trace

/-- Definitional unfolding of `trotterMomentOne`. -/
theorem trotterMomentOne_def (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) (M : ℕ) :
    trotterMomentOne sys S ε h M =
      (conjPauliZProd sys S ε * trotterStep sys ε h ^ M).trace /
        (trotterStep sys ε h ^ M).trace := by
  rw [trotterMomentOne]

/-- Trotterized two-insertion moment `G_{2,ε}(k)` (`eq:moment_def`). -/
noncomputable def trotterMomentTwo (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) (M k : ℕ) : ℂ :=
  (conjPauliZProd sys S ε * trotterStep sys ε h ^ k * conjPauliZProd sys S ε *
      trotterStep sys ε h ^ (M - k)).trace / (trotterStep sys ε h ^ M).trace

/-- Definitional unfolding of `trotterMomentTwo`. -/
theorem trotterMomentTwo_def (sys : TwoQubitSystem n) (S : Finset (Fin n))
    (ε h : ℝ) (M k : ℕ) :
    trotterMomentTwo sys S ε h M k =
      (conjPauliZProd sys S ε * trotterStep sys ε h ^ k * conjPauliZProd sys S ε *
        trotterStep sys ε h ^ (M - k)).trace / (trotterStep sys ε h ^ M).trace := by
  rw [trotterMomentTwo]

/-- Exact partition function `Z := Tr[exp(-β H_h)]` (`main.tex:95`). -/
noncomputable def partitionFn (sys : TwoQubitSystem n) (h β : ℝ) : ℂ :=
  (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h)).trace

/-- Definitional unfolding of `partitionFn`. -/
theorem partitionFn_def (sys : TwoQubitSystem n) (h β : ℝ) :
    partitionFn sys h β = (NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h)).trace := by
  rw [partitionFn]

/-- Thermal Gibbs state `ρ := Z⁻¹ • exp(-β H_h)` (`main.tex:95`). -/
noncomputable def thermalState (sys : TwoQubitSystem n) (h β : ℝ) : QubitMat n :=
  (partitionFn sys h β)⁻¹ • NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h)

/-- Definitional unfolding of `thermalState`. -/
theorem thermalState_def (sys : TwoQubitSystem n) (h β : ℝ) :
    thermalState sys h β =
      (partitionFn sys h β)⁻¹ • NormedSpace.exp (-(β : ℂ) • fieldHamiltonian sys h) := by
  rw [thermalState]

/-- Thermal expectation value `⟨A⟩_β := Tr[ρ A]` (`main.tex:106`). -/
noncomputable def exactExpectation (sys : TwoQubitSystem n) (h β : ℝ) (A : QubitMat n) : ℂ :=
  (thermalState sys h β * A).trace

/-- Definitional unfolding of `exactExpectation`. -/
theorem exactExpectation_def (sys : TwoQubitSystem n) (h β : ℝ) (A : QubitMat n) :
    exactExpectation sys h β A = (thermalState sys h β * A).trace := by
  rw [exactExpectation]

/-- Imaginary-time two-point function `⟨A(0) B(t)⟩_β := Tr[ρ A e^{-t H_h} B e^{t H_h}]`
(`eq:two_point_def`). -/
noncomputable def exactTwoPoint (sys : TwoQubitSystem n) (h β : ℝ)
    (A B : QubitMat n) (t : ℝ) : ℂ :=
  (thermalState sys h β * A * NormedSpace.exp (-(t : ℂ) • fieldHamiltonian sys h) *
    B * NormedSpace.exp ((t : ℂ) • fieldHamiltonian sys h)).trace

/-- Definitional unfolding of `exactTwoPoint`. -/
theorem exactTwoPoint_def (sys : TwoQubitSystem n) (h β : ℝ) (A B : QubitMat n) (t : ℝ) :
    exactTwoPoint sys h β A B t =
      (thermalState sys h β * A * NormedSpace.exp (-(t : ℂ) • fieldHamiltonian sys h) *
        B * NormedSpace.exp ((t : ℂ) • fieldHamiltonian sys h)).trace := by
  rw [exactTwoPoint]

/-- Exact connected two-point correlator `f_S(t) := ⟨Z_S(0) Z_S(t)⟩_β - ⟨Z_S⟩_β^2`
(`eq:fS_def`). -/
noncomputable def exactCorr (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n))
    (t : ℝ) : ℂ :=
  exactTwoPoint sys h β (pauliZProd S) (pauliZProd S) t -
    (exactExpectation sys h β (pauliZProd S)) ^ 2

/-- Definitional unfolding of `exactCorr`. -/
theorem exactCorr_def (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n)) (t : ℝ) :
    exactCorr sys h β S t =
      exactTwoPoint sys h β (pauliZProd S) (pauliZProd S) t -
        (exactExpectation sys h β (pauliZProd S)) ^ 2 := by
  rw [exactCorr]

/-- Exact one-insertion moment `G_1 := ⟨Z_S⟩_β` (`eq:moment_def`). -/
noncomputable def exactMomentOne (sys : TwoQubitSystem n) (h β : ℝ)
    (S : Finset (Fin n)) : ℂ :=
  exactExpectation sys h β (pauliZProd S)

/-- Definitional unfolding of `exactMomentOne`. -/
theorem exactMomentOne_def (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n)) :
    exactMomentOne sys h β S = exactExpectation sys h β (pauliZProd S) := by
  rw [exactMomentOne]

/-- Exact two-insertion moment `G_2(t) := ⟨Z_S(0) Z_S(t)⟩_β` (`eq:moment_def`). -/
noncomputable def exactMomentTwo (sys : TwoQubitSystem n) (h β : ℝ)
    (S : Finset (Fin n)) (t : ℝ) : ℂ :=
  exactTwoPoint sys h β (pauliZProd S) (pauliZProd S) t

/-- Definitional unfolding of `exactMomentTwo`. -/
theorem exactMomentTwo_def (sys : TwoQubitSystem n) (h β : ℝ) (S : Finset (Fin n)) (t : ℝ) :
    exactMomentTwo sys h β S t = exactTwoPoint sys h β (pauliZProd S) (pauliZProd S) t := by
  rw [exactMomentTwo]

/-- Constant `C_* := max n (6 β W)` (`lem:logZ_modulus`, `prop:fixed_eps`). -/
def constCStar (sys : TwoQubitSystem n) (β : ℝ) : ℝ :=
  max (n : ℝ) (6 * β * sys.bondWeight)

/-- Definitional unfolding of `constCStar`. -/
theorem constCStar_def (sys : TwoQubitSystem n) (β : ℝ) :
    constCStar sys β = max (n : ℝ) (6 * β * sys.bondWeight) := by
  rw [constCStar]

/-- Constant `C_T := 48 (β Γ^2 + W)` (`lem:trotter_compare`). -/
def constCT (sys : TwoQubitSystem n) (h β : ℝ) : ℝ :=
  48 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight)

/-- Definitional unfolding of `constCT`. -/
theorem constCT_def (sys : TwoQubitSystem n) (h β : ℝ) :
    constCT sys h β = 48 * (β * (gammaBound sys h) ^ 2 + sys.bondWeight) := by
  rw [constCT]

/-- Constant `G := 2 max{C_T, Γ, h, 1}` (`eq:G_K_def`). -/
def constG (sys : TwoQubitSystem n) (h β : ℝ) : ℝ :=
  2 * max (max (constCT sys h β) (gammaBound sys h)) (max h 1)

/-- Definitional unfolding of `constG`. -/
theorem constG_def (sys : TwoQubitSystem n) (h β : ℝ) :
    constG sys h β = 2 * max (max (constCT sys h β) (gammaBound sys h)) (max h 1) := by
  rw [constG]

/-- Constant `K := 256 C_* G / h + 2` (`eq:G_K_def`). -/
noncomputable def constK (sys : TwoQubitSystem n) (h β : ℝ) : ℝ :=
  256 * constCStar sys β * constG sys h β / h + 2

/-- Definitional unfolding of `constK`. -/
theorem constK_def (sys : TwoQubitSystem n) (h β : ℝ) :
    constK sys h β = 256 * constCStar sys β * constG sys h β / h + 2 := by
  rw [constK]

end PartitionAndCorrelators

end Papers.arxiv_2607_10765
