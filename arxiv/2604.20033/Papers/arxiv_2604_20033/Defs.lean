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

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Direct U(2) Approximation via Repeat-Until-Success Circuits

Core mathematical definitions and canonical carriers for Kliuchnikov, Brachter, and da Silva,
*Direct U(2) approximation via repeat-until-success circuits* (`arXiv:2604.20033`), Sections 2–3.

## Main definitions

* Pauli matrices (`pauliI`, `pauliX`, `pauliY`, `pauliZ`), `nQubitPauli`, and `IsClifford`
  (Section 2.1).
* Common single- and multi-qubit quantum gates (`gateS`, `gateT`, `gateSqrtT`, `gateSy`, `gateTy`,
  `gateH`, `gateG`, `controlledUnitary`, `controlledN`, `gateCT`, `gateCS`, `gateCH`, `gateCTy`,
  `gateCSy`, `gateCCSy`, `gateCCS`, `gateCCZ`) (Section 2.1, eqs. (2)–(3)).
* Vector-to-matrix Pauli correspondence `pauliVecToMatrix`, quaternion bridge `vecToQuat`, matrix
  inner product `matInner`, and Frobenius 2-norm `matFrobNorm` (Section 2.2, eqs. (4)–(6)).
* Matrix isometries `IsMatrixIsometry` and `IsRealMatrixIsometry` (Section 2.3).
* Repeat-until-success block isometries `rusBlockIsometry`, `IsRUSUnitary`, and
  `(p, ε)`-approximation circuits `IsApproxRUSCircuit` over `cliffordCSGroup` (Section 2.4,
  Figure 2.1, and Section 3.1).
* Gate-set rings (`gaussianDyadicSubring`, `sqrtTwoDyadicSubring`, `zetaEightSubring`,
  `zetaSixteenSubring`, `cosPiEightSubring`) from Table 2.1 (Section 2.5).
-/

public section

namespace Papers.arxiv_2604_20033

open Matrix Complex
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### Section 2.1: Common unitary matrices and Clifford unitaries -/

/-- The `2 × 2` identity Pauli matrix `I` (`main.tex` line 202). -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- The Pauli `X` matrix `[[0, 1], [1, 0]]`, defined via `TauCeti.pauli` (`main.tex` line 209). -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- The Pauli `Y` matrix `[[0, -i], [i, 0]]`, defined via `TauCeti.pauli` (`main.tex` line 216). -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- The Pauli `Z` matrix `[[1, 0], [0, -1]]`, defined via `TauCeti.pauli` (`main.tex` line 223). -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Indexing the four single-qubit Pauli matrices `{I, X, Y, Z}` by `Fin 4`. -/
def pauliByIndex : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

@[simp]
theorem pauliByIndex_zero : pauliByIndex 0 = pauliI := by rfl

@[simp]
theorem pauliByIndex_one : pauliByIndex 1 = pauliX := by rfl

@[simp]
theorem pauliByIndex_two : pauliByIndex 2 = pauliY := by rfl

@[simp]
theorem pauliByIndex_three : pauliByIndex 3 = pauliZ := by rfl

/-- `pauliI` is the `2 × 2` identity matrix. -/
theorem pauliI_eq : pauliI = 1 := by rfl

/-- `pauliX` equals `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliX_eq : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl

/-- `pauliY` equals `TauCeti.pauli ![0, 1, 0]`. -/
theorem pauliY_eq : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl

/-- `pauliZ` equals `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliZ_eq : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Entrywise formula for `pauliI`. -/
theorem pauliI_apply (i j : Fin 2) : pauliI i j = if i = j then 1 else 0 := by
  simp [pauliI, Matrix.one_apply]

/-- Entrywise formula for `pauliX`. -/
theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]

/-- Entrywise formula for `pauliY`. -/
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [pauliY, TauCeti.pauli_apply]

/-- Entrywise formula for `pauliZ`. -/
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]

/-- The `n`-qubit tensor product `P_0 ⊗ ⋯ ⊗ P_{n-1}` of Pauli matrices (`main.tex` line 233). -/
def nQubitPauli (n : ℕ) (p : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, pauliByIndex (p i) (x i) (y i)

/-- Entrywise formula for an `n`-qubit Pauli tensor product. -/
theorem nQubitPauli_apply (n : ℕ) (p : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    nQubitPauli n p x y = ∏ i : Fin n, pauliByIndex (p i) (x i) (y i) := by rfl

/-- An `n`-qubit unitary `C` is a Clifford unitary if it conjugates every `n`-qubit Pauli tensor
product to a signed `n`-qubit Pauli tensor product:
`C {I, X, Y, Z}^{⊗n} C† ⊆ ±{I, X, Y, Z}^{⊗n}` (`main.tex` lines 231–234). -/
def IsClifford (n : ℕ) (C : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) : Prop :=
  C ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
    ∀ p : Fin n → Fin 4, ∃ (s : Bool) (q : Fin n → Fin 4),
      C * nQubitPauli n p * Cᴴ = (if s then (1 : ℂ) else -1) • nQubitPauli n q

/-- Characterization of `IsClifford` by unitarity and signed Pauli conjugation. -/
theorem isClifford_iff (n : ℕ) (C : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    IsClifford n C ↔
      C ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
        ∀ p : Fin n → Fin 4, ∃ (s : Bool) (q : Fin n → Fin 4),
          C * nQubitPauli n p * Cᴴ = (if s then (1 : ℂ) else -1) • nQubitPauli n q := by rfl

/-- Every Clifford matrix is unitary. -/
theorem IsClifford.mem_unitaryGroup {n : ℕ} {C : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hC : IsClifford n C) : C ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  hC.1

/-- Every Clifford matrix conjugates every `n`-qubit Pauli to a signed `n`-qubit Pauli. -/
theorem IsClifford.conj_pauli {n : ℕ} {C : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hC : IsClifford n C) (p : Fin n → Fin 4) :
    ∃ (s : Bool) (q : Fin n → Fin 4),
      C * nQubitPauli n p * Cᴴ = (if s then (1 : ℂ) else -1) • nQubitPauli n q :=
  hC.2 p

/-- Principal `m`-th root of unity `ζ_m = exp(2πi / m)` (`main.tex` line 455). -/
noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / (m : ℂ)))

/-- Formula for `zeta m`. -/
theorem zeta_eq_exp (m : ℕ) : zeta m = Complex.exp (Complex.I * (2 * Real.pi / (m : ℂ))) := by rfl

/-- The phase gate `S = diag(1, i)` (`main.tex` eq. `eq:common-complex`, line 238). -/
def gateS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.I]

/-- Entrywise formula for `gateS`. -/
theorem gateS_apply (i j : Fin 2) :
    gateS i j = if i = j then (if i = 0 then 1 else Complex.I) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gateS]

/-- The `T` gate `diag(1, ζ_8)` (`main.tex` eq. `eq:common-complex`, line 241). -/
noncomputable def gateT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, zeta 8]

/-- Entrywise formula for `gateT`. -/
theorem gateT_apply (i j : Fin 2) :
    gateT i j = if i = j then (if i = 0 then 1 else zeta 8) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gateT]

/-- The `√T` gate `diag(1, ζ_16)` (`main.tex` eq. `eq:common-complex`, line 244). -/
noncomputable def gateSqrtT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, zeta 16]

/-- Entrywise formula for `gateSqrtT`. -/
theorem gateSqrtT_apply (i j : Fin 2) :
    gateSqrtT i j = if i = j then (if i = 0 then 1 else zeta 16) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [gateSqrtT]

/-- The real orthogonal `S_y` rotation by `π/4` (`main.tex` eq. `eq:common-real`, line 252). -/
noncomputable def gateSy : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos (Real.pi / 4)
    | 0, 1 => -Real.sin (Real.pi / 4)
    | 1, 0 => Real.sin (Real.pi / 4)
    | 1, 1 => Real.cos (Real.pi / 4)

/-- Entrywise formula for `gateSy`. -/
theorem gateSy_apply (i j : Fin 2) :
    gateSy i j =
      if i = j then Real.cos (Real.pi / 4)
      else if i = 0 then -Real.sin (Real.pi / 4) else Real.sin (Real.pi / 4) := by
  fin_cases i <;> fin_cases j <;> simp [gateSy]

/-- The real orthogonal `T_y` rotation by `π/8` (`main.tex` eq. `eq:common-real`, line 255). -/
noncomputable def gateTy : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos (Real.pi / 8)
    | 0, 1 => -Real.sin (Real.pi / 8)
    | 1, 0 => Real.sin (Real.pi / 8)
    | 1, 1 => Real.cos (Real.pi / 8)

/-- Entrywise formula for `gateTy`. -/
theorem gateTy_apply (i j : Fin 2) :
    gateTy i j =
      if i = j then Real.cos (Real.pi / 8)
      else if i = 0 then -Real.sin (Real.pi / 8) else Real.sin (Real.pi / 8) := by
  fin_cases i <;> fin_cases j <;> simp [gateTy]

/-- The real Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`
(`main.tex` eq. `eq:common-real`, line 258). -/
noncomputable def gateH : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1

/-- Entrywise formula for `gateH`. -/
theorem gateH_apply (i j : Fin 2) :
    gateH i j = (Real.sqrt 2)⁻¹ * if i = 1 ∧ j = 1 then (-1 : ℝ) else 1 := by
  simp [gateH]

/-- Complexified `S_y` gate as a `2 × 2` complex matrix. -/
noncomputable def gateSyC : Matrix (Fin 2) (Fin 2) ℂ :=
  gateSy.map Complex.ofReal

/-- Equation relating `gateSyC` to `gateSy`. -/
theorem gateSyC_eq : gateSyC = gateSy.map Complex.ofReal := by rfl

/-- Entrywise formula for `gateSyC`. -/
theorem gateSyC_apply (i j : Fin 2) : gateSyC i j = (gateSy i j : ℂ) := by rfl

/-- Complexified `T_y` gate as a `2 × 2` complex matrix. -/
noncomputable def gateTyC : Matrix (Fin 2) (Fin 2) ℂ :=
  gateTy.map Complex.ofReal

/-- Equation relating `gateTyC` to `gateTy`. -/
theorem gateTyC_eq : gateTyC = gateTy.map Complex.ofReal := by rfl

/-- Entrywise formula for `gateTyC`. -/
theorem gateTyC_apply (i j : Fin 2) : gateTyC i j = (gateTy i j : ℂ) := by rfl

/-- Complexified Hadamard gate `H` as a `2 × 2` complex matrix. -/
noncomputable def gateHC : Matrix (Fin 2) (Fin 2) ℂ :=
  gateH.map Complex.ofReal

/-- Equation relating `gateHC` to `gateH`. -/
theorem gateHC_eq : gateHC = gateH.map Complex.ofReal := by rfl

/-- Entrywise formula for `gateHC`. -/
theorem gateHC_apply (i j : Fin 2) : gateHC i j = (gateH i j : ℂ) := by rfl

/-- The Gaussian-dyadic phased Hadamard gate `G = (1 + i)⁻¹ [[1, 1], [1, -1]] = e^{-iπ/4} H`,
a Clifford unitary with entries in `ℤ[i, 1/(1+i)]`. -/
noncomputable def gateG : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + Complex.I)⁻¹ • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1

/-- Entrywise formula for `gateG`. -/
theorem gateG_apply (i j : Fin 2) :
    gateG i j = (1 + Complex.I)⁻¹ * if i = 1 ∧ j = 1 then (-1 : ℂ) else 1 := by
  simp [gateG]

/-- Computational-basis projector `(I + Z)/2 = |0⟩⟨0|` (`main.tex` line 266). -/
noncomputable def projZero : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (pauliI + pauliZ)

/-- Computational-basis projector `(I - Z)/2 = |1⟩⟨1|` (`main.tex` line 266). -/
noncomputable def projOne : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (pauliI - pauliZ)

/-- Entrywise formula for `projZero`. -/
theorem projZero_apply (i j : Fin 2) :
    projZero i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projZero, pauliI_apply, pauliZ_apply]
  ring

/-- Entrywise formula for `projOne`. -/
theorem projOne_apply (i j : Fin 2) :
    projOne i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projOne, pauliI_apply, pauliZ_apply]
  ring

/-- Controlled-`U` matrix `CU = ((I + Z)/2) ⊗ I + ((I - Z)/2) ⊗ U` (`main.tex` line 266). -/
noncomputable def controlledUnitary {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  projZero ⊗ₖ (1 : Matrix ι ι ℂ) + projOne ⊗ₖ U

/-- Entrywise formula for `controlledUnitary`. -/
theorem controlledUnitary_apply {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ)
    (a c : Fin 2) (b d : ι) :
    controlledUnitary U (a, b) (c, d) =
      if a = 0 ∧ c = 0 then (if b = d then 1 else 0)
      else if a = 1 ∧ c = 1 then U b d else 0 := by
  change projZero a c * (1 : Matrix ι ι ℂ) b d + projOne a c * U b d = _
  rw [projZero_apply, projOne_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases c <;> simp

/-- Equivalence between `Fin 1 → Fin 2` and `Fin 2`. -/
def oneQubitEquiv : (Fin 1 → Fin 2) ≃ Fin 2 where
  toFun f := f 0
  invFun b _ := b
  left_inv f := by ext i; fin_cases i; rfl
  right_inv _ := rfl

@[simp]
theorem oneQubitEquiv_apply (f : Fin 1 → Fin 2) : oneQubitEquiv f = f 0 := by rfl

@[simp]
theorem oneQubitEquiv_symm_apply (b : Fin 2) (i : Fin 1) : oneQubitEquiv.symm b i = b := by rfl

/-- Splitting an `(n + 1)`-qubit bitstring into control qubit `0` and the remaining `n` qubits. -/
def qubitSplitEquiv (n : ℕ) : (Fin (n + 1) → Fin 2) ≃ Fin 2 × (Fin n → Fin 2) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv f := by
    ext i
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

@[simp]
theorem qubitSplitEquiv_apply (n : ℕ) (f : Fin (n + 1) → Fin 2) :
    qubitSplitEquiv n f = (f 0, fun i ↦ f i.succ) := by rfl

/-- Equivalence between 2-qubit states `Fin 2 → Fin 2` and `Fin 2 × Fin 2`. -/
def twoQubitEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1)
  invFun p i := match i with | 0 => p.1 | 1 => p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

@[simp]
theorem twoQubitEquiv_apply (f : Fin 2 → Fin 2) : twoQubitEquiv f = (f 0, f 1) := by rfl

@[simp]
theorem twoQubitEquiv_symm_apply_zero (p : Fin 2 × Fin 2) :
    twoQubitEquiv.symm p 0 = p.1 := by rfl

@[simp]
theorem twoQubitEquiv_symm_apply_one (p : Fin 2 × Fin 2) :
    twoQubitEquiv.symm p 1 = p.2 := by rfl

/-- Equivalence between `(Fin 1 → Fin 2) × Fin 2` and `Fin 2 → Fin 2`. -/
def ancOneMainEquiv : (Fin 1 → Fin 2) × Fin 2 ≃ (Fin 2 → Fin 2) :=
  (Equiv.prodCongr oneQubitEquiv (Equiv.refl (Fin 2))).trans twoQubitEquiv.symm

@[simp]
theorem ancOneMainEquiv_apply_zero (p : (Fin 1 → Fin 2) × Fin 2) :
    ancOneMainEquiv p 0 = p.1 0 := by rfl

@[simp]
theorem ancOneMainEquiv_apply_one (p : (Fin 1 → Fin 2) × Fin 2) :
    ancOneMainEquiv p 1 = p.2 := by rfl

/-- Lift a single-qubit matrix `U : Matrix (Fin 2) (Fin 2) ℂ` to `Fin 1 → Fin 2`. -/
def toOneQubit (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  U.submatrix oneQubitEquiv oneQubitEquiv

/-- Equation relating `toOneQubit` to `Matrix.submatrix`. -/
theorem toOneQubit_eq (U : Matrix (Fin 2) (Fin 2) ℂ) :
    toOneQubit U = U.submatrix oneQubitEquiv oneQubitEquiv := by rfl

/-- Entrywise formula for `toOneQubit`. -/
theorem toOneQubit_apply (U : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 1 → Fin 2) :
    toOneQubit U x y = U (x 0) (y 0) := by rfl

/-- Controlled-`U` on `n + 1` qubits indexed by `Fin (n + 1) → Fin 2` (`main.tex` line 266). -/
noncomputable def controlledN {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  (controlledUnitary U).submatrix (qubitSplitEquiv n) (qubitSplitEquiv n)

/-- Equation relating `controlledN` to `controlledUnitary` via `qubitSplitEquiv`. -/
theorem controlledN_eq {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    controlledN U = (controlledUnitary U).submatrix (qubitSplitEquiv n) (qubitSplitEquiv n) := by
  rfl

/-- Entrywise formula for `controlledN`. -/
theorem controlledN_apply {n : ℕ} (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x y : Fin (n + 1) → Fin 2) :
    controlledN U x y =
      if x 0 = 0 ∧ y 0 = 0 then
        (if (fun i : Fin n ↦ x i.succ) = (fun i : Fin n ↦ y i.succ) then 1 else 0)
      else if x 0 = 1 ∧ y 0 = 1 then
        U (fun i : Fin n ↦ x i.succ) (fun i : Fin n ↦ y i.succ)
      else 0 := by
  exact controlledUnitary_apply U (x 0) (y 0) (fun i ↦ x i.succ) (fun i ↦ y i.succ)

/-- Controlled-`T` two-qubit gate (`main.tex` line 268). -/
noncomputable def gateCT : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit gateT)

/-- Controlled-`S` two-qubit gate (`main.tex` line 268). -/
noncomputable def gateCS : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit gateS)

/-- Controlled-`H` two-qubit gate (`main.tex` line 268). -/
noncomputable def gateCH : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit gateHC)

/-- Controlled-`T_y` two-qubit gate (`main.tex` line 269). -/
noncomputable def gateCTy : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit gateTyC)

/-- Controlled-`S_y` two-qubit gate (`main.tex` line 269). -/
noncomputable def gateCSy : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit gateSyC)

/-- Controlled-`Z` two-qubit gate. -/
noncomputable def gateCZ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit pauliZ)

/-- Controlled-`X` (`CNOT`) two-qubit gate. -/
noncomputable def gateCNOT : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  controlledN (toOneQubit pauliX)

/-- Doubly controlled `S_y` three-qubit gate (`main.tex` line 269). -/
noncomputable def gateCCSy : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  controlledN gateCSy

/-- Doubly controlled `S` three-qubit gate (`main.tex` line 269). -/
noncomputable def gateCCS : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  controlledN gateCS

/-- Doubly controlled `Z` (`CCZ`) three-qubit gate (`main.tex` line 269). -/
noncomputable def gateCCZ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  controlledN gateCZ

/-- Equation for `gateCT`. -/
theorem gateCT_eq : gateCT = controlledN (toOneQubit gateT) := by rfl

/-- Equation for `gateCH`. -/
theorem gateCH_eq : gateCH = controlledN (toOneQubit gateHC) := by rfl

/-- Equation for `gateCTy`. -/
theorem gateCTy_eq : gateCTy = controlledN (toOneQubit gateTyC) := by rfl

/-- Equation for `gateCSy`. -/
theorem gateCSy_eq : gateCSy = controlledN (toOneQubit gateSyC) := by rfl

/-- Equation for `gateCZ`. -/
theorem gateCZ_eq : gateCZ = controlledN (toOneQubit pauliZ) := by rfl

/-- Equation for `gateCNOT`. -/
theorem gateCNOT_eq : gateCNOT = controlledN (toOneQubit pauliX) := by rfl

/-- Equation for `gateCCSy`. -/
theorem gateCCSy_eq : gateCCSy = controlledN gateCSy := by rfl

/-- Equation for `gateCCS`. -/
theorem gateCCS_eq : gateCCS = controlledN gateCS := by rfl

/-- Equation for `gateCCZ`. -/
theorem gateCCZ_eq : gateCCZ = controlledN gateCZ := by rfl

/-- Entrywise formula for `gateCS`. -/
theorem gateCS_apply (x y : Fin 2 → Fin 2) :
    gateCS x y =
      if x = y then (if x 0 = 1 ∧ x 1 = 1 then Complex.I else 1) else 0 := by
  rw [gateCS, controlledN_apply]
  have hx : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
  have h1 : (fun i : Fin 1 ↦ x i.succ) = (fun i : Fin 1 ↦ y i.succ) ↔ x 1 = y 1 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; fin_cases i; exact h
  simp only [hx, h1, toOneQubit_apply, gateS_apply]
  change (if x 0 = 0 ∧ y 0 = 0 then if x 1 = y 1 then 1 else 0
    else if x 0 = 1 ∧ y 0 = 1 then if x 1 = y 1 then if x 1 = 0 then 1 else I else 0 else 0) =
    if x 0 = y 0 ∧ x 1 = y 1 then if x 0 = 1 ∧ x 1 = 1 then I else 1 else 0
  generalize x 0 = a0
  generalize x 1 = a1
  generalize y 0 = b0
  generalize y 1 = b1
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp

/-- `gateCS` is a 2-qubit unitary matrix. -/
theorem gateCS_mem_unitaryGroup : gateCS ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, gateCS_apply, ite_true]
    by_cases hxy : x = y
    · subst hxy
      by_cases h1 : x 0 = 1 ∧ x 1 = 1 <;> simp [h1]
    · simp [hxy, Ne.symm hxy]
  · intro z _ hzx
    simp [gateCS_apply, Ne.symm hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- `gateCS` bundled as an element of `Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ`. -/
noncomputable def gateCSUnitary : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  ⟨gateCS, gateCS_mem_unitaryGroup⟩

@[simp]
theorem coe_gateCSUnitary :
    (gateCSUnitary : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) = gateCS := by
  rfl

/-- The subgroup of 2-qubit unitaries generated by 2-qubit Clifford unitaries and `CS`
(`main.tex` Section 3.1, line 478). -/
noncomputable def cliffordCSGroup : Subgroup (Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :=
  Subgroup.closure ({U | IsClifford 2 (U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)} ∪
    {gateCSUnitary})

/-- Any 2-qubit Clifford unitary belongs to `cliffordCSGroup`. -/
theorem mem_cliffordCSGroup_of_isClifford (U : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ)
    (hU : IsClifford 2 U.1) : U ∈ cliffordCSGroup :=
  Subgroup.subset_closure (Or.inl hU)

/-- `gateCSUnitary` belongs to `cliffordCSGroup`. -/
theorem gateCSUnitary_mem_cliffordCSGroup : gateCSUnitary ∈ cliffordCSGroup :=
  Subgroup.subset_closure (Or.inr rfl)

/-! ### Section 2.2: Vector-to-matrix Pauli correspondence and Frobenius norm -/

/-- The quaternion `⟨u_I, u_Z, u_Y, u_X⟩ ∈ ℍ[ℝ]` corresponding to a real 4-vector
`u = (u_I, u_X, u_Y, u_Z)` under `Quaternion.toComplexMatrix`
(`main.tex` eq. `eq:vector-matrix`). -/
def vecToQuat (u : EuclideanSpace ℝ (Fin 4)) : Quaternion ℝ :=
  ⟨u.ofLp 0, u.ofLp 3, u.ofLp 2, u.ofLp 1⟩

@[simp]
theorem vecToQuat_re (u : EuclideanSpace ℝ (Fin 4)) : (vecToQuat u).re = u.ofLp 0 := by rfl

@[simp]
theorem vecToQuat_imI (u : EuclideanSpace ℝ (Fin 4)) : (vecToQuat u).imI = u.ofLp 3 := by rfl

@[simp]
theorem vecToQuat_imJ (u : EuclideanSpace ℝ (Fin 4)) : (vecToQuat u).imJ = u.ofLp 2 := by rfl

@[simp]
theorem vecToQuat_imK (u : EuclideanSpace ℝ (Fin 4)) : (vecToQuat u).imK = u.ofLp 1 := by rfl

/-- The real-linear map sending `u = (u_I, u_X, u_Y, u_Z) ∈ ℝ⁴` to the `2 × 2` complex matrix
`U = u_I · I + u_X · i X + u_Y · i Y + u_Z · i Z`
(`main.tex` eq. `eq:vector-matrix`, line 276). -/
noncomputable def pauliVecToMatrix :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun u :=
    (u.ofLp 0 : ℂ) • pauliI + (u.ofLp 1 : ℂ) • (Complex.I • pauliX) +
      (u.ofLp 2 : ℂ) • (Complex.I • pauliY) + (u.ofLp 3 : ℂ) • (Complex.I • pauliZ)
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliI_apply, pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring
  map_smul' c u := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliI_apply, pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

/-- Formula expressing `pauliVecToMatrix u` directly via Pauli matrices (`eq:vector-matrix`). -/
theorem pauliVecToMatrix_eq_pauli_comb (u : EuclideanSpace ℝ (Fin 4)) :
    pauliVecToMatrix u =
      (u.ofLp 0 : ℂ) • pauliI + (u.ofLp 1 : ℂ) • (Complex.I • pauliX) +
        (u.ofLp 2 : ℂ) • (Complex.I • pauliY) + (u.ofLp 3 : ℂ) • (Complex.I • pauliZ) := by rfl

/-- `pauliVecToMatrix u` coincides with `Quaternion.toComplexMatrix (vecToQuat u)`. -/
theorem pauliVecToMatrix_eq_toComplexMatrix (u : EuclideanSpace ℝ (Fin 4)) :
    pauliVecToMatrix u = Quaternion.toComplexMatrix (vecToQuat u) := by
  rw [Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliVecToMatrix_eq_pauli_comb, pauliI_apply, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring

/-- Embed an integer 4-vector `u ∈ ℤ⁴` into `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def intVecToEuc (u : Fin 4 → ℤ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i ↦ (u i : ℝ)

@[simp]
theorem intVecToEuc_apply (u : Fin 4 → ℤ) (i : Fin 4) :
    (intVecToEuc u).ofLp i = (u i : ℝ) := by rfl

/-- The standard matrix inner product `⟨U, V⟩ = Tr(U V†)` (`main.tex` eq. `eq:matrix-ip-norm`,
line 285). -/
def matInner {n : Type*} [Fintype n] (U V : Matrix n n ℂ) : ℂ :=
  (U * Vᴴ).trace

/-- Explicit formula `matInner U V = (U * Vᴴ).trace`. -/
theorem matInner_eq_trace {n : Type*} [Fintype n] (U V : Matrix n n ℂ) :
    matInner U V = (U * Vᴴ).trace := by rfl

/-- The matrix 2-norm (Frobenius norm) `‖U‖₂ = √(Re ⟨U, U⟩)` (`main.tex` eq. `eq:matrix-ip-norm`,
line 285). -/
noncomputable def matFrobNorm {n : Type*} [Fintype n] (U : Matrix n n ℂ) : ℝ :=
  Real.sqrt (matInner U U).re

/-- Explicit square-root formula for `matFrobNorm`. -/
theorem matFrobNorm_eq_sqrt {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    matFrobNorm U = Real.sqrt (matInner U U).re := by rfl

/-- `matFrobNorm U` is nonnegative. -/
theorem matFrobNorm_nonneg {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    0 ≤ matFrobNorm U :=
  Real.sqrt_nonneg _

/-- `matFrobNorm U` agrees identically with the Frobenius norm `‖U‖` from
`TauCeti.Analysis.Matrix.Frobenius`. -/
theorem matFrobNorm_eq_frobenius_norm {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    matFrobNorm U = ‖U‖ := by
  have h1 : (matInner U U).re = ∑ i, ∑ j, ‖U i j‖ ^ 2 :=
    Matrix.re_trace_mul_conjTranspose_self U
  have h2 : ‖U‖ ^ 2 = ∑ i, ∑ j, ‖U i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Complex.normSq_eq_norm_sq]
  rw [matFrobNorm, h1, ← h2, Real.sqrt_sq (norm_nonneg U)]

/-! ### Section 2.3: Matrix isometries -/

/-- A complex `m × k` matrix `V` is an isometry if `V† V = I_k`, equivalently its columns are
orthonormal (`main.tex` Section 2.3, line 294). -/
def IsMatrixIsometry {m k : Type*} [Fintype m] [DecidableEq k] (V : Matrix m k ℂ) : Prop :=
  Vᴴ * V = 1

/-- Characterization of `IsMatrixIsometry`. -/
theorem isMatrixIsometry_iff {m k : Type*} [Fintype m] [DecidableEq k] (V : Matrix m k ℂ) :
    IsMatrixIsometry V ↔ Vᴴ * V = 1 := by rfl

/-- A real `m × k` matrix `V` is an isometry if `Vᵀ V = I_k`. -/
def IsRealMatrixIsometry {m k : Type*} [Fintype m] [DecidableEq k] (V : Matrix m k ℝ) : Prop :=
  Vᵀ * V = 1

/-- Characterization of `IsRealMatrixIsometry`. -/
theorem isRealMatrixIsometry_iff {m k : Type*} [Fintype m] [DecidableEq k] (V : Matrix m k ℝ) :
    IsRealMatrixIsometry V ↔ Vᵀ * V = 1 := by rfl

/-! ### Section 2.4 & 3.1: Repeat-until-success circuits -/

/-- The `m`-ancilla all-zero outcome `0^m ∈ (Fin m → Fin 2)`. -/
def ancZero (m : ℕ) : Fin m → Fin 2 := fun _ ↦ 0

@[simp]
theorem ancZero_apply (m : ℕ) (i : Fin m) : ancZero m i = 0 := by rfl

/-- The `2^{m+1} × 2` block isometry `[α_0 R_0; α_1 R_1; ...; α_l R_l]` appearing as the first
two columns of a repeat-until-success unitary `W` (`main.tex` Figure 2.1(b), lines 390–403). -/
def rusBlockIsometry {m : ℕ} (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix ((Fin m → Fin 2) × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun ⟨j, r⟩ c ↦ α j * (R j : Matrix (Fin 2) (Fin 2) ℂ) r c

/-- Entrywise formula for `rusBlockIsometry`. -/
theorem rusBlockIsometry_apply {m : ℕ} (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (j : Fin m → Fin 2) (r c : Fin 2) :
    rusBlockIsometry α R (j, r) c = α j * (R j : Matrix (Fin 2) (Fin 2) ℂ) r c := by rfl

/-- Predicate that a unitary `W` on `m` ancilla qubits and `1` main qubit has first two columns
(the `|0⟩^{⊗m}` ancilla-input block) equal to `V` (`main.tex` lines 390–403, 419–421). -/
def HasRUSFirstTwoColumns {m : ℕ}
    (W : Matrix ((Fin m → Fin 2) × Fin 2) ((Fin m → Fin 2) × Fin 2) ℂ)
    (V : Matrix ((Fin m → Fin 2) × Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (j : Fin m → Fin 2) (r c : Fin 2), W (j, r) (ancZero m, c) = V (j, r) c

/-- Characterization of `HasRUSFirstTwoColumns`. -/
theorem hasRUSFirstTwoColumns_iff {m : ℕ}
    (W : Matrix ((Fin m → Fin 2) × Fin 2) ((Fin m → Fin 2) × Fin 2) ℂ)
    (V : Matrix ((Fin m → Fin 2) × Fin 2) (Fin 2) ℂ) :
    HasRUSFirstTwoColumns W V ↔
      ∀ (j : Fin m → Fin 2) (r c : Fin 2), W (j, r) (ancZero m, c) = V (j, r) c := by rfl

/-- A unitary `W` on `m` ancilla qubits and `1` main qubit is a repeat-until-success unitary with
amplitudes `α` and single-qubit unitaries `R` when `∑ j, ‖α j‖^2 = 1` and its first two columns
are `rusBlockIsometry α R` (`main.tex` Figure 2.1, lines 390–411). -/
def IsRUSUnitary {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ) : Prop :=
  (∑ j : Fin m → Fin 2, ‖α j‖ ^ 2 = 1) ∧
    HasRUSFirstTwoColumns W.1 (rusBlockIsometry α R)

/-- Characterization of `IsRUSUnitary`. -/
theorem isRUSUnitary_iff {m : ℕ}
    (W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ)
    (α : (Fin m → Fin 2) → ℂ)
    (R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ) :
    IsRUSUnitary W α R ↔
      (∑ j : Fin m → Fin 2, ‖α j‖ ^ 2 = 1) ∧
        HasRUSFirstTwoColumns W.1 (rusBlockIsometry α R) := by rfl

/-- Reindex a unitary matrix along an equivalence of index types. -/
def reindexUnitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (W : Matrix.unitaryGroup κ ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨W.1.submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hW := Matrix.mem_unitaryGroup_iff.mp W.2
    ext a b
    have hmul : (W.1.submatrix e e * star (W.1.submatrix e e)) a b =
        (W.1 * star W.1) (e a) (e b) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hmul, hW, Matrix.one_apply, Matrix.one_apply]
    simp only [e.apply_eq_iff_eq]⟩

/-- Entrywise formula for `reindexUnitary`. -/
theorem reindexUnitary_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (W : Matrix.unitaryGroup κ ℂ) (a b : ι) :
    (reindexUnitary e W : Matrix ι ι ℂ) a b = (W : Matrix κ κ ℂ) (e a) (e b) := by rfl

/-- A `(p, ε)`-approximation repeat-until-success circuit for a target special unitary `U ∈ SU(2)`
over the Clifford and `CS` gate set (`main.tex` Section 3.1, lines 473–479):
* uses one ancillary qubit (`m = 1`),
* has first-step success probability `|α_0|^2 ≥ 1 - p`,
* upon success implements `R_0` with `‖U - R_0‖₂ ≤ ε`,
* is implemented by `W ∈ cliffordCSGroup`. -/
def IsApproxRUSCircuit (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (p ε : ℝ)
    (W : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) : Prop :=
  W ∈ cliffordCSGroup ∧
    ∃ (α : (Fin 1 → Fin 2) → ℂ) (R : (Fin 1 → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ),
      IsRUSUnitary (reindexUnitary ancOneMainEquiv W) α R ∧
        1 - p ≤ ‖α (ancZero 1)‖ ^ 2 ∧
        matFrobNorm (U.1 - (R (ancZero 1)).1) ≤ ε

/-- Characterization of `IsApproxRUSCircuit`. -/
theorem isApproxRUSCircuit_iff (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (p ε : ℝ)
    (W : Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :
    IsApproxRUSCircuit U p ε W ↔
      W ∈ cliffordCSGroup ∧
        ∃ (α : (Fin 1 → Fin 2) → ℂ) (R : (Fin 1 → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ),
          IsRUSUnitary (reindexUnitary ancOneMainEquiv W) α R ∧
            1 - p ≤ ‖α (ancZero 1)‖ ^ 2 ∧
            matFrobNorm (U.1 - (R (ancZero 1)).1) ≤ ε := by rfl

/-! ### Section 2.5 (Table 2.1): Gate-set rings `R_ξ` -/

/-- The Gaussian-dyadic ring `ℤ[i, 1/(1+i)] ⊆ ℂ` for Clifford+`CS` and Clifford+`CS, CCZ, CCS`
(`main.tex` Table 2.1, lines 438, 449). -/
noncomputable def gaussianDyadicSubring : Subring ℂ :=
  Subring.closure ({Complex.I, (1 + Complex.I)⁻¹} : Set ℂ)

/-- Characterization of `gaussianDyadicSubring` as the subring closure of `{i, (1 + i)⁻¹}`. -/
theorem gaussianDyadicSubring_eq :
    gaussianDyadicSubring = Subring.closure ({Complex.I, (1 + Complex.I)⁻¹} : Set ℂ) := by
  rfl

/-- The real dyadic ring `ℤ[√2, 1/√2] ⊆ ℝ` for real Clifford+`CH` and real
Clifford+`CS_y, CCZ, CCS_y` (`main.tex` Table 2.1, lines 440, 451). -/
noncomputable def sqrtTwoDyadicSubring : Subring ℝ :=
  Subring.closure ({Real.sqrt 2, (Real.sqrt 2)⁻¹} : Set ℝ)

/-- The cyclotomic ring `ℤ[ζ_8, 1/(1+ζ_8)] ⊆ ℂ` for Clifford+`T` gate sets
(`main.tex` Table 2.1, lines 433, 442, 446). -/
noncomputable def zetaEightSubring : Subring ℂ :=
  Subring.closure ({zeta 8, (1 + zeta 8)⁻¹} : Set ℂ)

/-- The cyclotomic ring `ℤ[ζ_16, 1/(1+ζ_16)] ⊆ ℂ` for Clifford+`T, √T`
(`main.tex` Table 2.1, line 435). -/
noncomputable def zetaSixteenSubring : Subring ℂ :=
  Subring.closure ({zeta 16, (1 + zeta 16)⁻¹} : Set ℂ)

/-- The totally real ring `ℤ[ξ, 1/ξ] ⊆ ℝ` where `ξ = 2 + 2 cos(π/8)` for real
Clifford+`T_y, CS_y, CT_y` (`main.tex` Table 2.1, line 444). -/
noncomputable def cosPiEightSubring : Subring ℝ :=
  Subring.closure ({2 + 2 * Real.cos (Real.pi / 8), (2 + 2 * Real.cos (Real.pi / 8))⁻¹} : Set ℝ)

/-- Generator `i ∈ gaussianDyadicSubring`. -/
theorem I_mem_gaussianDyadicSubring : Complex.I ∈ gaussianDyadicSubring :=
  Subring.subset_closure (by simp)

/-- Generator `(1 + i)⁻¹ ∈ gaussianDyadicSubring`. -/
theorem inv_one_add_I_mem_gaussianDyadicSubring : (1 + Complex.I)⁻¹ ∈ gaussianDyadicSubring :=
  Subring.subset_closure (by simp)

/-- Generator `√2 ∈ sqrtTwoDyadicSubring`. -/
theorem sqrt_two_mem_sqrtTwoDyadicSubring : Real.sqrt 2 ∈ sqrtTwoDyadicSubring :=
  Subring.subset_closure (by simp)

/-- Generator `(√2)⁻¹ ∈ sqrtTwoDyadicSubring`. -/
theorem inv_sqrt_two_mem_sqrtTwoDyadicSubring : (Real.sqrt 2)⁻¹ ∈ sqrtTwoDyadicSubring :=
  Subring.subset_closure (by simp)

/-- Generator `ζ_8 ∈ zetaEightSubring`. -/
theorem zeta_eight_mem_zetaEightSubring : zeta 8 ∈ zetaEightSubring :=
  Subring.subset_closure (by simp)

/-- Generator `(1 + ζ_8)⁻¹ ∈ zetaEightSubring`. -/
theorem inv_one_add_zeta_eight_mem_zetaEightSubring : (1 + zeta 8)⁻¹ ∈ zetaEightSubring :=
  Subring.subset_closure (by simp)

/-- Generator `ζ_16 ∈ zetaSixteenSubring`. -/
theorem zeta_sixteen_mem_zetaSixteenSubring : zeta 16 ∈ zetaSixteenSubring :=
  Subring.subset_closure (by simp)

/-- Generator `(1 + ζ_16)⁻¹ ∈ zetaSixteenSubring`. -/
theorem inv_one_add_zeta_sixteen_mem_zetaSixteenSubring :
    (1 + zeta 16)⁻¹ ∈ zetaSixteenSubring :=
  Subring.subset_closure (by simp)

/-- Generator `2 + 2 cos(π/8) ∈ cosPiEightSubring`. -/
theorem cos_pi_eight_gen_mem_cosPiEightSubring :
    2 + 2 * Real.cos (Real.pi / 8) ∈ cosPiEightSubring :=
  Subring.subset_closure (by simp)

/-- Generator `(2 + 2 cos(π/8))⁻¹ ∈ cosPiEightSubring`. -/
theorem inv_cos_pi_eight_gen_mem_cosPiEightSubring :
    (2 + 2 * Real.cos (Real.pi / 8))⁻¹ ∈ cosPiEightSubring :=
  Subring.subset_closure (by simp)

/-- Projection of `IsRUSUnitary` to amplitude normalization. -/
theorem IsRUSUnitary.sum_norm_sq {m : ℕ}
    {W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ}
    {α : (Fin m → Fin 2) → ℂ}
    {R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ}
    (hW : IsRUSUnitary W α R) : ∑ j : Fin m → Fin 2, ‖α j‖ ^ 2 = 1 :=
  hW.1

/-- Projection of `IsRUSUnitary` to the first-two-columns block equation. -/
theorem IsRUSUnitary.first_two_cols {m : ℕ}
    {W : Matrix.unitaryGroup ((Fin m → Fin 2) × Fin 2) ℂ}
    {α : (Fin m → Fin 2) → ℂ}
    {R : (Fin m → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ}
    (hW : IsRUSUnitary W α R) (j : Fin m → Fin 2) (r c : Fin 2) :
    W.1 (j, r) (ancZero m, c) = rusBlockIsometry α R (j, r) c :=
  hW.2 j r c

end Papers.arxiv_2604_20033
