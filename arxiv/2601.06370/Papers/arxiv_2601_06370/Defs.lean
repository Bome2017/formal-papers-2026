module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hogancamp, Reuben Demirdjian, Daniel
   Gunlycke, "A Linear Combination of Unitaries Decomposition for the Laplace Operator",
   arXiv:2601.06370 (v1), https://arxiv.org/abs/2601.06370. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Core Definitions for LCU Decompositions of Discrete Laplace Operators

Thin definition spine for quantum-gate matrices, tau-basis elements, controlled and shift gates,
and 1D / higher-dimensional discrete Poisson operators from Hogancamp, Demirdjian, and Gunlycke
(`arXiv:2601.06370v1`).
-/

public section

namespace Papers.arxiv_2601_06370

open scoped BigOperators Matrix MatrixGroups
open PaperLib

/-- Single-qubit identity gate $I$ on `Fin 2`. -/
def gateI : Matrix (Fin 2) (Fin 2) ℂ := 1
theorem gateI_def : gateI = 1 := by rfl
@[simp, grind =] theorem gateI_apply (i j : Fin 2) :
    gateI i j = if i = j then 1 else 0 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = _; exact Matrix.one_apply

/-- Single-qubit Pauli-$X$ gate on `Fin 2`. -/
def gateX : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliXMat.map Complex.ofReal
theorem gateX_def : gateX = QuantumInformation.pauliXMat.map Complex.ofReal := by rfl
@[simp, grind =] theorem gateX_apply (i j : Fin 2) :
    gateX i j = (QuantumInformation.pauliXMat i j : ℂ) := by rfl

/-- Single-qubit Pauli-$Z$ gate on `Fin 2`. -/
def gateZ : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.pauliZMat.map Complex.ofReal
theorem gateZ_def : gateZ = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl
@[simp, grind =] theorem gateZ_apply (i j : Fin 2) :
    gateZ i j = (QuantumInformation.pauliZMat i j : ℂ) := by rfl

/-- Single-qubit Hadamard gate
$H = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1\\ 1 & -1\end{pmatrix}$. -/
noncomputable def gateH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
theorem gateH_def :
    gateH = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 := by rfl
@[simp, grind =] theorem gateH_apply (i j : Fin 2) :
    gateH i j = ((1 / Real.sqrt 2 : ℝ) : ℂ) * if i = 1 ∧ j = 1 then -1 else 1 := by rfl

/-- Tau-basis matrix $\tau_0 = |0\rangle\langle 0|$. -/
def tauZero : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
theorem tauZero_def : tauZero = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem tauZero_apply (i j : Fin 2) :
    tauZero i j = if i = 0 ∧ j = 0 then 1 else 0 := by rfl

/-- Tau-basis matrix $\tau_1 = |0\rangle\langle 1| = \tau_0 X$ (resolving the Eq. `tau_def`
misprint per Appendix A Eq. `tau_0_rels`). -/
def tauOne : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
theorem tauOne_def : tauOne = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem tauOne_apply (i j : Fin 2) :
    tauOne i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- Tau-basis matrix $\tau_2 = |1\rangle\langle 0|$. -/
def tauTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
theorem tauTwo_def : tauTwo = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem tauTwo_apply (i j : Fin 2) :
    tauTwo i j = if i = 1 ∧ j = 0 then 1 else 0 := by rfl

/-- Tau-basis matrix $\tau_3 = |1\rangle\langle 1|$. -/
def tauThree : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
theorem tauThree_def : tauThree = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem tauThree_apply (i j : Fin 2) :
    tauThree i j = if i = 1 ∧ j = 1 then 1 else 0 := by rfl

/-- Flattened Kronecker product $A \otimes B$ on `Fin (a * b)`. -/
def kronMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    Matrix (Fin (a * b)) (Fin (a * b)) ℂ := Matrix.kroneckerReindex A B
theorem kronMat_def {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    kronMat A B = Matrix.kroneckerReindex A B := by rfl
@[simp, grind =] theorem kronMat_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) (i j : Fin (a * b)) :
    kronMat A B i j = A i.divNat j.divNat * B i.modNat j.modNat :=
  Matrix.kroneckerReindex_apply A B i j

/-- $k$-fold tensor power $A^{\otimes k}$ on `Fin (2 ^ k)`. -/
def tensorPow (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  | 0 => 1
  | k + 1 => kronMat (tensorPow A k) A
theorem tensorPow_zero (A : Matrix (Fin 2) (Fin 2) ℂ) : tensorPow A 0 = 1 := by rfl
theorem tensorPow_def (A : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    tensorPow A (k + 1) = kronMat (tensorPow A k) A := by rfl

/-- $n$-qubit identity matrix $I^{\otimes n}$. -/
def pauliI (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := 1
theorem pauliI_def (n : ℕ) : pauliI n = 1 := by rfl
@[simp, grind =] theorem pauliI_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    pauliI n i j = if i = j then 1 else 0 := by
  change (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j = _; exact Matrix.one_apply

/-- $n$-qubit Pauli-$X$ tensor power $X^{\otimes n}$. -/
def pauliX (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := tensorPow gateX n
theorem pauliX_def (n : ℕ) : pauliX n = tensorPow gateX n := by rfl

/-- Single-site Pauli-$Z$ matrix $Z_{j+1} = I^{\otimes j} \otimes Z \otimes I^{\otimes (n-1-j)}$. -/
def pauliZSite (n : ℕ) (j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.reindex
    (finCongr (by rw [← pow_succ', ← pow_add]; congr 1; omega :
      2 ^ j.1 * (2 * 2 ^ (n - 1 - j.1)) = 2 ^ n))
    (finCongr (by rw [← pow_succ', ← pow_add]; congr 1; omega :
      2 ^ j.1 * (2 * 2 ^ (n - 1 - j.1)) = 2 ^ n))
    (kronMat (1 : Matrix (Fin (2 ^ j.1)) (Fin (2 ^ j.1)) ℂ)
      (kronMat gateZ (1 : Matrix (Fin (2 ^ (n - 1 - j.1))) (Fin (2 ^ (n - 1 - j.1))) ℂ)))
theorem pauliZSite_def (n : ℕ) (j : Fin n) :
    pauliZSite n j = Matrix.reindex
      (finCongr (by rw [← pow_succ', ← pow_add]; congr 1; omega :
        2 ^ j.1 * (2 * 2 ^ (n - 1 - j.1)) = 2 ^ n))
      (finCongr (by rw [← pow_succ', ← pow_add]; congr 1; omega :
        2 ^ j.1 * (2 * 2 ^ (n - 1 - j.1)) = 2 ^ n))
      (kronMat (1 : Matrix (Fin (2 ^ j.1)) (Fin (2 ^ j.1)) ℂ)
        (kronMat gateZ (1 : Matrix (Fin (2 ^ (n - 1 - j.1))) (Fin (2 ^ (n - 1 - j.1))) ℂ))) := by
  rfl

/-- Last-qubit Pauli-$Z$ operator $I^{\otimes (n-1)} \otimes Z$ on `Fin (2 ^ n)`. -/
def lastZ : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | k + 1 => kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateZ
@[simp] theorem lastZ_zero : lastZ 0 = 1 := by rfl
theorem lastZ_def (k : ℕ) :
    lastZ (k + 1) = kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateZ := by rfl

/-- Last-qubit Pauli-$X$ operator $I^{\otimes (n-1)} \otimes X$ on `Fin (2 ^ n)`. -/
def lastX : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | k + 1 => kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateX
@[simp] theorem lastX_zero : lastX 0 = 1 := by rfl
theorem lastX_def (k : ℕ) :
    lastX (k + 1) = kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) gateX := by rfl

/-- First-qubit Pauli-$X$ operator $X \otimes I^{\otimes (n-1)}$ on `Fin (2 ^ n)`. -/
def firstX : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | k + 1 =>
    Matrix.reindex (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm)
      (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm)
      (kronMat gateX (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ))
@[simp] theorem firstX_zero : firstX 0 = 1 := by rfl
theorem firstX_def (k : ℕ) :
    firstX (k + 1) =
      Matrix.reindex (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm)
        (finCongr (Nat.pow_succ' (m := 2) (n := k)).symm)
        (kronMat gateX (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) := by rfl

/-- Controlled-NOT gate $CNOT(c, t)$ on `k` qubits (identity if `c = t`). -/
def cnotMat (k : ℕ) (c t : Fin k) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun i j ↦
    if c = t then (if i = j then 1 else 0)
    else if j.1.testBit (k - 1 - c.1) then
      (if i.1 = j.1 ^^^ 2 ^ (k - 1 - t.1) then 1 else 0)
    else (if i = j then 1 else 0)
theorem cnotMat_def (k : ℕ) (c t : Fin k) :
    cnotMat k c t = Matrix.of fun i j ↦
      if c = t then (if i = j then 1 else 0)
      else if j.1.testBit (k - 1 - c.1) then
        (if i.1 = j.1 ^^^ 2 ^ (k - 1 - t.1) then 1 else 0)
      else (if i = j then 1 else 0) := by rfl
@[simp, grind =] theorem cnotMat_apply (k : ℕ) (c t : Fin k) (i j : Fin (2 ^ k)) :
    cnotMat k c t i j =
      if c = t then (if i = j then 1 else 0)
      else if j.1.testBit (k - 1 - c.1) then
        (if i.1 = j.1 ^^^ 2 ^ (k - 1 - t.1) then 1 else 0)
      else (if i = j then 1 else 0) := by rfl

/-- Multi-controlled-$Z$ gate $C_k(Z) = \mathrm{diag}(1, \dots, 1, -1)$ on `Fin (2 ^ k)`. -/
def ckzMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.diagonal fun i : Fin (2 ^ k) ↦ if i.1 + 1 = 2 ^ k then -1 else 1
theorem ckzMat_def (k : ℕ) :
    ckzMat k = Matrix.diagonal fun i : Fin (2 ^ k) ↦ if i.1 + 1 = 2 ^ k then -1 else 1 := by rfl
@[simp, grind =] theorem ckzMat_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    ckzMat k i j = if i = j then (if i.1 + 1 = 2 ^ k then -1 else 1) else 0 := by
  rw [ckzMat_def, Matrix.diagonal_apply]

/-- Multi-controlled-$X$ gate $T_k$ swapping the last two states (identity for `k = 0`). -/
def tkMat : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
  | 0 => 1
  | m + 1 =>
    Matrix.of fun i j ↦
      if i = Equiv.swap
        (⟨2 ^ (m + 1) - 2, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩)
        (⟨2 ^ (m + 1) - 1, by have := Nat.two_pow_pos (m + 1); omega⟩) j then 1 else 0
@[simp] theorem tkMat_zero : tkMat 0 = 1 := by rfl
theorem tkMat_def (m : ℕ) :
    tkMat (m + 1) =
      Matrix.of fun i j ↦
        if i = Equiv.swap
          (⟨2 ^ (m + 1) - 2, by rw [pow_succ']; have := Nat.two_pow_pos m; omega⟩)
          (⟨2 ^ (m + 1) - 1, by have := Nat.two_pow_pos (m + 1); omega⟩) j then 1 else 0 := by
  rfl

/-- Quantum increment gate $S_k$ on `Fin (2 ^ k)`. -/
def incMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % 2 ^ k then 1 else 0
theorem incMat_def (k : ℕ) :
    incMat k = Matrix.of fun i j ↦ if i.1 = (j.1 + 1) % 2 ^ k then 1 else 0 := by rfl
@[simp, grind =] theorem incMat_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    incMat k i j = if i.1 = (j.1 + 1) % 2 ^ k then 1 else 0 := by rfl

/-- Quantum decrement gate $S_k^\dagger$ on `Fin (2 ^ k)`. -/
def decMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun i j ↦ if j.1 = (i.1 + 1) % 2 ^ k then 1 else 0
theorem decMat_def (k : ℕ) :
    decMat k = Matrix.of fun i j ↦ if j.1 = (i.1 + 1) % 2 ^ k then 1 else 0 := by rfl
@[simp, grind =] theorem decMat_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    decMat k i j = if j.1 = (i.1 + 1) % 2 ^ k then 1 else 0 := by rfl

/-- Corner anti-diagonal matrix $C_n$ (Eq. `Cpm`). -/
def cMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) then 1 else 0
theorem cMat_def (n : ℕ) :
    cMat n = Matrix.of fun i j ↦
      if (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) then 1 else 0 := by rfl
@[simp, grind =] theorem cMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    cMat n i j =
      if (i.1 = 0 ∧ j.1 + 1 = 2 ^ n) ∨ (i.1 + 1 = 2 ^ n ∧ j.1 = 0) then 1 else 0 := by rfl

/-- Signed anti-diagonal matrix $C_n^-$ (Eq. `Cpm`). -/
def cMinusMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 + j.1 + 1 = 2 ^ n then (if i.1 = 0 ∨ i.1 + 1 = 2 ^ n then 1 else -1) else 0
theorem cMinusMat_def (n : ℕ) :
    cMinusMat n = Matrix.of fun i j ↦
      if i.1 + j.1 + 1 = 2 ^ n then (if i.1 = 0 ∨ i.1 + 1 = 2 ^ n then 1 else -1)
      else 0 := by rfl
@[simp, grind =] theorem cMinusMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    cMinusMat n i j =
      if i.1 + j.1 + 1 = 2 ^ n then (if i.1 = 0 ∨ i.1 + 1 = 2 ^ n then 1 else -1)
      else 0 := by rfl

/-- Multi-CNOT gate $B = \prod_{t=1}^{n-1} CNOT(0, t)$ (Eq. `basic_decomp_1`). -/
def bMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.finRange (n - 1)).foldl
    (fun acc (t : Fin (n - 1)) ↦ acc * cnotMat n ⟨0, by have := t.isLt; omega⟩
      ⟨t.1 + 1, by have := t.isLt; omega⟩) 1
theorem bMat_def (n : ℕ) :
    bMat n = (List.finRange (n - 1)).foldl
      (fun acc (t : Fin (n - 1)) ↦ acc * cnotMat n ⟨0, by have := t.isLt; omega⟩
        ⟨t.1 + 1, by have := t.isLt; omega⟩) 1 := by rfl

/-- Dirichlet mesh spacing $h_1 = 1 / (2^n + 1)$. -/
noncomputable def hDir (n : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n + 1)
theorem hDir_def (n : ℕ) : hDir n = 1 / ((2 : ℝ) ^ n + 1) := by rfl

/-- Periodic mesh spacing $h_2 = 1 / 2^n$. -/
noncomputable def hPer (n : ℕ) : ℝ := 1 / (2 : ℝ) ^ n
theorem hPer_def (n : ℕ) : hPer n = 1 / (2 : ℝ) ^ n := by rfl

/-- Neumann/Robin mesh spacing $h_3 = 1 / (2^n - 1)$. -/
noncomputable def hNR (n : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n - 1)
theorem hNR_def (n : ℕ) : hNR n = 1 / ((2 : ℝ) ^ n - 1) := by rfl

/-- Normalized 1D Dirichlet Laplacian $A_{n,1} = -T_{2^n}$, reusing `Matrix.poissonTridiag`. -/
noncomputable def A_dir (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  -(Matrix.poissonTridiag (2 ^ n)).map Complex.ofReal
theorem A_dir_def (n : ℕ) :
    A_dir n = -(Matrix.poissonTridiag (2 ^ n)).map Complex.ofReal := by rfl
@[simp, grind =] theorem A_dir_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    A_dir n i j = -(Matrix.poissonTridiag (2 ^ n) i j : ℂ) := by rfl

/-- Scaled 1D Dirichlet Laplacian $L_{n,1} = h_1^{-2} A_{n,1}$. -/
noncomputable def L_dir (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  -(Matrix.dirichletLaplacian1D (2 ^ n) (hDir n)).map Complex.ofReal
theorem L_dir_def (n : ℕ) :
    L_dir n = -(Matrix.dirichletLaplacian1D (2 ^ n) (hDir n)).map Complex.ofReal := by rfl
@[simp, grind =] theorem L_dir_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    L_dir n i j = -(Matrix.dirichletLaplacian1D (2 ^ n) (hDir n) i j : ℂ) := by rfl

/-- Normalized 1D periodic Laplacian $A_{n,2}$, bridged to `Matrix.periodicLaplacian`. -/
noncomputable def A_per (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  -(Matrix.reindex (ZMod.finEquiv (2 ^ n)).symm (ZMod.finEquiv (2 ^ n)).symm
    (@Matrix.periodicLaplacian (2 ^ n) ⟨(Nat.two_pow_pos n).ne'⟩)).map Complex.ofReal
theorem A_per_def (n : ℕ) :
    A_per n = -(Matrix.reindex (ZMod.finEquiv (2 ^ n)).symm (ZMod.finEquiv (2 ^ n)).symm
      (@Matrix.periodicLaplacian (2 ^ n) ⟨(Nat.two_pow_pos n).ne'⟩)).map Complex.ofReal := by rfl

/-- Scaled 1D periodic Laplacian $L_{n,2} = h_2^{-2} A_{n,2}$. -/
noncomputable def L_per (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((1 / hPer n ^ 2 : ℝ) : ℂ) • A_per n
theorem L_per_def (n : ℕ) : L_per n = ((1 / hPer n ^ 2 : ℝ) : ℂ) • A_per n := by rfl
@[simp, grind =] theorem L_per_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    L_per n i j = ((1 / hPer n ^ 2 : ℝ) : ℂ) * A_per n i j := by rfl

/-- Normalized 1D Neumann/Robin Laplacian $A_{n,3}$ (Eq. `basic_LN_mat`). -/
noncomputable def A_nr (n : ℕ) (a₀ a₁ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then (-2 + 2 * a₀ * hNR n : ℂ)
    else if i.1 = 0 ∧ j.1 = 1 then 2
    else if i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n then 2
    else if i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n then (-2 - 2 * a₁ * hNR n : ℂ)
    else A_dir n i j
theorem A_nr_def (n : ℕ) (a₀ a₁ : ℝ) :
    A_nr n a₀ a₁ = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then (-2 + 2 * a₀ * hNR n : ℂ)
      else if i.1 = 0 ∧ j.1 = 1 then 2
      else if i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n then 2
      else if i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n then (-2 - 2 * a₁ * hNR n : ℂ)
      else A_dir n i j := by rfl
@[simp, grind =] theorem A_nr_apply (n : ℕ) (a₀ a₁ : ℝ) (i j : Fin (2 ^ n)) :
    A_nr n a₀ a₁ i j =
      if i.1 = 0 ∧ j.1 = 0 then (-2 + 2 * a₀ * hNR n : ℂ)
      else if i.1 = 0 ∧ j.1 = 1 then 2
      else if i.1 + 1 = 2 ^ n ∧ j.1 + 2 = 2 ^ n then 2
      else if i.1 + 1 = 2 ^ n ∧ j.1 + 1 = 2 ^ n then (-2 - 2 * a₁ * hNR n : ℂ)
      else A_dir n i j := by rfl

/-- Scaled 1D Neumann/Robin Laplacian $L_{n,3} = h_3^{-2} A_{n,3}$. -/
noncomputable def L_nr (n : ℕ) (a₀ a₁ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((1 / hNR n ^ 2 : ℝ) : ℂ) • A_nr n a₀ a₁
theorem L_nr_def (n : ℕ) (a₀ a₁ : ℝ) :
    L_nr n a₀ a₁ = ((1 / hNR n ^ 2 : ℝ) : ℂ) • A_nr n a₀ a₁ := by rfl
@[simp, grind =] theorem L_nr_apply (n : ℕ) (a₀ a₁ : ℝ) (i j : Fin (2 ^ n)) :
    L_nr n a₀ a₁ i j = ((1 / hNR n ^ 2 : ℝ) : ℂ) * A_nr n a₀ a₁ i j := by rfl

/-- Central finite-difference first-order operator $D_n$ (Eq. `cont_grad`). -/
noncomputable def D_dir (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((1 / (2 * hDir n) : ℝ) : ℂ) •
    Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0
theorem D_dir_def (n : ℕ) :
    D_dir n = ((1 / (2 * hDir n) : ℝ) : ℂ) •
      Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 := by rfl
@[simp, grind =] theorem D_dir_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    D_dir n i j = ((1 / (2 * hDir n) : ℝ) : ℂ) *
      (if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0) := by rfl

/-- Diagonal polynomial evaluation matrix $M(p(x))$ at interior Dirichlet nodes $x_i = (i+1)h_1$. -/
noncomputable def M_poly (n : ℕ) (p : Polynomial ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i : Fin (2 ^ n) ↦ Complex.ofReal (p.eval (((i.1 + 1 : ℕ) : ℝ) * hDir n))
theorem M_poly_def (n : ℕ) (p : Polynomial ℝ) :
    M_poly n p = Matrix.diagonal fun i : Fin (2 ^ n) ↦
      Complex.ofReal (p.eval (((i.1 + 1 : ℕ) : ℝ) * hDir n)) := by rfl
@[simp, grind =] theorem M_poly_apply (n : ℕ) (p : Polynomial ℝ) (i j : Fin (2 ^ n)) :
    M_poly n p i j =
      if i = j then Complex.ofReal (p.eval (((i.1 + 1 : ℕ) : ℝ) * hDir n)) else 0 := by
  rw [M_poly_def, Matrix.diagonal_apply]

lemma kronEmbed_exp_eq {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    2 ^ (∑ j with i < j, n j) * (2 ^ n i * 2 ^ (∑ j with j < i, n j)) = 2 ^ ∑ j, n j := by
  rw [← pow_add, ← pow_add]; congr 1
  rw [Finset.sum_filter, Finset.sum_filter,
    show ∑ j : Fin d, (if i < j then n j else 0) +
        (n i + ∑ j : Fin d, (if j < i then n j else 0)) =
      ∑ j : Fin d, ((if i < j then n j else 0) + (if j = i then n j else 0) +
        (if j < i then n j else 0)) by
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, lt_asymm h, h.ne]
    · simp
    · simp [h, lt_asymm h, h.ne']

/-- Higher-dimensional tensor embedding along coordinate `i : Fin d`. -/
def kronEmbed (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    Matrix (Fin (2 ^ ∑ j, n j)) (Fin (2 ^ ∑ j, n j)) ℂ :=
  Matrix.reindex (finCongr (kronEmbed_exp_eq n i)) (finCongr (kronEmbed_exp_eq n i))
    (kronMat (1 : Matrix (Fin (2 ^ ∑ j with i < j, n j)) (Fin (2 ^ ∑ j with i < j, n j)) ℂ)
      (kronMat M
        (1 : Matrix (Fin (2 ^ ∑ j with j < i, n j)) (Fin (2 ^ ∑ j with j < i, n j)) ℂ)))
theorem kronEmbed_def (d : ℕ) (n : Fin d → ℕ) (i : Fin d)
    (M : Matrix (Fin (2 ^ n i)) (Fin (2 ^ n i)) ℂ) :
    kronEmbed d n i M =
      Matrix.reindex (finCongr (kronEmbed_exp_eq n i)) (finCongr (kronEmbed_exp_eq n i))
        (kronMat (1 : Matrix (Fin (2 ^ ∑ j with i < j, n j)) (Fin (2 ^ ∑ j with i < j, n j)) ℂ)
          (kronMat M
            (1 : Matrix (Fin (2 ^ ∑ j with j < i, n j)) (Fin (2 ^ ∑ j with j < i, n j)) ℂ))) :=
  by rfl

/-- Selector for 1D discrete Laplacian (`0`: Dirichlet, `1`: Periodic, `2`: Neumann/Robin). -/
noncomputable def laplacian1D (k : ℕ) (α : Fin 3) (a₀ a₁ : ℝ) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  match α with | 0 => L_dir k | 1 => L_per k | 2 => L_nr k a₀ a₁
theorem laplacian1D_def (k : ℕ) (α : Fin 3) (a₀ a₁ : ℝ) :
    laplacian1D k α a₀ a₁ = match α with | 0 => L_dir k | 1 => L_per k | 2 => L_nr k a₀ a₁ := by
  rfl
@[simp, grind =] theorem laplacian1D_apply (k : ℕ) (α : Fin 3) (a₀ a₁ : ℝ)
    (i j : Fin (2 ^ k)) :
    laplacian1D k α a₀ a₁ i j =
      match α with | 0 => L_dir k i j | 1 => L_per k i j | 2 => L_nr k a₀ a₁ i j := by
  fin_cases α <;> rfl

/-- Higher-dimensional discrete Poisson operator $L^d_{\mathbf{n}, \boldsymbol{\alpha}}$. -/
noncomputable def L_highDim (d : ℕ) (n : Fin d → ℕ) (α : Fin d → Fin 3) (a₀ a₁ : Fin d → ℝ) :
    Matrix (Fin (2 ^ ∑ i, n i)) (Fin (2 ^ ∑ i, n i)) ℂ :=
  ∑ i : Fin d, kronEmbed d n i (laplacian1D (n i) (α i) (a₀ i) (a₁ i))
theorem L_highDim_def (d : ℕ) (n : Fin d → ℕ) (α : Fin d → Fin 3) (a₀ a₁ : Fin d → ℝ) :
    L_highDim d n α a₀ a₁ =
      ∑ i : Fin d, kronEmbed d n i (laplacian1D (n i) (α i) (a₀ i) (a₁ i)) := by rfl
@[simp, grind =] theorem L_highDim_apply (d : ℕ) (n : Fin d → ℕ) (α : Fin d → Fin 3)
    (a₀ a₁ : Fin d → ℝ) (a b : Fin (2 ^ ∑ i, n i)) :
    L_highDim d n α a₀ a₁ a b =
      ∑ i : Fin d, kronEmbed d n i (laplacian1D (n i) (α i) (a₀ i) (a₁ i)) a b := by
  rw [L_highDim_def, Matrix.sum_apply]

/-- Elementary gate-cost weights and subcircuit cost functions for Section 6.3 VQLS comparisons. -/
structure GateCostWeights : Type where
  /-- Cost weight $|H|$ of a single-qubit Hadamard gate. -/
  costH : ℕ
  /-- Cost weight $|Z|$ of a single-qubit Pauli-$Z$ gate. -/
  costZ : ℕ
  /-- Cost weight $|X|$ of a single-qubit Pauli-$X$ gate. -/
  costX : ℕ
  /-- Cost weight $|CNOT|$ of a two-qubit controlled-NOT gate. -/
  costCNOT : ℕ
  /-- Cost weight $|T_3|$ of a three-qubit Toffoli gate. -/
  costToffoli : ℕ
  /-- Gate cost $|C(0; S_n)|$ of a controlled $n$-qubit increment gate as a function of $n$. -/
  costCtrlSn : ℕ → ℕ
  /-- Gate cost $|C_k(Z)|$ of a $k$-qubit multi-controlled-$Z$ gate as a function of $k$. -/
  costCkz : ℕ → ℕ

end Papers.arxiv_2601_06370
