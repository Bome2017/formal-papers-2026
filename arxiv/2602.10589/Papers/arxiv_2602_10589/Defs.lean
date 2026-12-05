module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Andrea Zecchi, Claudio Sanavio,
   Luca Cappelli, Simona Perotto, Alessandro Roggero, Sauro Succi, "Block encoding of sparse
   matrices with a periodic diagonal structure", arXiv:2602.10589 (v1),
   https://arxiv.org/abs/2602.10589v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.SparseBlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Core Definitions for Periodic-Diagonal Block Encoding (`arXiv:2602.10589v1`)

Foundational multi-qubit register splitting, Kronecker products, block-encoding predicates,
elementary quantum gates, diagonal sinusoidal and phase matrices, and cyclic shift matrices for
Zecchi et al., *Block encoding of sparse matrices with a periodic diagonal structure*
(`arXiv:2602.10589v1`), bridging canonical `PaperLib` carriers.
-/

@[expose] public section

namespace Papers.arxiv_2602_10589

open scoped Matrix Kronecker InnerProductSpace
open PaperLib

/-! ### 1. Multi-qubit Kronecker reindexing and block-encoding predicates -/

/-- Canonical index equivalence splitting `Fin (2 ^ (m + n))` into `Fin (2 ^ m) × Fin (2 ^ n)`
with the $m$ ancilla qubits as the most significant indices. -/
def qubitSplitEquiv (m n : ℕ) : Fin (2 ^ (m + n)) ≃ Fin (2 ^ m) × Fin (2 ^ n) :=
  (finCongr (pow_add 2 m n)).trans finProdFinEquiv.symm

/-- Canonical Kronecker product of an $m$-qubit matrix `A` and an $n$-qubit matrix `B` on
`Fin (2 ^ (m + n))`. -/
def qubitKron {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) R :=
  Matrix.reindex (finCongr (pow_add 2 m n)).symm (finCongr (pow_add 2 m n)).symm
    (Matrix.kroneckerReindex A B)

/-- Definitional expansion of `qubitKron`. -/
theorem qubitKron_def {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R) :
    qubitKron A B =
      Matrix.reindex (finCongr (pow_add 2 m n)).symm (finCongr (pow_add 2 m n)).symm
        (Matrix.kroneckerReindex A B) :=
  rfl

/-- Evaluating `qubitKron A B` at `(qubitSplitEquiv m n).symm` pairs yields `A a₁ a₂ * B i j`. -/
@[simp, grind =]
theorem qubitKron_apply_symm {m n : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (a₁ a₂ : Fin (2 ^ m)) (i j : Fin (2 ^ n)) :
    qubitKron A B ((qubitSplitEquiv m n).symm (a₁, i)) ((qubitSplitEquiv m n).symm (a₂, j)) =
      A a₁ a₂ * B i j := by
  simp only [qubitKron_def, qubitSplitEquiv, Equiv.symm_trans_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Matrix.kroneckerReindex_apply_finProdFinEquiv]

/-- Top-left $2^n \times 2^n$ block of an $(m + n)$-qubit matrix `U`, post-selecting the $m$
ancilla qubits in $|0^{\otimes m}\rangle$. -/
def topLeftBlock (m n : ℕ) {R : Type*}
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) R) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  QuantumInformation.topLeftBlock (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))
    (U.reindex (qubitSplitEquiv m n) (qubitSplitEquiv m n))

/-- Entrywise evaluation of `topLeftBlock`. -/
@[simp, grind =]
theorem topLeftBlock_apply (m n : ℕ) {R : Type*}
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) R) (i j : Fin (2 ^ n)) :
    topLeftBlock m n U i j =
      U ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, i))
        ((qubitSplitEquiv m n).symm (⟨0, Nat.two_pow_pos m⟩, j)) :=
  rfl

/-- An $(m + n)$-qubit unitary matrix `U` is an $(\alpha, m)$-block encoding of `A`
(`eq:be_definition`) when $\alpha > 0$, `U` is unitary, and its top-left block is
$\alpha^{-1} A$. -/
def IsBlockEncoding (m n : ℕ) (α : ℝ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ) : Prop :=
  QuantumInformation.IsUnitaryBlockEncoding
    (U.reindex (qubitSplitEquiv m n) (qubitSplitEquiv m n))
    (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) A α

/-- An $(m + n)$-qubit unitary matrix `U` is an $(\alpha, m, \varepsilon)$-approximate block
encoding of `A` when $\alpha \ge 0$, $\varepsilon \ge 0$, `U` is unitary, and
$\|A - \alpha \cdot \mathrm{topLeftBlock}_{m, n}(U)\| \le \varepsilon$. -/
def IsApproxBlockEncoding (m n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (U : Matrix (Fin (2 ^ (m + n))) (Fin (2 ^ (m + n))) ℂ) : Prop :=
  QuantumInformation.IsBlockEncoding (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) α ε
    (U.reindex (qubitSplitEquiv m n) (qubitSplitEquiv m n)) A

/-! ### 2. Elementary single-qubit and controlled gates -/

/-- Single-qubit Hadamard gate
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable abbrev hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.hadamardMat

/-- Single-qubit phase gate $P(\theta) = \mathrm{diag}(1, e^{\mathrm{i}\theta})$
(`eq:unitary_phase_V`). -/
noncomputable def phaseGateMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun
    | 0 => 1
    | 1 => Complex.exp (Complex.I * (θ : ℂ))

/-- Definitional expansion of `phaseGateMat`. -/
theorem phaseGateMat_def (θ : ℝ) :
    phaseGateMat θ =
      Matrix.diagonal fun
        | 0 => 1
        | 1 => Complex.exp (Complex.I * (θ : ℂ)) :=
  rfl

@[simp, grind =]
theorem phaseGateMat_apply_zero_zero (θ : ℝ) : phaseGateMat θ 0 0 = 1 := rfl

@[simp, grind =]
theorem phaseGateMat_apply_zero_one (θ : ℝ) : phaseGateMat θ 0 1 = 0 := rfl

@[simp, grind =]
theorem phaseGateMat_apply_one_zero (θ : ℝ) : phaseGateMat θ 1 0 = 0 := rfl

@[simp, grind =]
theorem phaseGateMat_apply_one_one (θ : ℝ) :
    phaseGateMat θ 1 1 = Complex.exp (Complex.I * (θ : ℂ)) := rfl

/-- Reindex a $2 \times 2$ single-qubit matrix onto `Fin (2 ^ 1)`. -/
def lift1Qubit (G : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  Matrix.reindex (finCongr (pow_one 2)).symm (finCongr (pow_one 2)).symm G

@[simp, grind =]
theorem lift1Qubit_apply_zero_zero (G : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1Qubit G 0 0 = G 0 0 := rfl

@[simp, grind =]
theorem lift1Qubit_apply_zero_one (G : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1Qubit G 0 1 = G 0 1 := rfl

@[simp, grind =]
theorem lift1Qubit_apply_one_zero (G : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1Qubit G 1 0 = G 1 0 := rfl

@[simp, grind =]
theorem lift1Qubit_apply_one_one (G : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1Qubit G 1 1 = G 1 1 := rfl

/-- Controlled-$U$ gate on $1 + n$ qubits applying $U_0$ on $|0\rangle$ and $U_1$ on
$|1\rangle$: $|0\rangle\langle 0| \otimes U_0 + |1\rangle\langle 1| \otimes U_1$. -/
def ctrl0Gate {n : ℕ} (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  qubitKron (Matrix.single (0 : Fin (2 ^ 1)) 0 1) U₀ +
    qubitKron (Matrix.single (1 : Fin (2 ^ 1)) 1 1) U₁

/-- Definitional expansion of `ctrl0Gate`. -/
theorem ctrl0Gate_def {n : ℕ} (U₀ U₁ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ctrl0Gate U₀ U₁ =
      qubitKron (Matrix.single (0 : Fin (2 ^ 1)) 0 1) U₀ +
        qubitKron (Matrix.single (1 : Fin (2 ^ 1)) 1 1) U₁ :=
  rfl

/-- Standard `1`-controlled gate $|0\rangle\langle 0| \otimes I + |1\rangle\langle 1| \otimes U$. -/
def ctrl1Gate {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (1 + n))) (Fin (2 ^ (1 + n))) ℂ :=
  ctrl0Gate 1 U

/-- Definitional expansion of `ctrl1Gate`. -/
theorem ctrl1Gate_def {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ctrl1Gate U = ctrl0Gate 1 U :=
  rfl

/-! ### 3. Binary bit extraction, diagonal sinusoidal matrices, and phase unitaries -/

/-- Little-endian $q$-th bit $k_q \in \{0, 1\}$ of $k \in \mathbb{N}$. -/
def bitVal (k q : ℕ) : ℕ :=
  (k / 2 ^ q) % 2

/-- Definitional expansion of `bitVal`. -/
theorem bitVal_def (k q : ℕ) : bitVal k q = (k / 2 ^ q) % 2 :=
  rfl

/-- Every extracted binary digit `bitVal k q` is strictly less than `2`. -/
theorem bitVal_lt_two (k q : ℕ) : bitVal k q < 2 :=
  Nat.mod_lt _ (by decide)

/-- Real diagonal cosine matrix $C(\omega, \phi) \in \mathbb{R}^{2^n \times 2^n}$
(`eq:cos_matrix`, 0-indexed: $C(\omega, \phi)_{ii} = \cos(i\omega + \phi)$). -/
noncomputable def cosDiagMat (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.diagonal fun i : Fin (2 ^ n) ↦ Real.cos ((i.val : ℝ) * ω + φ)

/-- Real diagonal sine matrix $S(\omega, \phi) \in \mathbb{R}^{2^n \times 2^n}$
(`eq:sin_matrix`, 0-indexed: $S(\omega, \phi)_{ii} = \sin(i\omega + \phi)$). -/
noncomputable def sinDiagMat (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.diagonal fun i : Fin (2 ^ n) ↦ Real.sin ((i.val : ℝ) * ω + φ)

/-- Complex-lifted diagonal cosine matrix $C(\omega, \phi) \in \mathbb{C}^{2^n \times 2^n}$. -/
noncomputable def cosDiagMatC (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (cosDiagMat n ω φ).map Complex.ofReal

/-- Definitional expansion of `cosDiagMatC`. -/
theorem cosDiagMatC_def (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    cosDiagMatC n ω φ = (cosDiagMat n ω φ).map Complex.ofReal :=
  rfl

/-- Complex-lifted diagonal sine matrix $S(\omega, \phi) \in \mathbb{C}^{2^n \times 2^n}$. -/
noncomputable def sinDiagMatC (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (sinDiagMat n ω φ).map Complex.ofReal

@[simp, grind =]
theorem cosDiagMat_apply (n : ℕ) (ω φ : ℝ) (i j : Fin (2 ^ n)) :
    cosDiagMat n ω φ i j = if i = j then Real.cos ((i.val : ℝ) * ω + φ) else 0 := by
  simp [cosDiagMat, Matrix.diagonal_apply]

@[simp, grind =]
theorem sinDiagMat_apply (n : ℕ) (ω φ : ℝ) (i j : Fin (2 ^ n)) :
    sinDiagMat n ω φ i j = if i = j then Real.sin ((i.val : ℝ) * ω + φ) else 0 := by
  simp [sinDiagMat, Matrix.diagonal_apply]

@[simp, grind =]
theorem cosDiagMatC_apply (n : ℕ) (ω φ : ℝ) (i j : Fin (2 ^ n)) :
    cosDiagMatC n ω φ i j =
      if i = j then (Real.cos ((i.val : ℝ) * ω + φ) : ℂ) else 0 := by
  simp only [cosDiagMatC, Matrix.map_apply, cosDiagMat_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem sinDiagMatC_apply (n : ℕ) (ω φ : ℝ) (i j : Fin (2 ^ n)) :
    sinDiagMatC n ω φ i j =
      if i = j then (Real.sin ((i.val : ℝ) * ω + φ) : ℂ) else 0 := by
  simp only [sinDiagMatC, Matrix.map_apply, sinDiagMat_apply]
  split_ifs <;> simp

/-- Diagonal unitary phase operator
$V(\omega, \phi) = \mathrm{diag}(e^{\mathrm{i}(k\omega + \phi)})$ (`eq:V`). -/
noncomputable def diagPhaseUnitMat (n : ℕ) (ω : ℝ) (φ : ℝ := 0) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i : Fin (2 ^ n) ↦
    Complex.exp (Complex.I * (((i.val : ℝ) * ω + φ : ℝ) : ℂ))

@[simp, grind =]
theorem diagPhaseUnitMat_apply (n : ℕ) (ω φ : ℝ) (i j : Fin (2 ^ n)) :
    diagPhaseUnitMat n ω φ i j =
      if i = j then Complex.exp (Complex.I * (((i.val : ℝ) * ω + φ : ℝ) : ℂ)) else 0 := by
  simp [diagPhaseUnitMat, Matrix.diagonal_apply]

/-! ### 4. Cyclic shift permutation matrices -/

/-- Left cyclic shift permutation matrix $L \in \mathbb{R}^{2^n \times 2^n}$ (`eq:222`),
mapping $|k\rangle \mapsto |(k + 1) \bmod 2^n\rangle$ ($L_{i, j} = \delta_{i, j + 1}$). -/
def leftShiftMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun i j : Fin (2 ^ n) ↦ if i = j + 1 then 1 else 0

/-- Right cyclic shift permutation matrix $R \in \mathbb{R}^{2^n \times 2^n}$ (`eq:230`),
mapping $|k\rangle \mapsto |(k - 1) \bmod 2^n\rangle$ ($R_{i, j} = \delta_{j, i + 1}$). -/
def rightShiftMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun i j : Fin (2 ^ n) ↦ if j = i + 1 then 1 else 0

/-- Complex-lifted left cyclic shift matrix $L \in \mathbb{C}^{2^n \times 2^n}$. -/
def leftShiftMatC (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (leftShiftMat n).map Complex.ofReal

/-- Complex-lifted right cyclic shift matrix $R \in \mathbb{C}^{2^n \times 2^n}$. -/
def rightShiftMatC (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (rightShiftMat n).map Complex.ofReal

@[simp, grind =]
theorem leftShiftMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    leftShiftMat n i j = if i = j + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem rightShiftMat_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    rightShiftMat n i j = if j = i + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem leftShiftMatC_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    leftShiftMatC n i j = if i = j + 1 then 1 else 0 := by
  simp only [leftShiftMatC, Matrix.map_apply, leftShiftMat_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem rightShiftMatC_apply (n : ℕ) (i j : Fin (2 ^ n)) :
    rightShiftMatC n i j = if j = i + 1 then 1 else 0 := by
  simp only [rightShiftMatC, Matrix.map_apply, rightShiftMat_apply]
  split_ifs <;> simp

end Papers.arxiv_2602_10589
