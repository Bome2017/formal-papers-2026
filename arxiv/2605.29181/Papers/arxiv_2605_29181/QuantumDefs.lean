module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2605_29181.Defs

/-!
# Quantum Representation, QNPU, Block-Encoding, and Complexity Definitions

Foundational definitions for quantum amplitude encoding of real finite element degree-of-freedom
vectors, Quantum Nonlinear Processing Unit (QNPU) operators, sparse circulant interpolation
matrices, exact unitary block encodings, Dirichlet boundary partitioning, circuit complexity, and
verification error metrics under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.RealReg`, `ketBasis`, `normalizeReg`, `ansatzPrepare`, `vqaCost`,
  `statePrepCost`: quantum amplitude encoding and variational state preparation.
- `Papers.arxiv_2605_29181.hadamardReg`, `diagMat`, `diagOp`, `cyclicShiftMat`,
  `cyclicShiftOp`: QNPU Hadamard-product, diagonal, and quantum adder operators.
- `Papers.arxiv_2605_29181.circulantBand2`, `circulantBand3`, `IsExactBlockEncoding`: sparse
  circulant shape-function matrices and exact `(α, a)`-block encodings.
- `Papers.arxiv_2605_29181.extendLeftDirichlet`, `extendRightDirichlet`,
  `extendBothDirichlet`: classical-quantum boundary degree-of-freedom partitions.
- `Papers.arxiv_2605_29181.circuitDepth`, `totalAlgorithmComplexity`, `IsStoppingTriggeredAt`,
  `relL2PercentError`, `gradMaxError`, `quantumTraceError`: complexity and verification metrics.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:quantum_rep}`,
  `\ref{sec:VQA_for_neohookean}`, `\ref{sec:complexity}`, and `\ref{sec:examples}`.

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2605_29181

open MeasureTheory Set
open scoped InnerProductSpace Matrix

/-! ### 1. Quantum Amplitude Encoding and Variational State Preparation -/

/-- Real `N`-dimensional Euclidean register `EuclideanSpace ℝ (Fin N)` representing real quantum
amplitude vectors on an `n`-qubit register (`N = 2^n`). -/
abbrev RealReg (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- Complex Euclidean register `EuclideanSpace ℂ ι` over a finite basis index type `ι`. -/
abbrev ComplexReg (ι : Type*) : Type _ := EuclideanSpace ℂ ι

/-- Computational basis ket `|k⟩` in `RealReg N`. -/
noncomputable def ketBasis (N : ℕ) (k : Fin N) : RealReg N := EuclideanSpace.single k (1 : ℝ)

theorem ketBasis_def (N : ℕ) (k : Fin N) : ketBasis N k = EuclideanSpace.single k (1 : ℝ) := by
  rfl

@[simp, grind =] theorem ketBasis_apply (N : ℕ) (k i : Fin N) :
    (ketBasis N k).ofLp i = if i = k then 1 else 0 := by
  simp [ketBasis_def]

/-- Normalized quantum amplitude vector `(‖p‖)⁻¹ • p` associated with `p : RealReg N`. -/
noncomputable def normalizeReg {N : ℕ} (p : RealReg N) : RealReg N := (‖p‖)⁻¹ • p

theorem normalizeReg_def {N : ℕ} (p : RealReg N) : normalizeReg p = (‖p‖)⁻¹ • p := by rfl

@[simp, grind =] theorem normalizeReg_apply {N : ℕ} (p : RealReg N) (i : Fin N) :
    (normalizeReg p).ofLp i = (‖p‖)⁻¹ * p.ofLp i := by rfl

/-- Real vector `lam0 • V(lam)|0⟩` prepared by scaling parameter `lam0` and parameterized
orthogonal ansatz circuit `V`. -/
noncomputable def ansatzPrepare {N m : ℕ} [NeZero N]
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) : RealReg N :=
  lam0 • V lam (ketBasis N 0)

theorem ansatzPrepare_def {N m : ℕ} [NeZero N]
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    ansatzPrepare V lam0 lam = lam0 • V lam (ketBasis N 0) := by rfl

/-- Variational quantum algorithm cost function `E (ansatzPrepare V lam0 lam)`. -/
noncomputable def vqaCost {N m : ℕ} [NeZero N] (E : RealReg N → ℝ)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) : ℝ :=
  E (ansatzPrepare V lam0 lam)

theorem vqaCost_def {N m : ℕ} [NeZero N] (E : RealReg N → ℝ)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) :
    vqaCost E V = fun lam0 lam ↦ E (ansatzPrepare V lam0 lam) := by rfl

@[simp, grind =] theorem vqaCost_apply {N m : ℕ} [NeZero N] (E : RealReg N → ℝ)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    vqaCost E V lam0 lam = E (ansatzPrepare V lam0 lam) := by rfl

/-- Euclidean state-preparation residual `‖f - lam0 • V(lam)|0⟩‖` for encoding `f : RealReg N`. -/
noncomputable def statePrepCost {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) : ℝ :=
  ‖f - ansatzPrepare V lam0 lam‖

theorem statePrepCost_def {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) :
    statePrepCost f V = fun lam0 lam ↦ ‖f - ansatzPrepare V lam0 lam‖ := by rfl

@[simp, grind =] theorem statePrepCost_apply {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    statePrepCost f V lam0 lam = ‖f - ansatzPrepare V lam0 lam‖ := by rfl

/-! ### 2. QNPU Operators, Sparse Circulant Matrices, and Block Encodings -/

/-- Entrywise (Hadamard) product `p ⊙ q` on `RealReg N`. -/
def hadamardReg {N : ℕ} (p q : RealReg N) : RealReg N :=
  WithLp.toLp 2 (fun i ↦ p.ofLp i * q.ofLp i)

theorem hadamardReg_def {N : ℕ} (p q : RealReg N) :
    hadamardReg p q = WithLp.toLp 2 (fun i ↦ p.ofLp i * q.ofLp i) := by rfl

@[simp, grind =] theorem hadamardReg_apply {N : ℕ} (p q : RealReg N) (i : Fin N) :
    (hadamardReg p q).ofLp i = p.ofLp i * q.ofLp i := by rfl

/-- Diagonal matrix `D_q = Matrix.diagonal q` associated with amplitude vector `q : RealReg N`. -/
def diagMat {N : ℕ} (q : RealReg N) : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal q.ofLp

theorem diagMat_def {N : ℕ} (q : RealReg N) : diagMat q = Matrix.diagonal q.ofLp := by rfl

@[simp, grind =] theorem diagMat_apply {N : ℕ} (q : RealReg N) (i j : Fin N) :
    diagMat q i j = Matrix.diagonal q.ofLp i j := by rfl

/-- Diagonal linear operator `D_q` on `RealReg N`. -/
noncomputable def diagOp {N : ℕ} (q : RealReg N) : RealReg N →ₗ[ℝ] RealReg N :=
  (diagMat q).toEuclideanLin

theorem diagOp_def {N : ℕ} (q : RealReg N) : diagOp q = (diagMat q).toEuclideanLin := by rfl

/-- Cyclic successor `(k + 1) mod N` on `Fin N`. -/
def cyclicShiftIndex {N : ℕ} (k : Fin N) : Fin N :=
  ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos k).ne')⟩

theorem cyclicShiftIndex_def {N : ℕ} (k : Fin N) :
    cyclicShiftIndex k =
      ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos k).ne')⟩ := by rfl

@[simp, grind =] theorem cyclicShiftIndex_val {N : ℕ} (k : Fin N) :
    (cyclicShiftIndex k).val = (k.val + 1) % N := by rfl

/-- Matrix of the quantum adder (cyclic shift) operator `\widehat{A}` satisfying
`(\widehat{A} p)_k = p_{(k + 1) mod N}`. -/
def cyclicShiftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j = cyclicShiftIndex i then 1 else 0

theorem cyclicShiftMat_def (N : ℕ) :
    cyclicShiftMat N = Matrix.of fun i j ↦ if j = cyclicShiftIndex i then 1 else 0 := by rfl

@[simp, grind =] theorem cyclicShiftMat_apply (N : ℕ) (i j : Fin N) :
    cyclicShiftMat N i j = if j = cyclicShiftIndex i then 1 else 0 := by rfl

/-- Quantum adder (cyclic shift) linear operator `\widehat{A}` on `RealReg N`. -/
noncomputable def cyclicShiftOp (N : ℕ) : RealReg N →ₗ[ℝ] RealReg N :=
  (cyclicShiftMat N).toEuclideanLin

theorem cyclicShiftOp_def (N : ℕ) : cyclicShiftOp N = (cyclicShiftMat N).toEuclideanLin := by rfl

/-- Sparse two-band circulant interpolation matrix `a0 • I + a1 • \widehat{A}`. -/
def circulantBand2 (N : ℕ) (a0 a1 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  a0 • (1 : Matrix (Fin N) (Fin N) ℝ) + a1 • cyclicShiftMat N

theorem circulantBand2_def (N : ℕ) (a0 a1 : ℝ) :
    circulantBand2 N a0 a1 = a0 • (1 : Matrix (Fin N) (Fin N) ℝ) + a1 • cyclicShiftMat N := by rfl

/-- Sparse three-band circulant interpolation matrix
`b0 • I + b1 • \widehat{A} + b2 • \widehat{A}^2` for second-order finite element shape functions. -/
def circulantBand3 (N : ℕ) (b0 b1 b2 : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  b0 • (1 : Matrix (Fin N) (Fin N) ℝ) + b1 • cyclicShiftMat N + b2 • (cyclicShiftMat N ^ 2)

theorem circulantBand3_def (N : ℕ) (b0 b1 b2 : ℝ) :
    circulantBand3 N b0 b1 b2 =
      b0 • (1 : Matrix (Fin N) (Fin N) ℝ) + b1 • cyclicShiftMat N +
        b2 • (cyclicShiftMat N ^ 2) := by rfl

/-- Exact `(α, a)`-block encoding of an `N × N` operator `A` inside a unitary matrix `U` acting on
`a` ancilla qubits (`Fin (2^a)`) tensored with an `N`-dimensional system register. -/
abbrev IsExactBlockEncoding {N : ℕ} (a : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ) : Prop :=
  QuantumInformation.IsUnitaryBlockEncoding U (0 : Fin (2 ^ a)) A α

theorem isExactBlockEncoding_def {N : ℕ} (a : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ) :
    IsExactBlockEncoding a α A U =
      QuantumInformation.IsUnitaryBlockEncoding U (0 : Fin (2 ^ a)) A α := by rfl

theorem isExactBlockEncoding_iff {N : ℕ} (a : ℕ) (α : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ) :
    IsExactBlockEncoding a α A U ↔
      0 < α ∧ U ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin N) ℂ ∧
        ∀ i j : Fin N,
          U (⟨0, Nat.two_pow_pos a⟩, i) (⟨0, Nat.two_pow_pos a⟩, j) = A i j / (α : ℂ) := by
  rw [isExactBlockEncoding_def, QuantumInformation.isUnitaryBlockEncoding_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j
    simpa [QuantumInformation.topLeftBlock_apply, div_eq_inv_mul, Fin.zero_eta] using
      congrFun (congrFun h i) j
  · intro h
    ext i j
    simpa [QuantumInformation.topLeftBlock_apply, div_eq_inv_mul, Fin.zero_eta] using h i j

/-! ### 3. Dirichlet Degree-of-Freedom Partitions, Complexity, and Error Metrics -/

/-- Partition `(uBar, v)` for a prescribed left Dirichlet boundary value `u_0 = uBar`. -/
def extendLeftDirichlet {N : ℕ} (uBar : ℝ) (v : RealReg N) : Fin (N + 1) → ℝ :=
  Fin.cons uBar v.ofLp

theorem extendLeftDirichlet_def {N : ℕ} (uBar : ℝ) (v : RealReg N) :
    extendLeftDirichlet uBar v = Fin.cons uBar v.ofLp := by rfl

@[simp, grind =] theorem extendLeftDirichlet_zero {N : ℕ} (uBar : ℝ) (v : RealReg N) :
    extendLeftDirichlet uBar v 0 = uBar := by rfl

@[simp, grind =] theorem extendLeftDirichlet_succ {N : ℕ} (uBar : ℝ) (v : RealReg N) (i : Fin N) :
    extendLeftDirichlet uBar v i.succ = v.ofLp i := by rfl

/-- Partition `(v, uBarR)` for a prescribed right Dirichlet boundary value. -/
def extendRightDirichlet {N : ℕ} (v : RealReg N) (uBarR : ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc v.ofLp uBarR

theorem extendRightDirichlet_def {N : ℕ} (v : RealReg N) (uBarR : ℝ) :
    extendRightDirichlet v uBarR = Fin.snoc v.ofLp uBarR := by rfl

/-- Partition `(uBarL, v, uBarR)` for prescribed Dirichlet boundary values at both ends. -/
def extendBothDirichlet {N : ℕ} (uBarL : ℝ) (v : RealReg N) (uBarR : ℝ) : Fin (N + 2) → ℝ :=
  Fin.cons uBarL (Fin.snoc v.ofLp uBarR)

theorem extendBothDirichlet_def {N : ℕ} (uBarL : ℝ) (v : RealReg N) (uBarR : ℝ) :
    extendBothDirichlet uBarL v uBarR = Fin.cons uBarL (Fin.snoc v.ofLp uBarR) := by rfl

/-- Total quantum circuit depth `dInput + dQnpu + dBe`. -/
def circuitDepth (dInput dQnpu dBe : ℕ) : ℕ := dInput + dQnpu + dBe

theorem circuitDepth_def (dInput dQnpu dBe : ℕ) :
    circuitDepth dInput dQnpu dBe = dInput + dQnpu + dBe := by rfl

@[simp, grind =] theorem circuitDepth_apply (dInput dQnpu dBe : ℕ) :
    circuitDepth dInput dQnpu dBe = dInput + dQnpu + dBe := by rfl

/-- Total gate-shot algorithm cost `tIt * nEvalPerIt * nCircPerEval * shots * dCirc`. -/
def totalAlgorithmComplexity (tIt nEvalPerIt nCircPerEval shots dCirc : ℕ) : ℕ :=
  tIt * nEvalPerIt * nCircPerEval * shots * dCirc

theorem totalAlgorithmComplexity_def (tIt nEvalPerIt nCircPerEval shots dCirc : ℕ) :
    totalAlgorithmComplexity tIt nEvalPerIt nCircPerEval shots dCirc =
      tIt * nEvalPerIt * nCircPerEval * shots * dCirc := by rfl

@[simp, grind =] theorem totalAlgorithmComplexity_apply
    (tIt nEvalPerIt nCircPerEval shots dCirc : ℕ) :
    totalAlgorithmComplexity tIt nEvalPerIt nCircPerEval shots dCirc =
      tIt * nEvalPerIt * nCircPerEval * shots * dCirc := by rfl

/-- Cost-variation stopping condition at classical optimizer step `k`. -/
def IsStoppingTriggeredAt (C : ℕ → ℝ) (k : ℕ) : Prop :=
  (1 ≤ k ∧ |C k - C (k - 1)| < (1e-8 : ℝ)) ∨
    (3 ≤ k ∧ |C k - C (k - 1)| < (1e-7 : ℝ) ∧ |C (k - 1) - C (k - 2)| < (1e-7 : ℝ) ∧
      |C (k - 2) - C (k - 3)| < (1e-7 : ℝ))

theorem isStoppingTriggeredAt_def (C : ℕ → ℝ) (k : ℕ) :
    IsStoppingTriggeredAt C k =
      ((1 ≤ k ∧ |C k - C (k - 1)| < (1e-8 : ℝ)) ∨
        (3 ≤ k ∧ |C k - C (k - 1)| < (1e-7 : ℝ) ∧ |C (k - 1) - C (k - 2)| < (1e-7 : ℝ) ∧
          |C (k - 2) - C (k - 3)| < (1e-7 : ℝ))) := by rfl

@[simp, grind =] theorem isStoppingTriggeredAt_iff (C : ℕ → ℝ) (k : ℕ) :
    IsStoppingTriggeredAt C k ↔
      (1 ≤ k ∧ |C k - C (k - 1)| < (1e-8 : ℝ)) ∨
        (3 ≤ k ∧ |C k - C (k - 1)| < (1e-7 : ℝ) ∧ |C (k - 1) - C (k - 2)| < (1e-7 : ℝ) ∧
          |C (k - 2) - C (k - 3)| < (1e-7 : ℝ)) := by rfl

/-- Percentage relative `L²` displacement error on `[0, L]` relative to `uNls`. -/
noncomputable def relL2PercentError (L : ℝ) (uVq uNls : ℝ → ℝ) : ℝ :=
  (Real.sqrt (∫ x in (0 : ℝ)..L, (uVq x - uNls x) ^ 2) /
    Real.sqrt (∫ x in (0 : ℝ)..L, (uNls x) ^ 2)) * 100

theorem relL2PercentError_def (L : ℝ) (uVq uNls : ℝ → ℝ) :
    relL2PercentError L uVq uNls =
      (Real.sqrt (∫ x in (0 : ℝ)..L, (uVq x - uNls x) ^ 2) /
        Real.sqrt (∫ x in (0 : ℝ)..L, (uNls x) ^ 2)) * 100 := by rfl

@[simp, grind =] theorem relL2PercentError_apply (L : ℝ) (uVq uNls : ℝ → ℝ) :
    relL2PercentError L uVq uNls =
      (Real.sqrt (∫ x in (0 : ℝ)..L, (uVq x - uNls x) ^ 2) /
        Real.sqrt (∫ x in (0 : ℝ)..L, (uNls x) ^ 2)) * 100 := by rfl

/-- Supremum displacement-gradient deviation on `[0, L]` between `duVq` and `duNls`. -/
noncomputable def gradMaxError (L : ℝ) (duVq duNls : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |duVq x - duNls x|) '' Icc 0 L)

theorem gradMaxError_def (L : ℝ) (duVq duNls : ℝ → ℝ) :
    gradMaxError L duVq duNls = sSup ((fun x ↦ |duVq x - duNls x|) '' Icc 0 L) := by rfl

@[simp, grind =] theorem gradMaxError_apply (L : ℝ) (duVq duNls : ℝ → ℝ) :
    gradMaxError L duVq duNls = sSup ((fun x ↦ |duVq x - duNls x|) '' Icc 0 L) := by rfl

/-- Pure-state quantum trace distance `√(1 - |⟨uVqHat, uClHat⟩|^2)` isolating VQA optimization and
ansatz expressivity error from classical energy minimization. -/
noncomputable def quantumTraceError {N : ℕ} (uVqHat uClHat : RealReg N) : ℝ :=
  Real.sqrt (1 - (⟪uVqHat, uClHat⟫_ℝ) ^ 2)

theorem quantumTraceError_def {N : ℕ} (uVqHat uClHat : RealReg N) :
    quantumTraceError uVqHat uClHat = Real.sqrt (1 - (⟪uVqHat, uClHat⟫_ℝ) ^ 2) := by rfl

@[simp, grind =] theorem quantumTraceError_apply {N : ℕ} (uVqHat uClHat : RealReg N) :
    quantumTraceError uVqHat uClHat = Real.sqrt (1 - (⟪uVqHat, uClHat⟫_ℝ) ^ 2) := by rfl

end Papers.arxiv_2605_29181
