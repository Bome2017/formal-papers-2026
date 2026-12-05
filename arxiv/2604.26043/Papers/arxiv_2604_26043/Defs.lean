module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Adaptive vs. Non-Adaptive Pauli Tomography (`arXiv:2604.26043`)

This module formalizes the measurement architecture, structured prefix/tree state family, and
adaptive / non-adaptive single-copy measurement protocol models from Section 2 (`sec:setup_main`)
of Goldar, Qin, Zhu, Gong, and Wakin, *An Exponential Advantage for Adaptive Tomography of
Structured States under Pauli Basis Measurements* (`arXiv:2604.26043`).

## Main definitions

* `PauliAxis`, `BasisString`, `Outcome`, `QubitMatrix`: single-qubit Pauli axes `{X, Y, Z}`,
  length-`n` measurement settings, bit-string outcomes, and `2^n × 2^n` complex matrices.
* `pauliMatrix`, `pauliDiagUnitary`, `localProj`: single-qubit Pauli observables built directly
  from `Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`, their diagonalizing unitaries, and rank-one
  eigenprojectors.
* `tensorProd`: `n`-fold Kronecker tensor product of single-qubit matrices on `Fin n → Bool`.
* `pauliPOVM`, `bornProb`, `bornPMF`: product-Pauli basis measurement POVM and Born-rule outcome
  law via `Cslib.Quantum.POVM.measureDensity`.
* `prefixPauli`, `prefixState`, `maxMixedState`, `IsPhysicalFamily`, `prefixStat`: prefix Pauli
  observables $P_b^{(k)}$, the prefix/tree state family $\mathcal{F}_n(\alpha, \beta)$
  (`eq:prefix_family_main`), and the scalar prefix statistic $S_{k,b}(o)$ (`eq:Skb`).
* `AdaptiveProtocol`, `NonAdaptiveProtocol`: general (possibly randomized) `M`-copy single-shot
  adaptive and non-adaptive product-Pauli measurement protocols and their `(ε, η)`-accuracy.
* `binaryKL`: the symmetric binary KL function $\mathrm{kl}(\alpha)$ from Theorem 2.
-/

public section

namespace Papers.arxiv_2604_26043

open Matrix Finset Cslib.Quantum
open scoped BigOperators ENNReal MatrixOrder ComplexOrder

/-! ### Pauli axes, basis strings, outcomes, and single-qubit operators -/

/-- The three single-qubit Pauli measurement axes `X`, `Y`, `Z`. -/
inductive PauliAxis : Type
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

namespace PauliAxis

/-- Equivalence between `PauliAxis` and `Fin 3`. -/
def equivFin3 : PauliAxis ≃ Fin 3 where
  toFun
    | .X => 0
    | .Y => 1
    | .Z => 2
  invFun
    | ⟨0, _⟩ => .X
    | ⟨1, _⟩ => .Y
    | ⟨2, _⟩ => .Z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PauliAxis := Fintype.ofEquiv (Fin 3) equivFin3.symm

instance : MeasurableSpace PauliAxis := ⊤

instance : MeasurableSingletonClass PauliAxis := ⟨fun _ => trivial⟩

@[simp] theorem card_pauliAxis : Fintype.card PauliAxis = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Exhaustive enumeration of `PauliAxis` as a `Finset`. -/
theorem univ_eq : (Finset.univ : Finset PauliAxis) = {.X, .Y, .Z} := by
  ext a
  cases a <;> simp

end PauliAxis

/-- A product-Pauli measurement basis string $b \in \{X, Y, Z\}^n$. -/
abbrev BasisString (n : ℕ) : Type := Fin n → PauliAxis

/-- A single-shot measurement outcome bit string $o \in \{0, 1\}^n$ (`false` = `0`, `true` = `1`).
-/
abbrev Outcome (n : ℕ) : Type := Fin n → Bool

/-- Linear operators (and density matrices) on the `n`-qubit Hilbert space
$(\mathbb{C}^2)^{\otimes n}$. -/
abbrev QubitMatrix (n : ℕ) : Type := Matrix (Outcome n) (Outcome n) ℂ

/-- Single-qubit Pauli matrix $\sigma_a$ for $a \in \{X, Y, Z\}$, reusing `Cslib.Quantum`. -/
noncomputable def pauliMatrix : PauliAxis → Matrix Bool Bool ℂ
  | .X => Cslib.Quantum.pauliX
  | .Y => Cslib.Quantum.pauliY
  | .Z => Cslib.Quantum.pauliZ

@[simp] theorem pauliMatrix_X : pauliMatrix .X = Cslib.Quantum.pauliX := by rfl
@[simp] theorem pauliMatrix_Y : pauliMatrix .Y = Cslib.Quantum.pauliY := by rfl
@[simp] theorem pauliMatrix_Z : pauliMatrix .Z = Cslib.Quantum.pauliZ := by rfl

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMatrix_isHermitian (a : PauliAxis) : (pauliMatrix a).IsHermitian := by
  cases a
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity. -/
@[simp] theorem pauliMatrix_mul_self (a : PauliAxis) : pauliMatrix a * pauliMatrix a = 1 := by
  cases a
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

/-- Every single-qubit Pauli matrix is unitary. -/
theorem pauliMatrix_mem_unitaryGroup (a : PauliAxis) :
    pauliMatrix a ∈ unitaryGroup Bool ℂ := by
  cases a
  · exact pauliX_mem_unitaryGroup
  · exact pauliY_mem_unitaryGroup
  · exact pauliZ_mem_unitaryGroup

/-- Every single-qubit Pauli matrix is traceless. -/
@[simp] theorem trace_pauliMatrix (a : PauliAxis) : (pauliMatrix a).trace = 0 := by
  cases a <;>
    simp [Matrix.trace, pauliMatrix, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices:
$\mathrm{Tr}(\sigma_a \sigma_b) = 2 \delta_{a, b}$. -/
theorem trace_pauliMatrix_mul (a b : PauliAxis) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  cases a <;> cases b <;>
    simp [Matrix.trace, Matrix.mul_apply, pauliMatrix, pauliX_apply, pauliY_apply,
      pauliZ_apply] <;> ring

/-- Single-qubit sign eigenvalue $\lambda(o) = (-1)^o \in \{+1, -1\}$
(`false ↦ +1`, `true ↦ -1`). -/
def bitSign (c : Bool) : ℝ :=
  if c then -1 else 1

@[simp] theorem bitSign_false : bitSign false = 1 := by rfl
@[simp] theorem bitSign_true : bitSign true = -1 := by rfl

@[simp] theorem abs_bitSign (c : Bool) : |bitSign c| = 1 := by
  cases c <;> simp [bitSign]

@[simp] theorem bitSign_sq (c : Bool) : bitSign c ^ 2 = 1 := by
  cases c <;> simp [bitSign]

@[simp] theorem bitSign_mul_self (c : Bool) : bitSign c * bitSign c = 1 := by
  cases c <;> simp [bitSign]

@[simp] theorem bitSign_not (c : Bool) : bitSign (!c) = -bitSign c := by
  cases c <;> simp [bitSign]

/-- Single-qubit unitary `U_a` satisfying $U_a^\dagger \sigma_a U_a = \sigma_Z$. -/
noncomputable def pauliDiagUnitary : PauliAxis → Matrix Bool Bool ℂ
  | .X => Matrix.of fun i j => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (if i && j then -1 else 1)
  | .Y => Matrix.of fun i j => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      (if i then (if j then -Complex.I else Complex.I) else 1)
  | .Z => 1

private theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `pauliDiagUnitary a` is unitary for every Pauli axis `a`. -/
theorem pauliDiagUnitary_mem_unitaryGroup (a : PauliAxis) :
    pauliDiagUnitary a ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  cases a
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, pauliDiagUnitary] <;>
      ring_nf <;> norm_num [sqrt_two_sq]
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, pauliDiagUnitary] <;>
      ring_nf <;> norm_num [sqrt_two_sq, Complex.I_sq]
  · simp [pauliDiagUnitary]

/-- `pauliDiagUnitary a` diagonalizes `pauliMatrix a` into `pauliZ`. -/
theorem pauliDiagUnitary_conj_pauliMatrix (a : PauliAxis) :
    (pauliDiagUnitary a)ᴴ * pauliMatrix a * pauliDiagUnitary a = pauliZ := by
  cases a
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_bool, Fintype.sum_bool]
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, pauliDiagUnitary, pauliMatrix, pauliX_apply,
        pauliZ_apply] <;>
      ring_nf <;> norm_num [sqrt_two_sq]
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_bool, Fintype.sum_bool]
    cases i <;> cases j <;>
      simp [Matrix.conjTranspose_apply, pauliDiagUnitary, pauliMatrix, pauliY_apply,
        pauliZ_apply] <;>
      ring_nf <;> norm_num [sqrt_two_sq, Complex.I_sq]
  · simp [pauliDiagUnitary, pauliMatrix]

/-- Single-qubit rank-one eigenprojector $\pi_c^{(a)} = \frac{1}{2}(I + (-1)^c \sigma_a)$. -/
noncomputable def localProj (a : PauliAxis) (c : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (1 + (bitSign c : ℂ) • pauliMatrix a)

/-- Formula for the single-qubit rank-one eigenprojector. -/
theorem localProj_eq_smul (a : PauliAxis) (c : Bool) :
    localProj a c = (2⁻¹ : ℂ) • (1 + (bitSign c : ℂ) • pauliMatrix a) := by
  rfl

/-- `localProj a c` is the unitary conjugate of the computational-basis projector `|c⟩⟨c|`. -/
theorem localProj_eq_conj_single (a : PauliAxis) (c : Bool) :
    localProj a c =
      pauliDiagUnitary a * Matrix.single c c (1 : ℂ) * (pauliDiagUnitary a)ᴴ := by
  have hU := pauliDiagUnitary_mem_unitaryGroup a
  have hUU : pauliDiagUnitary a * (pauliDiagUnitary a)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : (pauliDiagUnitary a)ᴴ * pauliDiagUnitary a = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  have hdiag : (pauliDiagUnitary a)ᴴ * localProj a c * pauliDiagUnitary a =
      Matrix.single c c (1 : ℂ) := by
    unfold localProj
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hU'U, Matrix.mul_smul, Matrix.smul_mul,
      pauliDiagUnitary_conj_pauliMatrix]
    ext i j
    cases c <;> cases i <;> cases j <;>
      simp [bitSign, pauliZ_apply, Matrix.single] <;> norm_num
  calc
    localProj a c
        = 1 * localProj a c * 1 := by simp
    _ = (pauliDiagUnitary a * (pauliDiagUnitary a)ᴴ) * localProj a c *
          (pauliDiagUnitary a * (pauliDiagUnitary a)ᴴ) := by rw [hUU]
    _ = pauliDiagUnitary a * ((pauliDiagUnitary a)ᴴ * localProj a c * pauliDiagUnitary a) *
          (pauliDiagUnitary a)ᴴ := by simp [Matrix.mul_assoc]
    _ = pauliDiagUnitary a * Matrix.single c c (1 : ℂ) * (pauliDiagUnitary a)ᴴ := by
          rw [hdiag]

/-- Every single-qubit Pauli eigenprojector is positive semidefinite. -/
theorem localProj_posSemidef (a : PauliAxis) (c : Bool) : (localProj a c).PosSemidef := by
  rw [localProj_eq_conj_single]
  have hsingle : (Matrix.single c c (1 : ℂ) : Matrix Bool Bool ℂ) =
      (Matrix.single c c (1 : ℂ))ᴴ * Matrix.single c c (1 : ℂ) := by
    ext i j
    cases c <;> cases i <;> cases j <;>
      simp [Matrix.single, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hEq : pauliDiagUnitary a * Matrix.single c c (1 : ℂ) * (pauliDiagUnitary a)ᴴ =
      (Matrix.single c c (1 : ℂ) * (pauliDiagUnitary a)ᴴ)ᴴ *
        (Matrix.single c c (1 : ℂ) * (pauliDiagUnitary a)ᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single c c (1 : ℂ))ᴴ, ← hsingle]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The two eigenprojectors of $\sigma_a$ sum to the identity. -/
theorem sum_localProj (a : PauliAxis) : ∑ c : Bool, localProj a c = 1 := by
  simp only [Fintype.sum_bool, localProj, bitSign_true, bitSign_false]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
  ring

/-- Eigenvalue action: $\sigma_a \pi_c^{(a)} = (-1)^c \pi_c^{(a)}$. -/
theorem pauliMatrix_mul_localProj (a : PauliAxis) (c : Bool) :
    pauliMatrix a * localProj a c = (bitSign c : ℂ) • localProj a c := by
  unfold localProj
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    pauliMatrix_mul_self, smul_smul, smul_add, smul_smul, smul_add, smul_smul]
  have hsq : (bitSign c : ℂ) * (bitSign c : ℂ) = 1 := by
    norm_cast
    exact bitSign_mul_self c
  rw [mul_comm (bitSign c : ℂ) (2⁻¹ : ℂ), mul_assoc (2⁻¹ : ℂ), hsq, mul_one, add_comm]

/-- Trace of a single-qubit eigenprojector is `1`. -/
@[simp] theorem trace_localProj (a : PauliAxis) (c : Bool) :
    (localProj a c).trace = 1 := by
  simp only [localProj, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    trace_pauliMatrix, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
  norm_num

/-- Trace of a single-qubit eigenprojector against any Pauli matrix:
$\mathrm{Tr}(\pi_c^{(a)} \sigma_b) = (-1)^c \delta_{a, b}$. -/
theorem trace_localProj_mul_pauliMatrix (a b : PauliAxis) (c : Bool) :
    (localProj a c * pauliMatrix b).trace = if a = b then (bitSign c : ℂ) else 0 := by
  unfold localProj
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_add, trace_pauliMatrix, zero_add,
    Matrix.trace_smul, trace_pauliMatrix_mul]
  split_ifs
  · simp only [smul_eq_mul]
    ring
  · simp

/-! ### `n`-fold Kronecker tensor product on `Fin n → Bool` -/

/-- `n`-fold tensor product $\bigotimes_{i=0}^{n-1} A_i$ of single-qubit matrices acting on
`Fin n → Bool`. -/
def tensorProd {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) : QubitMatrix n :=
  fun x y => ∏ i : Fin n, A i (x i) (y i)

@[simp] theorem tensorProd_apply {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ)
    (x y : Outcome n) :
    tensorProd A x y = ∏ i : Fin n, A i (x i) (y i) := by
  rfl

/-- Tensor product of identities is the identity matrix. -/
@[simp] theorem tensorProd_one {n : ℕ} :
    tensorProd (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [tensorProd]
  · have ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    simp only [tensorProd, Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Mixed-product law: $(\bigotimes_i A_i)(\bigotimes_i B_i) = \bigotimes_i (A_i B_i)$. -/
theorem tensorProd_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProd A * tensorProd B = tensorProd (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorProd_apply]
  have h1 : ∀ z : Outcome n,
      (∏ i : Fin n, A i (x i) (z i)) * (∏ i : Fin n, B i (z i) (y i)) =
        ∏ i : Fin n, A i (x i) (z i) * B i (z i) (y i) := fun z =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum fun i b => A i (x i) b * B i b (y i)).symm

/-- Multiplicativity of trace under `n`-fold tensor products. -/
theorem trace_tensorProd {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProd A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorProd_apply]
  exact (Fintype.prod_sum fun i b => A i b b).symm

/-- Conjugate transpose distributes over `n`-fold tensor products. -/
theorem tensorProd_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProd A)ᴴ = tensorProd (fun i => (A i)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply, tensorProd_apply]

/-- Tensor product of Hermitian matrices is Hermitian. -/
theorem tensorProd_isHermitian {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (tensorProd A).IsHermitian := by
  rw [Matrix.IsHermitian, tensorProd_conjTranspose]
  congr 1
  funext i
  exact hA i

/-- Tensor product of unitary matrices is unitary. -/
theorem tensorProd_mem_unitaryGroup {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, A i ∈ unitaryGroup Bool ℂ) :
    tensorProd A ∈ unitaryGroup (Outcome n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, tensorProd_conjTranspose,
    tensorProd_mul]
  have h1 : (fun i => (A i)ᴴ * A i) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext i
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hA i)
  rw [h1, tensorProd_one]

/-- Tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem tensorProd_posSemidef {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (tensorProd A).PosSemidef := by
  let B : Fin n → Matrix Bool Bool ℂ := fun i => CFC.sqrt (A i)
  have hB : ∀ i, (B i)ᴴ * B i = A i := fun i => by
    have hBpsd : (B i).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A i))
    rw [hBpsd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self (A i) (hA i).nonneg
  have hEq : tensorProd A = (tensorProd B)ᴴ * tensorProd B := by
    rw [tensorProd_conjTranspose, tensorProd_mul]
    congr 1
    funext i
    exact (hB i).symm
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self (tensorProd B)

/-- Summing a product-indexed family of tensor products factors into a tensor product of sums. -/
theorem sum_tensorProd {n : ℕ} (F : Fin n → Bool → Matrix Bool Bool ℂ) :
    (∑ o : Outcome n, tensorProd (fun i => F i (o i))) =
      tensorProd (fun i => ∑ c : Bool, F i c) := by
  ext x y
  simp only [Matrix.sum_apply, tensorProd_apply]
  exact (Fintype.prod_sum fun i c => F i c (x i) (y i)).symm

/-! ### Product-Pauli POVM and Born-rule measurement model -/

/-- The rank-one product measurement projector $\Pi_o^{(b)} = \bigotimes_{i=1}^n \pi_{o_i}^{(b_i)}$
for basis setting $b$ and outcome $o$. -/
noncomputable def productProj {n : ℕ} (b : BasisString n) (o : Outcome n) : QubitMatrix n :=
  tensorProd (fun i => localProj (b i) (o i))

/-- Product measurement projector expanded as an `n`-fold tensor product. -/
theorem productProj_eq_tensorProd {n : ℕ} (b : BasisString n) (o : Outcome n) :
    productProj b o = tensorProd (fun i => localProj (b i) (o i)) := by
  rfl

/-- Product-Pauli basis measurement POVM $\{\Pi_o^{(b)}\}_{o \in \{0,1\}^n}$ as a genuine
`Cslib.Quantum.POVM`. -/
noncomputable def pauliPOVM {n : ℕ} (b : BasisString n) :
    Cslib.Quantum.POVM (Outcome n) (Outcome n) where
  effect := productProj b
  posSemidef o := tensorProd_posSemidef (fun i => localProj_posSemidef (b i) (o i))
  sum_effect := by
    simp only [productProj, sum_tensorProd, sum_localProj, tensorProd_one]

@[simp] theorem pauliPOVM_effect {n : ℕ} (b : BasisString n) (o : Outcome n) :
    (pauliPOVM b).effect o = productProj b o := by
  rfl

/-- The product-Pauli projectors form a resolution of the identity. -/
theorem sum_productProj {n : ℕ} (b : BasisString n) :
    ∑ o : Outcome n, productProj b o = 1 :=
  (pauliPOVM b).sum_effect

/-- Born-rule probability $p(o \mid b, \rho) = \mathrm{Re}\,\mathrm{Tr}(\Pi_o^{(b)} \rho)$ of
observing outcome $o$ when measuring $\rho$ in product-Pauli basis $b$. -/
noncomputable def bornProb {n : ℕ} (b : BasisString n) (ρ : QubitMatrix n) (o : Outcome n) : ℝ :=
  (pauliPOVM b).densityProb ρ o

theorem bornProb_eq_re_trace {n : ℕ} (b : BasisString n) (ρ : QubitMatrix n) (o : Outcome n) :
    bornProb b ρ o = (productProj b o * ρ).trace.re := by
  rfl

theorem bornProb_nonneg {n : ℕ} (b : BasisString n) {ρ : QubitMatrix n}
    (hρ : ρ.PosSemidef) (o : Outcome n) : 0 ≤ bornProb b ρ o :=
  (pauliPOVM b).densityProb_nonneg hρ o

theorem sum_bornProb {n : ℕ} (b : BasisString n) {ρ : QubitMatrix n} (hρ : IsDensityMatrix ρ) :
    ∑ o : Outcome n, bornProb b ρ o = 1 := by
  have h := (pauliPOVM b).sum_densityProb ρ
  rw [hρ.trace_eq_one, Complex.one_re] at h
  exact h

/-- One-shot Born-rule outcome distribution $p(\cdot \mid b, \rho) \in \mathrm{PMF}(\{0,1\}^n)$
obtained via `Cslib.Quantum.POVM.measureDensity`. -/
noncomputable def bornPMF {n : ℕ} (b : BasisString n) (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) : PMF (Outcome n) :=
  (pauliPOVM b).measureDensity ρ hρ

@[simp] theorem bornPMF_apply {n : ℕ} (b : BasisString n) (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (o : Outcome n) :
    bornPMF b ρ hρ o = ENNReal.ofReal (bornProb b ρ o) :=
  (pauliPOVM b).measureDensity_apply ρ hρ o

theorem bornPMF_toReal {n : ℕ} (b : BasisString n) (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (o : Outcome n) :
    (bornPMF b ρ hρ o).toReal = bornProb b ρ o := by
  rw [bornPMF_apply, ENNReal.toReal_ofReal (bornProb_nonneg b hρ.posSemidef o)]

/-! ### The prefix/tree Pauli operators, state family, and prefix statistics -/

/-- Prefix Pauli operator $P_b^{(k)} = (\bigotimes_{i=1}^k \sigma_{b_i}) \otimes I^{\otimes (n-k)}$.
Here `k : ℕ` counts the number of leading active Pauli coordinates (`0 ≤ k ≤ n`). -/
noncomputable def prefixPauli {n : ℕ} (b : BasisString n) (k : ℕ) : QubitMatrix n :=
  tensorProd (fun i : Fin n => if i.1 < k then pauliMatrix (b i) else 1)

theorem prefixPauli_eq_tensorProd {n : ℕ} (b : BasisString n) (k : ℕ) :
    prefixPauli b k =
      tensorProd (fun i : Fin n => if i.1 < k then pauliMatrix (b i) else 1) := by
  rfl

/-- Every prefix Pauli operator is Hermitian. -/
theorem prefixPauli_isHermitian {n : ℕ} (b : BasisString n) (k : ℕ) :
    (prefixPauli b k).IsHermitian := by
  refine tensorProd_isHermitian fun i => ?_
  split_ifs
  · exact pauliMatrix_isHermitian (b i)
  · exact Matrix.isHermitian_one

/-- Every prefix Pauli operator squares to the identity. -/
@[simp] theorem prefixPauli_mul_self {n : ℕ} (b : BasisString n) (k : ℕ) :
    prefixPauli b k * prefixPauli b k = 1 := by
  unfold prefixPauli
  rw [tensorProd_mul]
  have h1 : (fun i : Fin n =>
      (if i.1 < k then pauliMatrix (b i) else 1) *
        (if i.1 < k then pauliMatrix (b i) else 1)) = fun _ => 1 := by
    funext i
    split_ifs <;> simp
  rw [h1, tensorProd_one]

/-- Every prefix Pauli operator is unitary. -/
theorem prefixPauli_mem_unitaryGroup {n : ℕ} (b : BasisString n) (k : ℕ) :
    prefixPauli b k ∈ unitaryGroup (Outcome n) ℂ := by
  refine tensorProd_mem_unitaryGroup fun i => ?_
  split_ifs
  · exact pauliMatrix_mem_unitaryGroup (b i)
  · exact one_mem _

/-- Every non-empty prefix Pauli operator (`1 ≤ k` and `1 ≤ n`) is traceless. -/
theorem trace_prefixPauli {n : ℕ} (hn : 1 ≤ n) (b : BasisString n) {k : ℕ} (hk : 1 ≤ k) :
    (prefixPauli b k).trace = 0 := by
  unfold prefixPauli
  rw [trace_tensorProd]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
  have hpos : 0 < k := hk
  simp [hpos]

/-- Hilbert–Schmidt orthogonality of prefix Pauli operators (`1 ≤ k, j ≤ n`):
$\mathrm{Tr}(P_b^{(k)} P_{b'}^{(j)}) = 2^n$ if $k = j$ and $b, b'$ agree on the first $k$
coordinates, and $0$ otherwise. -/
theorem trace_prefixPauli_mul {n : ℕ} (b b' : BasisString n) {k j : ℕ}
    (hk : k ≤ n) (hj : j ≤ n) :
    (prefixPauli b k * prefixPauli b' j).trace =
      if k = j ∧ ∀ i : Fin n, i.1 < k → b i = b' i then ((2 ^ n : ℕ) : ℂ) else 0 := by
  unfold prefixPauli
  rw [tensorProd_mul, trace_tensorProd]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hagree⟩
    have hfac : ∀ i : Fin n,
        ((if i.1 < k then pauliMatrix (b i) else 1) *
          (if i.1 < k then pauliMatrix (b' i) else 1)).trace = 2 := by
      intro i
      split_ifs with hik
      · rw [hagree i hik, trace_pauliMatrix_mul]
        simp
      · simp
    rw [Finset.prod_congr rfl (fun i _ => hfac i)]
    simp
  · push Not at hcond
    by_cases hkj : k = j
    · obtain ⟨i, hik, hne⟩ := hcond hkj
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [← hkj]
      simp [hik, trace_pauliMatrix_mul, hne]
    · rcases lt_or_gt_of_ne hkj with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, lt_of_lt_of_le hlt hj⟩ : Fin n)) ?_
        simp [hlt]
      · refine Finset.prod_eq_zero (Finset.mem_univ (⟨j, lt_of_lt_of_le hgt hk⟩ : Fin n)) ?_
        simp [hgt]

/-- Scalar prefix statistic $S_{k, b}(o) = \prod_{i=0}^{k-1} (-1)^{o_i} \in \{+1, -1\}$
(`eq:Skb`). Note that as a function of the outcome bit string $o \in \{0, 1\}^n$, the local
eigenvalue $\lambda_i(o_i) = (-1)^{o_i}$ depends only on $o_i$. -/
def prefixStat {n : ℕ} (k : ℕ) (o : Outcome n) : ℝ :=
  ∏ i : Fin n, if i.1 < k then bitSign (o i) else 1

theorem prefixStat_eq_prod {n : ℕ} (k : ℕ) (o : Outcome n) :
    prefixStat k o = ∏ i : Fin n, if i.1 < k then bitSign (o i) else 1 := by
  rfl

@[simp] theorem abs_prefixStat {n : ℕ} (k : ℕ) (o : Outcome n) :
    |prefixStat k o| = 1 := by
  unfold prefixStat
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> simp

theorem prefixStat_sq {n : ℕ} (k : ℕ) (o : Outcome n) :
    prefixStat k o ^ 2 = 1 := by
  rw [← sq_abs, abs_prefixStat, one_pow]

/-- Eigenvalue relation $P_b^{(k)} \Pi_o^{(b)} = S_{k, b}(o) \Pi_o^{(b)}$ from Section 3.2. -/
theorem prefixPauli_mul_productProj {n : ℕ} (b : BasisString n) (k : ℕ) (o : Outcome n) :
    prefixPauli b k * productProj b o = (prefixStat k o : ℂ) • productProj b o := by
  unfold prefixPauli productProj prefixStat
  rw [tensorProd_mul]
  ext x y
  simp only [tensorProd_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hik
  · rw [pauliMatrix_mul_localProj]
    simp [Matrix.smul_apply, smul_eq_mul]
  · simp

/-- The maximally mixed $n$-qubit state $\frac{1}{2^n} I$. -/
noncomputable def maxMixedState (n : ℕ) : QubitMatrix n :=
  (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : QubitMatrix n)

theorem maxMixedState_eq_smul (n : ℕ) :
    maxMixedState n = (((2 ^ n : ℕ) : ℂ)⁻¹) • (1 : QubitMatrix n) := by
  rfl

/-- The maximally mixed state is a valid density matrix. -/
theorem isDensityMatrix_maxMixedState (n : ℕ) : IsDensityMatrix (maxMixedState n) where
  posSemidef := by
    have hpos : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ)⁻¹ := by positivity
    have hEq : maxMixedState n = (((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) • (1 : QubitMatrix n) := by
      ext i j
      simp [maxMixedState, Complex.real_smul]
    rw [hEq]
    exact (Matrix.PosSemidef.one (n := Outcome n) (R := ℂ)).smul hpos
  trace_eq_one := by
    have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    simp only [maxMixedState, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hne]

/-- The prefix/tree state $\rho_{b^\star}$ from equation `eq:prefix_family_main`:
$$\rho_{b^\star} = \frac{1}{2^n}\left(I + \sum_{k=1}^{n-1} \beta_k P_{b^\star}^{(k)}
  + \alpha P_{b^\star}^{(n)}\right).$$ -/
noncomputable def prefixState {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    (b : BasisString n) : QubitMatrix n :=
  (((2 ^ n : ℕ) : ℂ)⁻¹) •
    ((1 : QubitMatrix n) +
      (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
      (α : ℂ) • prefixPauli b n)

theorem prefixState_eq_smul {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ) (b : BasisString n) :
    prefixState α β b =
      (((2 ^ n : ℕ) : ℂ)⁻¹) •
        ((1 : QubitMatrix n) +
          (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli b (k.1 + 1)) +
          (α : ℂ) • prefixPauli b n) := by
  rfl

/-- Physicality predicate for the prefix/tree family $\mathcal{F}_n(\alpha, \beta)$: every state
$\rho_{b^\star}$ ($b^\star \in \{X, Y, Z\}^n$) is a valid density matrix. -/
def IsPhysicalFamily {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ) : Prop :=
  ∀ b : BasisString n, IsDensityMatrix (prefixState α β b)

theorem isPhysicalFamily_iff {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ) :
    IsPhysicalFamily α β ↔ ∀ b : BasisString n, IsDensityMatrix (prefixState α β b) := by
  rfl

theorem IsPhysicalFamily.isDensityMatrix {n : ℕ} {α : ℝ} {β : Fin (n - 1) → ℝ}
    (h : IsPhysicalFamily α β) (b : BasisString n) :
    IsDensityMatrix (prefixState α β b) :=
  h b

/-- Symmetric binary KL divergence $\mathrm{kl}(\alpha) = \frac{1+\alpha}{2}\log(1+\alpha) +
\frac{1-\alpha}{2}\log(1-\alpha)$ from Theorem 2 (`thm:nonad_lb_full`). -/
noncomputable def binaryKL (α : ℝ) : ℝ :=
  (1 + α) / 2 * Real.log (1 + α) + (1 - α) / 2 * Real.log (1 - α)

theorem binaryKL_eq (α : ℝ) :
    binaryKL α = (1 + α) / 2 * Real.log (1 + α) + (1 - α) / 2 * Real.log (1 - α) := by
  rfl

theorem binaryKL_neg (α : ℝ) : binaryKL (-α) = binaryKL α := by
  unfold binaryKL
  ring_nf

@[simp] theorem binaryKL_zero : binaryKL 0 = 0 := by
  simp [binaryKL]

theorem binaryKL_one : binaryKL 1 = Real.log 2 := by
  unfold binaryKL
  norm_num

/-! ### Single-copy adaptive and non-adaptive measurement protocols -/

/-- A length-`M` measurement transcript $(B_1, O_1, \dots, B_M, O_M)$. -/
abbrev Transcript (n M : ℕ) : Type := Fin M → BasisString n × Outcome n

/-- A general (possibly randomized) `M`-copy adaptive protocol under single-copy product-Pauli
measurements returning an estimate in `Result` (Section 2.1, `subsec:measurement_model`). -/
structure AdaptiveProtocol (n M : ℕ) (Result : Type*) where
  /-- Choice of measurement basis at round `t`, possibly randomized and depending on the past
  transcript of length `t`. -/
  chooseBasis : (t : Fin M) → Transcript n t.1 → PMF (BasisString n)
  /-- Possibly randomized post-processing / estimator mapping the full transcript to `Result`. -/
  estimate : Transcript n M → PMF Result

/-- Partial transcript distribution after `k` rounds (`k ≤ M`) of an adaptive protocol on state
`ρ`. -/
noncomputable def AdaptiveProtocol.prefixTranscriptPMF {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    (k : ℕ) → k ≤ M → PMF (Transcript n k)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (P.prefixTranscriptPMF ρ hρ k (Nat.le_of_succ_le hk)).bind fun τ =>
      (P.chooseBasis ⟨k, hk⟩ τ).bind fun b =>
        (bornPMF b ρ hρ).map fun o => Fin.snoc τ (b, o)

theorem AdaptiveProtocol.prefixTranscriptPMF_zero {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    P.prefixTranscriptPMF ρ hρ 0 (Nat.zero_le M) = PMF.pure Fin.elim0 := by
  rfl

theorem AdaptiveProtocol.prefixTranscriptPMF_succ {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (k : ℕ) (hk : k + 1 ≤ M) :
    P.prefixTranscriptPMF ρ hρ (k + 1) hk =
      (P.prefixTranscriptPMF ρ hρ k (Nat.le_of_succ_le hk)).bind fun τ =>
        (P.chooseBasis ⟨k, hk⟩ τ).bind fun b =>
          (bornPMF b ρ hρ).map fun o => Fin.snoc τ (b, o) := by
  rfl

/-- Full `M`-round transcript distribution of an adaptive protocol on state `ρ`. -/
noncomputable def AdaptiveProtocol.transcriptPMF {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF (Transcript n M) :=
  P.prefixTranscriptPMF ρ hρ M le_rfl

theorem AdaptiveProtocol.transcriptPMF_eq {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    P.transcriptPMF ρ hρ = P.prefixTranscriptPMF ρ hρ M le_rfl := by
  rfl

/-- Output distribution of an adaptive protocol on state `ρ`. -/
noncomputable def AdaptiveProtocol.outputPMF {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF Result :=
  (P.transcriptPMF ρ hρ).bind P.estimate

theorem AdaptiveProtocol.outputPMF_eq {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    P.outputPMF ρ hρ = (P.transcriptPMF ρ hρ).bind P.estimate := by
  rfl

/-- An adaptive tomography protocol is `(ε, η)`-accurate over the prefix/tree family
$\mathcal{F}_n(\alpha, \beta)$ if for every member $\rho_b$, the trace-distance error exceeds
`ε` with probability at most `η` (Section 2.2, `subsec:criterion`). -/
def AdaptiveProtocol.IsAccurate {n M : ℕ} (P : AdaptiveProtocol n M (QubitMatrix n))
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hphys : IsPhysicalFamily α β) (ε η : ℝ) : Prop :=
  ∀ b : BasisString n,
    ((P.outputPMF (prefixState α β b) (hphys b)).toOuterMeasure
      {ρhat | ε < traceDistance ρhat (prefixState α β b)}).toReal ≤ η

theorem AdaptiveProtocol.isAccurate_iff {n M : ℕ} (P : AdaptiveProtocol n M (QubitMatrix n))
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hphys : IsPhysicalFamily α β) (ε η : ℝ) :
    P.IsAccurate α β hphys ε η ↔
      ∀ b : BasisString n,
        ((P.outputPMF (prefixState α β b) (hphys.isDensityMatrix b)).toOuterMeasure
          {ρhat | ε < traceDistance ρhat (prefixState α β b)}).toReal ≤ η := by
  rfl

/-- A general (possibly randomized, possibly correlated) `M`-copy non-adaptive protocol under
single-copy product-Pauli measurements returning an estimate in `Result`
(Section 2.1, `subsec:measurement_model`). -/
structure NonAdaptiveProtocol (n M : ℕ) (Result : Type*) where
  /-- Fixed (possibly randomized) schedule of all `M` measurement bases, independent of
  measurement outcomes. -/
  schedule : PMF (Fin M → BasisString n)
  /-- Possibly randomized post-processing / estimator mapping the full transcript to `Result`. -/
  estimate : Transcript n M → PMF Result

/-- Full `M`-round transcript distribution $P_{\mu, M}$ of a non-adaptive protocol on state `ρ`. -/
noncomputable def NonAdaptiveProtocol.transcriptPMF {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF (Transcript n M) :=
  P.schedule.bind fun B =>
    (Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B t) ρ hρ).map
      (fun O t => (B t, O t))

theorem NonAdaptiveProtocol.transcriptPMF_eq {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    P.transcriptPMF ρ hρ =
      P.schedule.bind fun B =>
        (Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B t) ρ hρ).map
          (fun O t => (B t, O t)) := by
  rfl

/-- Output distribution of a non-adaptive protocol on state `ρ`. -/
noncomputable def NonAdaptiveProtocol.outputPMF {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF Result :=
  (P.transcriptPMF ρ hρ).bind P.estimate

theorem NonAdaptiveProtocol.outputPMF_eq {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    P.outputPMF ρ hρ = (P.transcriptPMF ρ hρ).bind P.estimate := by
  rfl

/-- Induced expected allocation $\mu(b)$ of a non-adaptive protocol on measurement basis $b$:
the expected fraction of the `M` rounds that measure in basis $b$ (for $M = 0$, returns `0`). -/
noncomputable def NonAdaptiveProtocol.allocation {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (b : BasisString n) : ℝ :=
  (M : ℝ)⁻¹ * ∑ t : Fin M, (P.schedule.toOuterMeasure {B | B t = b}).toReal

theorem NonAdaptiveProtocol.allocation_eq {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (b : BasisString n) :
    P.allocation b =
      (M : ℝ)⁻¹ * ∑ t : Fin M, (P.schedule.toOuterMeasure {B | B t = b}).toReal := by
  rfl

/-- Allocation weights are nonnegative. -/
theorem NonAdaptiveProtocol.allocation_nonneg {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result) (b : BasisString n) :
    0 ≤ P.allocation b := by
  unfold allocation
  positivity

/-- For any `M ≥ 1`, the induced allocation $\mu$ is a probability distribution on $\mathcal{B}$. -/
theorem NonAdaptiveProtocol.sum_allocation {n M : ℕ} {Result : Type*}
    (hM : 1 ≤ M) (P : NonAdaptiveProtocol n M Result) :
    ∑ b : BasisString n, P.allocation b = 1 := by
  unfold allocation
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hround : ∀ t : Fin M,
      ∑ b : BasisString n, (P.schedule.toOuterMeasure {B | B t = b}).toReal = 1 := by
    intro t
    have hsum : ∀ b : BasisString n,
        (P.schedule.toOuterMeasure {B | B t = b}).toReal =
          ∑ B : Fin M → BasisString n, (P.schedule B).toReal * if B t = b then 1 else 0 :=
      fun b => by
        simpa only [Set.mem_ofPred_eq] using
          Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite P.schedule {B | B t = b}
    simp_rw [hsum]
    rw [Finset.sum_comm]
    have hinner : ∀ B : Fin M → BasisString n,
        (∑ b : BasisString n, (P.schedule B).toReal * if B t = b then 1 else 0) =
          (P.schedule B).toReal := fun B => by
      simp
    simp_rw [hinner]
    exact Cslib.Probability.PMF.sum_toReal P.schedule
  simp_rw [hround]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  simp [hMne]

/-- A non-adaptive tomography protocol is `(ε, η)`-accurate over $\mathcal{F}_n(\alpha, \beta)$
if for every member $\rho_b$, the trace-distance error exceeds `ε` with probability at most `η`
(Section 2.2, `subsec:criterion`). -/
def NonAdaptiveProtocol.IsAccurate {n M : ℕ} (P : NonAdaptiveProtocol n M (QubitMatrix n))
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hphys : IsPhysicalFamily α β) (ε η : ℝ) : Prop :=
  ∀ b : BasisString n,
    ((P.outputPMF (prefixState α β b) (hphys b)).toOuterMeasure
      {ρhat | ε < traceDistance ρhat (prefixState α β b)}).toReal ≤ η

theorem NonAdaptiveProtocol.isAccurate_iff {n M : ℕ} (P : NonAdaptiveProtocol n M (QubitMatrix n))
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hphys : IsPhysicalFamily α β) (ε η : ℝ) :
    P.IsAccurate α β hphys ε η ↔
      ∀ b : BasisString n,
        ((P.outputPMF (prefixState α β b) (hphys.isDensityMatrix b)).toOuterMeasure
          {ρhat | ε < traceDistance ρhat (prefixState α β b)}).toReal ≤ η := by
  rfl

end Papers.arxiv_2604_26043
