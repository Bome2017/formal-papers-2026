module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.AccessibleInformation
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quantum Registers, Born Rule Projectors, and Tensor-Product Embeddings

Formalization of the $n$-qubit register representation, computational-basis projectors and
Born-rule measurement probabilities, and active-register / single-qubit tensor embeddings from
Sections 2.2, 2.6, and 6.1 of Falco, Falco-Pomares, and Matthies,
*A Rigorous and Self-Contained Proof of the Grover-Rudolph State Preparation Algorithm*
(`arXiv:2601.17930v2`).

## Main declarations

- **Qubit registers & Hilbert space bridge** (Section 2.2): `QubitMatrix`, `QubitHilbert`,
  `qubitIndexEquiv`, `qubitSpaceEquiv`, `compKet`, `zeroKet`.
- **Computational-basis projectors & Born rule** (Section 2.6): `compProjector`,
  `compProjector_eq_ketBra`, `isFinitePOVM_compProjector`, `initialDensity`,
  `sum_compProjector_eq_one`, `isDensityMatrix_initialDensity`,
  `isDensityMatrix_conj_initialDensity`, `bornProb_compProjector`,
  `trace_conj_initialDensity_mul_compProjector`, `bornProb_conj_initialDensity`,
  `bornProb_ketBra_eq_norm_sq_inner`, `bornProb_qubitSpaceEquiv_eq`,
  `bornProb_qubitSpaceEquiv_toEuclideanLin_zeroKet`.
- **Tensor products & register embeddings** (Sections 2.2 & 6.1): `splitBitsEquiv`, `tensorProd`,
  `castQubitMatrix`, `activeEmbed`, `singleQubitMat`, `singleQubitEmbed`,
  `activeEmbed_singleQubitMat_eq`.

## Source correspondence

- `arXiv:2601.17930v2`:
  - Section 2.2 (Quantum registers and one-qubit embeddings): `QubitMatrix`, `QubitHilbert`,
    `qubitIndexEquiv`, `qubitSpaceEquiv`, `compKet`, `zeroKet`, `splitBitsEquiv`, `tensorProd`,
    `castQubitMatrix`, `singleQubitMat`, `singleQubitEmbed`.
  - Section 2.6 (Measurement probabilities): `compProjector`, `compProjector_eq_ketBra`,
    `isFinitePOVM_compProjector`, `initialDensity`, `sum_compProjector_eq_one`,
    `isDensityMatrix_initialDensity`, `isDensityMatrix_conj_initialDensity`,
    `bornProb_compProjector`, `trace_conj_initialDensity_mul_compProjector`,
    `bornProb_conj_initialDensity`, `bornProb_ketBra_eq_norm_sq_inner`,
    `bornProb_qubitSpaceEquiv_eq`, `bornProb_qubitSpaceEquiv_toEuclideanLin_zeroKet`.
  - Section 6.1 (Active-register viewpoint): `activeEmbed`, `activeEmbed_singleQubitMat_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Function InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2601_17930

/-! ### 1. Qubit Registers, Hilbert Space Bridge, and Computational Basis -/

section QubitRegisters

/-- Complex $2^n \times 2^n$ matrices acting on an $n$-qubit register indexed by
$\mathrm{Fin}\,n \to \mathrm{Fin}\,2$. -/
abbrev QubitMatrix (n : ℕ) : Type := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- Definitional expansion of `QubitMatrix`. -/
theorem QubitMatrix_def (n : ℕ) : QubitMatrix n = Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := rfl

/-- The $n$-qubit complex Hilbert space $(\mathbb{C}^2)^{\otimes n} \cong \mathbb{C}^{2^n}$
indexed by $\mathrm{Fin}\,n \to \mathrm{Fin}\,2$. -/
abbrev QubitHilbert (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → Fin 2)

/-- Definitional expansion of `QubitHilbert`. -/
theorem QubitHilbert_def (n : ℕ) : QubitHilbert n = EuclideanSpace ℂ (Fin n → Fin 2) := rfl

/-- Canonical bijection between $\mathrm{Fin}\,2$-valued bitstrings and Boolean bitstrings. -/
def qubitIndexEquiv (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Bool) :=
  Equiv.piCongrRight fun _ ↦ finTwoEquiv

/-- Definitional expansion of `qubitIndexEquiv`. -/
theorem qubitIndexEquiv_def (n : ℕ) :
    qubitIndexEquiv n = Equiv.piCongrRight fun _ ↦ finTwoEquiv := rfl

/-- Coordinatewise evaluation of `qubitIndexEquiv`. -/
@[simp, grind =] theorem qubitIndexEquiv_apply (n : ℕ) (z : Fin n → Fin 2) (i : Fin n) :
    qubitIndexEquiv n z i = finTwoEquiv (z i) := rfl

/-- Coordinatewise evaluation of `(qubitIndexEquiv n).symm`. -/
@[simp, grind =] theorem qubitIndexEquiv_symm_apply (n : ℕ) (b : Fin n → Bool) (i : Fin n) :
    (qubitIndexEquiv n).symm b i = finTwoEquiv.symm (b i) := rfl

/-- `qubitIndexEquiv` sends the all-zeros bitstring to the all-`false` bitstring. -/
@[simp] theorem qubitIndexEquiv_zero (n : ℕ) :
    qubitIndexEquiv n (0 : Fin n → Fin 2) = fun _ ↦ false := by ext i; simp [finTwoEquiv]

/-- Canonical $\mathbb{C}$-linear isometric equivalence from `QubitHilbert n` to
`QuantumInformation.QubitSpace n`. -/
noncomputable def qubitSpaceEquiv (n : ℕ) : QubitHilbert n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitIndexEquiv n)

/-- Definitional expansion of `qubitSpaceEquiv`. -/
theorem qubitSpaceEquiv_def (n : ℕ) :
    qubitSpaceEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitIndexEquiv n) := rfl

/-- Coordinate evaluation of `qubitSpaceEquiv`. -/
@[simp, grind =] theorem qubitSpaceEquiv_apply (n : ℕ) (ψ : QubitHilbert n) (b : Fin n → Bool) :
    (qubitSpaceEquiv n ψ).ofLp b = ψ.ofLp ((qubitIndexEquiv n).symm b) := rfl

/-- Coordinate evaluation of `(qubitSpaceEquiv n).symm`. -/
@[simp, grind =] theorem qubitSpaceEquiv_symm_apply (n : ℕ) (ψ : QuantumInformation.QubitSpace n)
    (z : Fin n → Fin 2) :
    ((qubitSpaceEquiv n).symm ψ).ofLp z = ψ.ofLp (qubitIndexEquiv n z) := by
  rw [qubitSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl

/-- Evaluating `qubitSpaceEquiv n ψ` at `qubitIndexEquiv n z` recovers `ψ.ofLp z`. -/
theorem qubitSpaceEquiv_apply_qubitIndexEquiv (n : ℕ) (ψ : QubitHilbert n)
    (z : Fin n → Fin 2) :
    (qubitSpaceEquiv n ψ).ofLp (qubitIndexEquiv n z) = ψ.ofLp z := by
  rw [qubitSpaceEquiv_apply, Equiv.symm_apply_apply]

/-- Computational basis vector $|z\rangle \in \mathrm{QubitHilbert}\,n$. -/
noncomputable def compKet {n : ℕ} (z : Fin n → Fin 2) : QubitHilbert n :=
  EuclideanSpace.single z (1 : ℂ)

/-- Definitional expansion of `compKet`. -/
theorem compKet_def {n : ℕ} (z : Fin n → Fin 2) :
    compKet z = EuclideanSpace.single z (1 : ℂ) := rfl

/-- Coordinate evaluation of `compKet z`. -/
@[simp, grind =] theorem compKet_apply {n : ℕ} (z w : Fin n → Fin 2) :
    (compKet z).ofLp w = if w = z then 1 else 0 := by simp [compKet_def]

/-- Inner product with `compKet z` on the left extracts the $z$-th amplitude. -/
theorem inner_compKet_left {n : ℕ} (z : Fin n → Fin 2) (ψ : QubitHilbert n) :
    ⟪compKet z, ψ⟫_ℂ = ψ.ofLp z := by
  rw [compKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product with `compKet z` on the right extracts the conjugate $z$-th amplitude. -/
theorem inner_compKet_right {n : ℕ} (ψ : QubitHilbert n) (z : Fin n → Fin 2) :
    ⟪ψ, compKet z⟫_ℂ = starRingEnd ℂ (ψ.ofLp z) := by
  rw [compKet_def, EuclideanSpace.inner_single_right, one_mul]

/-- Orthonormality of computational basis vectors `compKet`. -/
theorem inner_compKet_compKet {n : ℕ} (z w : Fin n → Fin 2) :
    ⟪compKet z, compKet w⟫_ℂ = if z = w then 1 else 0 := by
  rw [inner_compKet_left, compKet_apply, eq_comm]

/-- Every computational basis vector `compKet z` has unit norm. -/
@[simp] theorem norm_compKet {n : ℕ} (z : Fin n → Fin 2) : ‖compKet z‖ = 1 := by simp [compKet_def]

/-- `qubitSpaceEquiv n` maps `compKet z` to `QuantumInformation.ket (qubitIndexEquiv n z)`. -/
@[simp] theorem qubitSpaceEquiv_compKet (n : ℕ) (z : Fin n → Fin 2) :
    qubitSpaceEquiv n (compKet z) = QuantumInformation.ket (qubitIndexEquiv n z) := by
  ext b
  simp only [qubitSpaceEquiv_apply, compKet_apply, QuantumInformation.ket_apply,
    (qubitIndexEquiv n).symm_apply_eq]

/-- The all-zeros computational basis state $|0\rangle^{\otimes n} \in \mathrm{QubitHilbert}\,n$. -/
noncomputable def zeroKet (n : ℕ) : QubitHilbert n := compKet (0 : Fin n → Fin 2)

/-- Definitional expansion of `zeroKet`. -/
theorem zeroKet_def (n : ℕ) : zeroKet n = compKet (0 : Fin n → Fin 2) := rfl

/-- Coordinate evaluation of `zeroKet n`. -/
@[simp, grind =] theorem zeroKet_apply (n : ℕ) (w : Fin n → Fin 2) :
    (zeroKet n).ofLp w = if w = 0 then 1 else 0 := compKet_apply 0 w

/-- `zeroKet n` has unit norm. -/
@[simp] theorem norm_zeroKet (n : ℕ) : ‖zeroKet n‖ = 1 := norm_compKet 0

/-- `qubitSpaceEquiv n` maps `zeroKet n` to the all-`false` computational basis ket. -/
@[simp] theorem qubitSpaceEquiv_zeroKet (n : ℕ) :
    qubitSpaceEquiv n (zeroKet n) = QuantumInformation.ket (fun _ : Fin n ↦ false) := by
  rw [zeroKet_def, qubitSpaceEquiv_compKet, qubitIndexEquiv_zero]

end QubitRegisters

/-! ### 2. Computational-Basis Projectors, Density Matrices, and the Born Rule -/

section BornRule

/-- Computational-basis rank-one projector
$\Pi_z = |z\rangle\langle z| \in \mathrm{QubitMatrix}\,n$. -/
def compProjector {n : ℕ} (z : Fin n → Fin 2) : QubitMatrix n :=
  Matrix.of fun x y ↦ if x = z ∧ y = z then 1 else 0

/-- Definitional expansion of `compProjector`. -/
theorem compProjector_def {n : ℕ} (z : Fin n → Fin 2) :
    compProjector z = Matrix.of fun x y ↦ if x = z ∧ y = z then 1 else 0 := rfl

/-- Entrywise evaluation of `compProjector`. -/
@[simp, grind =] theorem compProjector_apply {n : ℕ} (z x y : Fin n → Fin 2) :
    compProjector z x y = if x = z ∧ y = z then 1 else 0 := rfl

/-- `compProjector z` is Hermitian. -/
@[simp] theorem compProjector_conjTranspose {n : ℕ} (z : Fin n → Fin 2) :
    (compProjector z)ᴴ = compProjector z := by ext x y; simp [and_comm]

/-- `compProjector z` is idempotent: $\Pi_z^2 = \Pi_z$. -/
@[simp] theorem compProjector_mul_self {n : ℕ} (z : Fin n → Fin 2) :
    compProjector z * compProjector z = compProjector z := by
  ext x y; simp only [Matrix.mul_apply, compProjector_apply, mul_ite, mul_one, mul_zero]
  by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp [hxz, hyz]

/-- Distinct computational-basis projectors are orthogonal: $\Pi_z \Pi_w = 0$ for $z \ne w$. -/
theorem compProjector_mul_of_ne {n : ℕ} {z w : Fin n → Fin 2} (hzw : z ≠ w) :
    compProjector z * compProjector w = 0 := by
  ext x y; simp only [Matrix.mul_apply, compProjector_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  split_ifs with h1 h2
  · exact False.elim (hzw (h1.2.symm.trans h2.1))
  · simp
  · simp
  · simp

/-- `compProjector z` is the rank-one outer product of the indicator vector of `z`. -/
theorem compProjector_eq_vecMulVec {n : ℕ} (z : Fin n → Fin 2) :
    compProjector z =
      Matrix.vecMulVec (fun x : Fin n → Fin 2 ↦ if x = z then (1 : ℂ) else 0)
        (star fun x : Fin n → Fin 2 ↦ if x = z then (1 : ℂ) else 0) := by
  ext x y; by_cases hx : x = z <;> by_cases hy : y = z <;> simp [Matrix.vecMulVec_apply, hx, hy]

/-- `compProjector z` coincides with the canonical rank-one outer product
`Matrix.ketBra (compKet z)`. -/
theorem compProjector_eq_ketBra {n : ℕ} (z : Fin n → Fin 2) :
    compProjector z = Matrix.ketBra (compKet z) := by
  ext x y
  by_cases hx : x = z <;> by_cases hy : y = z <;> simp [Matrix.ketBra_apply, hx, hy]

/-- Every computational-basis projector `compProjector z` is a density matrix. -/
theorem isDensityMatrix_compProjector {n : ℕ} (z : Fin n → Fin 2) :
    (compProjector z).IsDensityMatrix := by
  rw [compProjector_eq_ketBra]
  exact Matrix.isDensityMatrix_ketBra (norm_compKet z)

/-- Completeness of computational-basis projectors: $\sum_{z} \Pi_z = I_{2^n}$. -/
theorem sum_compProjector_eq_one (n : ℕ) : ∑ z : Fin n → Fin 2, compProjector z = 1 := by
  ext x y; simp only [Matrix.sum_apply, compProjector_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

/-- Computational-basis projectors form a canonical finite POVM (`Matrix.IsFinitePOVM`). -/
theorem isFinitePOVM_compProjector (n : ℕ) :
    Matrix.IsFinitePOVM (compProjector (n := n)) :=
  Matrix.isFinitePOVM_iff.mpr
    ⟨fun z ↦ (isDensityMatrix_compProjector z).posSemidef, sum_compProjector_eq_one n⟩

/-- Initial all-zeros density matrix $\rho_0 = |0\rangle^{\otimes n}\langle 0|^{\otimes n}$. -/
def initialDensity (n : ℕ) : QubitMatrix n := compProjector (0 : Fin n → Fin 2)

/-- Definitional expansion of `initialDensity`. -/
theorem initialDensity_def (n : ℕ) :
    initialDensity n = compProjector (0 : Fin n → Fin 2) := rfl

/-- Entrywise evaluation of `initialDensity`. -/
@[simp, grind =] theorem initialDensity_apply (n : ℕ) (x y : Fin n → Fin 2) :
    initialDensity n x y = if x = 0 ∧ y = 0 then 1 else 0 := rfl

/-- `initialDensity n` is Hermitian. -/
@[simp] theorem initialDensity_conjTranspose (n : ℕ) :
    (initialDensity n)ᴴ = initialDensity n := compProjector_conjTranspose 0

/-- `initialDensity n` is idempotent. -/
@[simp] theorem initialDensity_mul_self (n : ℕ) :
    initialDensity n * initialDensity n = initialDensity n := compProjector_mul_self 0

/-- The initial state `initialDensity n` is a valid density matrix. -/
theorem isDensityMatrix_initialDensity (n : ℕ) :
    (initialDensity n).IsDensityMatrix := isDensityMatrix_compProjector 0

/-- Conjugating `initialDensity n` by a unitary matrix $U \in \mathrm{U}(2^n)$ yields a density
matrix $U \rho_0 U^\dagger$. -/
theorem isDensityMatrix_conj_initialDensity {n : ℕ} (U : QubitMatrix n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) :
    (U * initialDensity n * Uᴴ).IsDensityMatrix := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  exact (isDensityMatrix_initialDensity n).conj_of_conjTranspose_mul_self hU'

private theorem trace_mul_compProjector {n : ℕ} (ρ : QubitMatrix n) (z : Fin n → Fin 2) :
    (ρ * compProjector z).trace = ρ z z := by
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin n → Fin 2,
      Matrix.diag (ρ * compProjector z) x = if x = z then ρ z z else 0 := by
    intro x; simp only [Matrix.diag_apply, Matrix.mul_apply, compProjector_apply]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp [hxz]
  simp_rw [hdiag]; simp

/-- Born-rule probability of measuring computational basis state $z$ in state $\rho$. -/
theorem bornProb_compProjector {n : ℕ} (ρ : QubitMatrix n) (z : Fin n → Fin 2) :
    Matrix.bornProb ρ (compProjector z) = (ρ z z).re := by
  rw [Matrix.bornProb_apply, trace_mul_compProjector]; rfl

private theorem conj_initialDensity_apply {n : ℕ} (U : QubitMatrix n) (x y : Fin n → Fin 2) :
    (U * initialDensity n * Uᴴ) x y = U x 0 * star (U y 0) := by
  simp only [Matrix.mul_apply, initialDensity_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ b : Fin n → Fin 2,
      (∑ a : Fin n → Fin 2, U x a * (if a = 0 ∧ b = 0 then (1 : ℂ) else 0)) =
        if b = 0 then U x 0 else 0 := by
    intro b; by_cases hb : b = 0 <;> simp [hb]
  simp_rw [hinner]; simp

/-- Complex trace formula $\mathrm{tr}(U \rho_0 U^\dagger \Pi_z) = |U_{z, 0}|^2$ for measuring
computational basis outcome $z$ after applying $U$ to $|0\rangle^{\otimes n}$. -/
theorem trace_conj_initialDensity_mul_compProjector {n : ℕ} (U : QubitMatrix n)
    (z : Fin n → Fin 2) :
    (U * initialDensity n * Uᴴ * compProjector z).trace = (‖U z 0‖ ^ 2 : ℂ) := by
  rw [trace_mul_compProjector, conj_initialDensity_apply, RCLike.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- Born-rule probability of measuring outcome $z$ after applying unitary $U$ to the initial
state $|0\rangle^{\otimes n}$ equals $|U_{z, 0}|^2$. -/
theorem bornProb_conj_initialDensity {n : ℕ} (U : QubitMatrix n) (z : Fin n → Fin 2) :
    Matrix.bornProb (U * initialDensity n * Uᴴ) (compProjector z) = ‖U z 0‖ ^ 2 := by
  rw [Matrix.bornProb_apply, trace_conj_initialDensity_mul_compProjector]
  norm_cast

/-- Born-rule probability of a pure rank-one state $|\psi\rangle\langle\psi|$ equals
$|\langle z \mid \psi \rangle|^2$. -/
theorem bornProb_ketBra_eq_norm_sq_inner {n : ℕ} (ψ : QubitHilbert n) (z : Fin n → Fin 2) :
    Matrix.bornProb (Matrix.ketBra ψ) (compProjector z) = ‖⟪compKet z, ψ⟫_ℂ‖ ^ 2 := by
  rw [compProjector_eq_ketBra, Matrix.bornProb_ketBra_ketBra, ← inner_conj_symm,
    RCLike.norm_conj]

/-- Bridge between `QuantumInformation.bornProb` on `QuantumInformation.QubitSpace n` and
`QuantumInformation.bornProb` on `QubitHilbert n` under `qubitSpaceEquiv`. -/
theorem bornProb_qubitSpaceEquiv_eq {n : ℕ} (ψ : QubitHilbert n) (z : Fin n → Fin 2) :
    QuantumInformation.bornProb (qubitSpaceEquiv n ψ) (qubitIndexEquiv n z) =
      QuantumInformation.bornProb ψ z := by
  rw [QuantumInformation.bornProb_apply, QuantumInformation.bornProb_apply,
    qubitSpaceEquiv_apply_qubitIndexEquiv]

/-- Bridge identifying the Hilbert-space Born probability of `U (zeroKet n)` with the matrix
Born probability `Matrix.bornProb (U * initialDensity n * Uᴴ) (compProjector z)`. -/
theorem bornProb_qubitSpaceEquiv_toEuclideanLin_zeroKet {n : ℕ} (U : QubitMatrix n)
    (z : Fin n → Fin 2) :
    QuantumInformation.bornProb
        (qubitSpaceEquiv n (Matrix.toEuclideanLin U (zeroKet n))) (qubitIndexEquiv n z) =
      Matrix.bornProb (U * initialDensity n * Uᴴ) (compProjector z) := by
  rw [bornProb_qubitSpaceEquiv_eq, QuantumInformation.bornProb_apply,
    bornProb_conj_initialDensity]
  have hval : (Matrix.toEuclideanLin U (zeroKet n)).ofLp z = U z 0 := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply]; simp [dotProduct]
  rw [hval]

end BornRule

/-! ### 3. Bit Splitting, Tensor Product, Active-Register and Single-Qubit Embeddings -/

section RegisterEmbeddings

/-- Equivalence splitting an `(a + b)`-bitstring into its first `a` bits and last `b` bits. -/
def splitBitsEquiv (a b : ℕ) :
    (Fin (a + b) → Fin 2) ≃ (Fin a → Fin 2) × (Fin b → Fin 2) where
  toFun z := (fun i ↦ z (Fin.castAdd b i), fun j ↦ z (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := Prod.ext
    (funext fun i ↦ Fin.append_left p.1 p.2 i) (funext fun j ↦ Fin.append_right p.1 p.2 j)

/-- Definitional expansion of `splitBitsEquiv`. -/
theorem splitBitsEquiv_def (a b : ℕ) :
    splitBitsEquiv a b =
      { toFun := fun z ↦ (fun i ↦ z (Fin.castAdd b i), fun j ↦ z (Fin.natAdd a j))
        invFun := fun p ↦ Fin.append p.1 p.2
        left_inv := fun _ ↦ Fin.append_castAdd_natAdd
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ Fin.append_left p.1 p.2 i)
          (funext fun j ↦ Fin.append_right p.1 p.2 j) } := rfl

/-- First projection of `splitBitsEquiv a b`. -/
@[simp, grind =] theorem splitBitsEquiv_apply_fst (a b : ℕ) (z : Fin (a + b) → Fin 2) (i : Fin a) :
    (splitBitsEquiv a b z).1 i = z (Fin.castAdd b i) := rfl

/-- Second projection of `splitBitsEquiv a b`. -/
@[simp, grind =] theorem splitBitsEquiv_apply_snd (a b : ℕ) (z : Fin (a + b) → Fin 2) (j : Fin b) :
    (splitBitsEquiv a b z).2 j = z (Fin.natAdd a j) := rfl

/-- Inverse of `splitBitsEquiv a b` equals `Fin.append`. -/
@[simp, grind =]
theorem splitBitsEquiv_symm_apply (a b : ℕ) (x : Fin a → Fin 2) (y : Fin b → Fin 2) :
    (splitBitsEquiv a b).symm (x, y) = Fin.append x y := rfl

/-- Tensor (Kronecker) product $A \otimes B$ of an $a$-qubit matrix and a $b$-qubit matrix. -/
def tensorProd {a b : ℕ} (A : QubitMatrix a) (B : QubitMatrix b) : QubitMatrix (a + b) :=
  (A ⊗ₖ B).submatrix (splitBitsEquiv a b) (splitBitsEquiv a b)

/-- Definitional expansion of `tensorProd`. -/
theorem tensorProd_def {a b : ℕ} (A : QubitMatrix a) (B : QubitMatrix b) :
    tensorProd A B = (A ⊗ₖ B).submatrix (splitBitsEquiv a b) (splitBitsEquiv a b) := rfl

/-- Entrywise evaluation of `tensorProd`. -/
@[simp, grind =]
theorem tensorProd_apply {a b : ℕ} (A : QubitMatrix a) (B : QubitMatrix b)
    (z z' : Fin (a + b) → Fin 2) :
    tensorProd A B z z' =
      A (splitBitsEquiv a b z).1 (splitBitsEquiv a b z').1 *
        B (splitBitsEquiv a b z).2 (splitBitsEquiv a b z').2 := rfl

/-- Entrywise evaluation of `tensorProd` on concatenated bitstrings `Fin.append`. -/
theorem tensorProd_append {a b : ℕ} (A : QubitMatrix a) (B : QubitMatrix b)
    (x₁ x₂ : Fin a → Fin 2) (y₁ y₂ : Fin b → Fin 2) :
    tensorProd A B (Fin.append x₁ y₁) (Fin.append x₂ y₂) = A x₁ x₂ * B y₁ y₂ := by
  rw [← splitBitsEquiv_symm_apply a b x₁ y₁, ← splitBitsEquiv_symm_apply a b x₂ y₂,
    tensorProd_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Tensor product of identity matrices is the identity matrix. -/
@[simp] theorem tensorProd_one (a b : ℕ) :
    tensorProd (1 : QubitMatrix a) (1 : QubitMatrix b) = 1 := by
  rw [tensorProd_def, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Tensor product with `0` on the left is `0`. -/
@[simp] theorem tensorProd_zero_left {a b : ℕ} (B : QubitMatrix b) :
    tensorProd (0 : QubitMatrix a) B = 0 := by ext; simp

/-- Tensor product with `0` on the right is `0`. -/
@[simp] theorem tensorProd_zero_right {a b : ℕ} (A : QubitMatrix a) :
    tensorProd A (0 : QubitMatrix b) = 0 := by ext; simp

/-- Mixed-product property for `tensorProd`:
$(A_1 \otimes B_1)(A_2 \otimes B_2) = (A_1 A_2) \otimes (B_1 B_2)$. -/
theorem tensorProd_mul {a b : ℕ} (A₁ A₂ : QubitMatrix a) (B₁ B₂ : QubitMatrix b) :
    tensorProd (A₁ * A₂) (B₁ * B₂) = tensorProd A₁ B₁ * tensorProd A₂ B₂ := by
  rw [tensorProd_def, tensorProd_def, tensorProd_def, Matrix.mul_kronecker_mul,
    Matrix.submatrix_mul_equiv]

/-- Conjugate transpose distributes over `tensorProd`:
$(A \otimes B)^\dagger = A^\dagger \otimes B^\dagger$. -/
@[simp] theorem tensorProd_conjTranspose {a b : ℕ} (A : QubitMatrix a) (B : QubitMatrix b) :
    (tensorProd A B)ᴴ = tensorProd Aᴴ Bᴴ := by ext; simp

/-- `tensorProd` preserves unitarity. -/
theorem tensorProd_mem_unitaryGroup {a b : ℕ} {A : QubitMatrix a} {B : QubitMatrix b}
    (hA : A ∈ Matrix.unitaryGroup (Fin a → Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin b → Fin 2) ℂ) :
    tensorProd A B ∈ Matrix.unitaryGroup (Fin (a + b) → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  rw [Matrix.star_eq_conjTranspose] at hA hB ⊢
  rw [tensorProd_conjTranspose, ← tensorProd_mul, hA, hB, tensorProd_one]

/-- Reindex a `QubitMatrix m` to a `QubitMatrix n` along an equality `h : m = n`. -/
def castQubitMatrix {m n : ℕ} (h : m = n) (A : QubitMatrix m) : QubitMatrix n :=
  A.submatrix (fun z i ↦ z (Fin.cast h i)) (fun z i ↦ z (Fin.cast h i))

/-- Definitional expansion of `castQubitMatrix`. -/
theorem castQubitMatrix_def {m n : ℕ} (h : m = n) (A : QubitMatrix m) :
    castQubitMatrix h A =
      A.submatrix (fun z i ↦ z (Fin.cast h i)) (fun z i ↦ z (Fin.cast h i)) := rfl

/-- Entrywise evaluation of `castQubitMatrix`. -/
@[simp, grind =] theorem castQubitMatrix_apply {m n : ℕ} (h : m = n) (A : QubitMatrix m)
    (z z' : Fin n → Fin 2) :
    castQubitMatrix h A z z' = A (fun i ↦ z (Fin.cast h i)) (fun i ↦ z' (Fin.cast h i)) := rfl

/-- `castQubitMatrix rfl` is the identity. -/
@[simp] theorem castQubitMatrix_rfl {n : ℕ} (A : QubitMatrix n) : castQubitMatrix rfl A = A := rfl

/-- `castQubitMatrix` preserves the identity matrix. -/
@[simp] theorem castQubitMatrix_one {m n : ℕ} (h : m = n) :
    castQubitMatrix h (1 : QubitMatrix m) = 1 := by subst h; rfl

/-- `castQubitMatrix` preserves zero. -/
@[simp] theorem castQubitMatrix_zero {m n : ℕ} (h : m = n) :
    castQubitMatrix h (0 : QubitMatrix m) = 0 := by subst h; rfl

/-- `castQubitMatrix` preserves matrix multiplication. -/
@[simp] theorem castQubitMatrix_mul {m n : ℕ} (h : m = n) (A B : QubitMatrix m) :
    castQubitMatrix h (A * B) = castQubitMatrix h A * castQubitMatrix h B := by subst h; rfl

/-- `castQubitMatrix` commutes with conjugate transpose. -/
@[simp] theorem castQubitMatrix_conjTranspose {m n : ℕ} (h : m = n) (A : QubitMatrix m) :
    (castQubitMatrix h A)ᴴ = castQubitMatrix h Aᴴ := by subst h; rfl

/-- `castQubitMatrix` preserves unitarity. -/
theorem castQubitMatrix_mem_unitaryGroup {m n : ℕ} (h : m = n) {A : QubitMatrix m}
    (hA : A ∈ Matrix.unitaryGroup (Fin m → Fin 2) ℂ) :
    castQubitMatrix h A ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by subst h; exact hA

/-- Active-register embedding
$G \mapsto I_{2^{n-j}} \otimes G \in \mathrm{QubitMatrix}\,n$
acting on the last $j$ qubits of an $n$-qubit register. -/
def activeEmbed (n j : ℕ) (hj : j ≤ n) (G : QubitMatrix j) : QubitMatrix n :=
  castQubitMatrix (Nat.sub_add_cancel hj) (tensorProd (1 : QubitMatrix (n - j)) G)

/-- Definitional expansion of `activeEmbed`. -/
theorem activeEmbed_def (n j : ℕ) (hj : j ≤ n) (G : QubitMatrix j) :
    activeEmbed n j hj G =
      castQubitMatrix (Nat.sub_add_cancel hj) (tensorProd (1 : QubitMatrix (n - j)) G) := rfl

/-- Entrywise evaluation of `activeEmbed`: acts as the identity on the first `n - j` qubits and as
`G` on the last `j` qubits. -/
theorem activeEmbed_apply (n j : ℕ) (hj : j ≤ n) (G : QubitMatrix j) (z z' : Fin n → Fin 2) :
    activeEmbed n j hj G z z' =
      if ∀ i : Fin n, i.1 < n - j → z i = z' i then
        G (fun k : Fin j ↦ z ⟨(n - j) + k.1, by omega⟩)
          (fun k : Fin j ↦ z' ⟨(n - j) + k.1, by omega⟩)
      else 0 := by
  simp only [activeEmbed_def, castQubitMatrix_apply, tensorProd_apply, Matrix.one_apply]
  have hiff :
      ((splitBitsEquiv (n - j) j fun i ↦ z (Fin.cast (Nat.sub_add_cancel hj) i)).1 =
        (splitBitsEquiv (n - j) j fun i ↦ z' (Fin.cast (Nat.sub_add_cancel hj) i)).1) ↔
        ∀ i : Fin n, i.1 < n - j → z i = z' i := by
    rw [funext_iff]
    exact ⟨fun h i hi ↦ h ⟨i.1, hi⟩, fun h i ↦ h ⟨i.1, by omega⟩ i.2⟩
  by_cases h : ∀ i : Fin n, i.1 < n - j → z i = z' i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, one_mul]; rfl
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, zero_mul]

/-- `activeEmbed` preserves the identity matrix. -/
@[simp] theorem activeEmbed_one (n j : ℕ) (hj : j ≤ n) : activeEmbed n j hj 1 = 1 := by
  rw [activeEmbed_def, tensorProd_one, castQubitMatrix_one]

/-- `activeEmbed` preserves zero. -/
@[simp] theorem activeEmbed_zero (n j : ℕ) (hj : j ≤ n) : activeEmbed n j hj 0 = 0 := by
  rw [activeEmbed_def, tensorProd_zero_right, castQubitMatrix_zero]

/-- `activeEmbed` preserves matrix multiplication. -/
@[simp] theorem activeEmbed_mul (n j : ℕ) (hj : j ≤ n) (G₁ G₂ : QubitMatrix j) :
    activeEmbed n j hj (G₁ * G₂) = activeEmbed n j hj G₁ * activeEmbed n j hj G₂ := by
  rw [activeEmbed_def, activeEmbed_def, activeEmbed_def, ← castQubitMatrix_mul, ← tensorProd_mul,
    one_mul]

/-- `activeEmbed` commutes with conjugate transpose. -/
@[simp] theorem activeEmbed_conjTranspose (n j : ℕ) (hj : j ≤ n) (G : QubitMatrix j) :
    (activeEmbed n j hj G)ᴴ = activeEmbed n j hj Gᴴ := by
  rw [activeEmbed_def, activeEmbed_def, castQubitMatrix_conjTranspose, tensorProd_conjTranspose,
    Matrix.conjTranspose_one]

/-- `activeEmbed` preserves unitarity. -/
theorem activeEmbed_mem_unitaryGroup (n j : ℕ) (hj : j ≤ n) {G : QubitMatrix j}
    (hG : G ∈ Matrix.unitaryGroup (Fin j → Fin 2) ℂ) :
    activeEmbed n j hj G ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  castQubitMatrix_mem_unitaryGroup _ (tensorProd_mem_unitaryGroup (one_mem _) hG)

/-- Embedding a full $n$-qubit matrix via `activeEmbed n n le_rfl` is the identity. -/
@[simp] theorem activeEmbed_self (n : ℕ) (G : QubitMatrix n) :
    activeEmbed n n le_rfl G = G := by
  ext z z'; rw [activeEmbed_apply]
  have hvac : ∀ i : Fin n, i.1 < n - n → z i = z' i := fun i hi ↦ by omega
  rw [ite_eq_left hvac]; congr 1 <;> ext k <;> simp

/-- View a $2 \times 2$ matrix as a $1$-qubit matrix `QubitMatrix 1`. -/
def singleQubitMat (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix 1 :=
  U.submatrix (fun z : Fin 1 → Fin 2 ↦ z 0) (fun z : Fin 1 → Fin 2 ↦ z 0)

/-- Definitional expansion of `singleQubitMat`. -/
theorem singleQubitMat_def (U : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitMat U =
      U.submatrix (fun z : Fin 1 → Fin 2 ↦ z 0) (fun z : Fin 1 → Fin 2 ↦ z 0) := rfl

/-- Entrywise evaluation of `singleQubitMat`. -/
@[simp, grind =]
theorem singleQubitMat_apply (U : Matrix (Fin 2) (Fin 2) ℂ) (z z' : Fin 1 → Fin 2) :
    singleQubitMat U z z' = U (z 0) (z' 0) := rfl

/-- `singleQubitMat` preserves the identity matrix. -/
@[simp] theorem singleQubitMat_one : singleQubitMat 1 = 1 := by
  ext z z'; simp [Matrix.one_apply, funext_iff, Fin.forall_fin_one]

/-- `singleQubitMat` preserves zero. -/
@[simp] theorem singleQubitMat_zero : singleQubitMat 0 = 0 := by ext; simp

/-- `singleQubitMat` preserves matrix multiplication. -/
@[simp] theorem singleQubitMat_mul (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitMat (U * V) = singleQubitMat U * singleQubitMat V := by
  ext z z'; simp only [singleQubitMat_apply, Matrix.mul_apply]
  exact ((Equiv.funUnique (Fin 1) (Fin 2)).sum_comp (fun b ↦ U (z 0) b * V b (z' 0))).symm

/-- `singleQubitMat` commutes with conjugate transpose. -/
@[simp] theorem singleQubitMat_conjTranspose (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitMat U)ᴴ = singleQubitMat Uᴴ := by ext; simp

/-- `singleQubitMat` preserves unitarity. -/
theorem singleQubitMat_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    singleQubitMat U ∈ Matrix.unitaryGroup (Fin 1 → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [singleQubitMat_conjTranspose, ← singleQubitMat_mul, hU, singleQubitMat_one]

/-- Standard embedding $w_\ell^{(n)}(U) = I_2^{\otimes \ell} \otimes U \otimes
I_2^{\otimes (n - 1 - \ell)}$ of a single-qubit matrix $U$ acting on qubit $\ell$ of an $n$-qubit
register. -/
def singleQubitEmbed {n : ℕ} (ℓ : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix n :=
  Matrix.subsystemLift ℓ U

/-- Definitional expansion of `singleQubitEmbed`. -/
theorem singleQubitEmbed_def {n : ℕ} (ℓ : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitEmbed ℓ U = Matrix.subsystemLift ℓ U := rfl

/-- Entrywise evaluation of `singleQubitEmbed`. -/
@[simp, grind =] theorem singleQubitEmbed_apply {n : ℕ} (ℓ : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin n → Fin 2) :
    singleQubitEmbed ℓ U x y = if ∀ j, j ≠ ℓ → x j = y j then U (x ℓ) (y ℓ) else 0 := by
  simp only [singleQubitEmbed_def, Matrix.subsystemLift_apply (α := fun _ : Fin n ↦ Fin 2)]; congr 1

/-- `singleQubitEmbed` preserves the identity matrix. -/
@[simp] theorem singleQubitEmbed_one {n : ℕ} (ℓ : Fin n) : singleQubitEmbed ℓ 1 = 1 :=
  Matrix.subsystemLift_one (α := fun _ : Fin n ↦ Fin 2) ℓ

/-- `singleQubitEmbed` preserves zero. -/
@[simp] theorem singleQubitEmbed_zero {n : ℕ} (ℓ : Fin n) : singleQubitEmbed ℓ 0 = 0 :=
  Matrix.subsystemLift_zero (α := fun _ : Fin n ↦ Fin 2) ℓ

/-- `singleQubitEmbed` preserves matrix multiplication on the same qubit. -/
@[simp] theorem singleQubitEmbed_mul {n : ℕ} (ℓ : Fin n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitEmbed ℓ (U * V) = singleQubitEmbed ℓ U * singleQubitEmbed ℓ V :=
  Matrix.subsystemLift_mul (α := fun _ : Fin n ↦ Fin 2) ℓ U V

/-- `singleQubitEmbed` commutes with conjugate transpose. -/
@[simp] theorem singleQubitEmbed_conjTranspose {n : ℕ} (ℓ : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitEmbed ℓ U)ᴴ = singleQubitEmbed ℓ Uᴴ :=
  (Matrix.subsystemLift_conjTranspose (α := fun _ : Fin n ↦ Fin 2) ℓ U).symm

/-- Single-qubit embeddings on distinct qubits commute. -/
theorem commute_singleQubitEmbed_of_ne {n : ℕ} {ℓ₁ ℓ₂ : Fin n} (hℓ : ℓ₁ ≠ ℓ₂)
    (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (singleQubitEmbed ℓ₁ U₁) (singleQubitEmbed ℓ₂ U₂) :=
  Matrix.commute_subsystemLift_of_ne (α := fun _ : Fin n ↦ Fin 2) hℓ U₁ U₂

/-- `singleQubitEmbed` preserves unitarity. -/
theorem singleQubitEmbed_mem_unitaryGroup {n : ℕ} (ℓ : Fin n) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    singleQubitEmbed ℓ U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [singleQubitEmbed_conjTranspose, ← singleQubitEmbed_mul, hU, singleQubitEmbed_one]

/-- Active embedding of a $1$-qubit gate `singleQubitMat U` coincides with `singleQubitEmbed` on
the last qubit `⟨n - 1, by omega⟩`. -/
theorem activeEmbed_singleQubitMat_eq {n : ℕ} (hn : 1 ≤ n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    activeEmbed n 1 hn (singleQubitMat U) = singleQubitEmbed ⟨n - 1, by omega⟩ U := by
  ext z z'; rw [activeEmbed_apply, singleQubitEmbed_apply]
  have hiff :
      (∀ i : Fin n, i.1 < n - 1 → z i = z' i) ↔
        (∀ j : Fin n, j ≠ ⟨n - 1, by omega⟩ → z j = z' j) := by
    refine ⟨fun h j hj ↦ h j ?_, fun h i hi ↦ h i ?_⟩
    · have hj1 : j.1 < n := j.isLt; have hj2 : j.1 ≠ n - 1 := fun hv ↦ hj (Fin.ext hv); omega
    · intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
  by_cases h : ∀ i : Fin n, i.1 < n - 1 → z i = z' i
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]; simp [singleQubitMat_apply]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end RegisterEmbeddings

end Papers.arxiv_2601_17930
