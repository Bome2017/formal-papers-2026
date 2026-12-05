module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Multi-Qubit Bipartition and Parameterized Quantum Circuit Architectures

This module formalizes the multi-qubit state-space bipartition, single-qubit Pauli rotation gates,
controlled-NOT entangling gates, and the five parameterized quantum circuit topologies (`deep`,
`full`, `linear`, `ring`, and `pairwise`) studied in Kesiku and Garcia-Zapirain
(`arXiv:2603.16321v1`).

## Main declarations

- **Multi-qubit bipartition and zero ket**:
  `leftQubitCount`, `rightQubitCount`, `bipartiteBitEquiv`, `bipartiteSpaceEquiv`,
  `zeroBasisBits`, `zeroKet`, `isNormalizedState_zeroKet`, `isNormalizedState_bipartiteSpaceEquiv`.
- **Quantum gate unitaries**:
  `CircuitTopology`, `rxGateEquiv`, `ryGateEquiv`, `rzGateEquiv`, `cnotBit`, `cnotGateEquiv`.
- **Circuit architectures and prepared states**:
  `composeEquivList`, `angleEncodingGateList`, `angleEncodingEquiv`, `twoAxisRotationGates`,
  `threeAxisRotationGates`, `pairwiseCnotGates`, `pairwiseCnotGates_length`, `linearCnotGates`,
  `linearCnotGates_length`, `ringCnotGates`, `ringCnotGates_length`, `fullCnotGates`,
  `fullCnotGates_length`, `fullCnotGates_length_eq_mul`, `deepCnotGates`,
  `deepCnotGates_length`, `ansatzLayerGateList`, `ansatzLayerEquiv`, `variationalCircuitEquiv`,
  `trainedCircuitState`, `isNormalizedState_trainedCircuitState`, `angleEncodingEquiv_preserves`,
  `ansatzLayerEquiv_pairwise_preserves`.

## Source correspondence

- `arXiv:2603.16321v1`, Section 4 (*Quantum Circuit Architectures*, Supplementary Fig. 1 /
  Fig. 11): `CircuitTopology` (`deep`, `full`, `linear`, `ring`, `pairwise`),
  single-qubit Pauli rotations `rxGateEquiv`, `ryGateEquiv`, `rzGateEquiv`, two-qubit
  controlled-NOT gate `cnotGateEquiv` (delegating to `QuantumInformation.cnotOp`), angle
  encoding `angleEncodingEquiv`, ansatz layers `ansatzLayerEquiv`, multi-layer circuits
  `variationalCircuitEquiv`, and prepared states `trainedCircuitState`. Note that `deep` follows
  the Section 4 prose specification (two-axis $R_X, R_Y$ rotations and staggered even/odd
  nearest-neighbor CNOT bonds with periodic wraparound closing the cycle for even $n$, including
  $n = 4$; Supplementary Fig. 1 / Fig. 11 panel E depicts a four-qubit staggered periodic CNOT
  schematic alongside three-axis single-qubit blocks).
- `arXiv:2603.16321v1`, Section 4 (*Quantum Mediator Computation*, bipartition $A|B$ with
  $|A| = \lceil n/2 \rceil$): `leftQubitCount`, `rightQubitCount`, `bipartiteBitEquiv`,
  `bipartiteSpaceEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16321

open scoped BigOperators ComplexOrder InnerProductSpace

/-! ### Section 1: Multi-Qubit Bipartition and Zero Ket -/

section Bipartition

/-- Number of qubits in the left subsystem $A$, defined as $\lceil n / 2 \rceil = (n + 1) / 2$. -/
def leftQubitCount (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional expansion of `leftQubitCount`. -/
lemma leftQubitCount_def (n : ℕ) : leftQubitCount n = (n + 1) / 2 := by rfl

/-- Number of qubits in the right subsystem $B$, defined as $n - \lceil n / 2 \rceil$. -/
def rightQubitCount (n : ℕ) : ℕ := n - (n + 1) / 2

/-- Definitional expansion of `rightQubitCount`. -/
lemma rightQubitCount_def (n : ℕ) : rightQubitCount n = n - (n + 1) / 2 := by rfl

/-- The left and right subsystem qubit counts sum to the total qubit count $n$. -/
@[simp] lemma leftQubitCount_add_rightQubitCount (n : ℕ) :
    leftQubitCount n + rightQubitCount n = n := by
  rw [leftQubitCount_def, rightQubitCount_def]
  omega

/-- For $n = 2$ qubits, the left subsystem has $1$ qubit. -/
@[simp] lemma leftQubitCount_two : leftQubitCount 2 = 1 := by rfl

/-- For $n = 2$ qubits, the right subsystem has $1$ qubit. -/
@[simp] lemma rightQubitCount_two : rightQubitCount 2 = 1 := by rfl

/-- For $n = 4$ qubits, the left subsystem has $2$ qubits. -/
@[simp] lemma leftQubitCount_four : leftQubitCount 4 = 2 := by rfl

/-- For $n = 4$ qubits, the right subsystem has $2$ qubits. -/
@[simp] lemma rightQubitCount_four : rightQubitCount 4 = 2 := by rfl

private def bipartiteIndexEquiv (n : ℕ) :
    Fin (leftQubitCount n) ⊕ Fin (rightQubitCount n) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (leftQubitCount_add_rightQubitCount n))

/-- Equivalence splitting an $n$-qubit computational basis bitstring into left and right
subsystem bitstrings of lengths `leftQubitCount n` and `rightQubitCount n`. -/
def bipartiteBitEquiv (n : ℕ) :
    (Fin n → Bool) ≃
      (Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool) :=
  (Equiv.piCongrLeft' (fun _ ↦ Bool) (bipartiteIndexEquiv n)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin (leftQubitCount n)) (Fin (rightQubitCount n)) Bool)

/-- Coordinate evaluation of the left component of `bipartiteBitEquiv n x`. -/
lemma bipartiteBitEquiv_fst_apply (n : ℕ) (x : Fin n → Bool) (i : Fin (leftQubitCount n)) :
    (bipartiteBitEquiv n x).1 i =
      x ⟨i.val, by have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ := by
  simp [bipartiteBitEquiv, bipartiteIndexEquiv]
  rfl

/-- Coordinate evaluation of the right component of `bipartiteBitEquiv n x`. -/
lemma bipartiteBitEquiv_snd_apply (n : ℕ) (x : Fin n → Bool) (i : Fin (rightQubitCount n)) :
    (bipartiteBitEquiv n x).2 i =
      x ⟨leftQubitCount n + i.val, by
        have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ := by
  simp [bipartiteBitEquiv, bipartiteIndexEquiv]
  rfl

/-- Coordinate evaluation of `(bipartiteBitEquiv n).symm (xL, xR)` at a left-subsystem index. -/
lemma bipartiteBitEquiv_symm_apply_left (n : ℕ)
    (xL : Fin (leftQubitCount n) → Bool) (xR : Fin (rightQubitCount n) → Bool)
    {i : Fin n} (hi : i.val < leftQubitCount n) :
    (bipartiteBitEquiv n).symm (xL, xR) i = xL ⟨i.val, hi⟩ := by
  have hiEq : i = bipartiteIndexEquiv n (Sum.inl ⟨i.val, hi⟩) := Fin.ext rfl
  conv_lhs => rw [hiEq]
  simp [bipartiteBitEquiv]

/-- Coordinate evaluation of `(bipartiteBitEquiv n).symm (xL, xR)` at a right-subsystem index. -/
lemma bipartiteBitEquiv_symm_apply_right (n : ℕ)
    (xL : Fin (leftQubitCount n) → Bool) (xR : Fin (rightQubitCount n) → Bool)
    {i : Fin n} (hi : leftQubitCount n ≤ i.val) :
    (bipartiteBitEquiv n).symm (xL, xR) i =
      xR ⟨i.val - leftQubitCount n, by
        have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega⟩ := by
  have hlt : i.val - leftQubitCount n < rightQubitCount n := by
    have := i.isLt; have := leftQubitCount_add_rightQubitCount n; omega
  have hiEq : i = bipartiteIndexEquiv n (Sum.inr ⟨i.val - leftQubitCount n, hlt⟩) :=
    Fin.ext (by simp [bipartiteIndexEquiv]; omega)
  conv_lhs => rw [hiEq]
  simp [bipartiteBitEquiv]

/-- Linear isometric equivalence reshaping `QuantumInformation.QubitSpace n` into the bipartite
tensor-index Hilbert space over `(Fin (leftQubitCount n) → Bool) ×
(Fin (rightQubitCount n) → Bool)`. -/
noncomputable def bipartiteSpaceEquiv (n : ℕ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ
        ((Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bipartiteBitEquiv n)

/-- Definitional expansion of `bipartiteSpaceEquiv`. -/
lemma bipartiteSpaceEquiv_def (n : ℕ) :
    bipartiteSpaceEquiv n = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bipartiteBitEquiv n) := by
  rfl

/-- Coordinate evaluation of `bipartiteSpaceEquiv n ψ`. -/
@[simp, grind =] lemma bipartiteSpaceEquiv_apply (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n)
    (p : (Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool)) :
    (bipartiteSpaceEquiv n ψ).ofLp p = ψ.ofLp ((bipartiteBitEquiv n).symm p) := by rfl

/-- Coordinate evaluation of `(bipartiteSpaceEquiv n).symm φ`. -/
@[simp, grind =] lemma bipartiteSpaceEquiv_symm_apply (n : ℕ)
    (φ : EuclideanSpace ℂ
      ((Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool)))
    (x : Fin n → Bool) :
    ((bipartiteSpaceEquiv n).symm φ).ofLp x = φ.ofLp (bipartiteBitEquiv n x) := by
  calc
    ((bipartiteSpaceEquiv n).symm φ).ofLp x
        = ((bipartiteSpaceEquiv n).symm φ).ofLp
            ((bipartiteBitEquiv n).symm (bipartiteBitEquiv n x)) := by
          rw [Equiv.symm_apply_apply]
    _ = (bipartiteSpaceEquiv n ((bipartiteSpaceEquiv n).symm φ)).ofLp (bipartiteBitEquiv n x) := by
          rw [bipartiteSpaceEquiv_apply]
    _ = φ.ofLp (bipartiteBitEquiv n x) := by
          rw [LinearIsometryEquiv.apply_symm_apply]

/-- The all-zero computational basis bitstring $0^n$ on $n$ qubits. -/
def zeroBasisBits (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `zeroBasisBits`. -/
lemma zeroBasisBits_def (n : ℕ) : zeroBasisBits n = fun _ ↦ false := by rfl

/-- Coordinate evaluation of `zeroBasisBits`. -/
@[simp, grind =] lemma zeroBasisBits_apply (n : ℕ) (i : Fin n) :
    zeroBasisBits n i = false := by rfl

/-- The computational basis zero state $|0\rangle^{\otimes n}$ on $n$ qubits. -/
noncomputable def zeroKet (n : ℕ) : QuantumInformation.QubitSpace n :=
  QuantumInformation.ket (zeroBasisBits n)

/-- Definitional expansion of `zeroKet`. -/
lemma zeroKet_def (n : ℕ) : zeroKet n = QuantumInformation.ket (zeroBasisBits n) := by rfl

/-- Coordinate evaluation of `zeroKet`. -/
@[simp, grind =] lemma zeroKet_apply (n : ℕ) (x : Fin n → Bool) :
    (zeroKet n).ofLp x = if x = zeroBasisBits n then 1 else 0 := by
  rw [zeroKet_def, QuantumInformation.ket_apply]

/-- The computational basis state `zeroKet n` is normalized. -/
lemma isNormalizedState_zeroKet (n : ℕ) :
    QuantumInformation.IsNormalizedState (zeroKet n) := by
  rw [zeroKet_def]
  exact QuantumInformation.isNormalizedState_ket (zeroBasisBits n)

/-- Reshaping a state along `bipartiteSpaceEquiv n` preserves and reflects normalization. -/
lemma isNormalizedState_bipartiteSpaceEquiv (n : ℕ)
    (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.IsNormalizedState (bipartiteSpaceEquiv n ψ) ↔
      QuantumInformation.IsNormalizedState ψ :=
  (bipartiteSpaceEquiv n).isNormalizedState_iff ψ

end Bipartition

/-! ### Section 2: Quantum Circuit Topologies and Gate Unitaries -/

section CircuitGates

/-- The five parameterized quantum circuit topologies studied in the framework:
`deep` (staggered brick-layer with periodic boundaries), `full` (all-to-all CNOT coupling),
`linear` (nearest-neighbor chain), `ring` (periodic nearest-neighbor chain), and `pairwise`
(disjoint qubit pairs). -/
inductive CircuitTopology
  | deep
  | full
  | linear
  | ring
  | pairwise
  deriving DecidableEq, Repr

/-- Single-qubit Pauli-$X$ rotation gate $R_{X,i}(\theta) = \exp(-i\frac{\theta}{2} X_i)$ on
`QuantumInformation.QubitSpace n`. -/
noncomputable def rxGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.pauliXRotLinearIsometryEquiv (θ / 2) i

/-- Definitional expansion of `rxGateEquiv`. -/
lemma rxGateEquiv_def {n : ℕ} (i : Fin n) (θ : ℝ) :
    rxGateEquiv i θ = QuantumInformation.pauliXRotLinearIsometryEquiv (θ / 2) i := by rfl

/-- Coordinate evaluation of `rxGateEquiv i θ`. -/
@[simp, grind =] lemma rxGateEquiv_apply {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (rxGateEquiv i θ ψ).ofLp x =
      Complex.cos ((θ / 2 : ℝ) : ℂ) * ψ.ofLp x -
        Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ) * ψ.ofLp (QuantumInformation.bitFlip i x) := by
  rw [rxGateEquiv_def, QuantumInformation.pauliXRotLinearIsometryEquiv_apply,
    QuantumInformation.pauliXRotOp_apply]

/-- `rxGateEquiv i θ` preserves the $\ell^2$ norm. -/
lemma norm_rxGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖rxGateEquiv i θ ψ‖ = ‖ψ‖ :=
  (rxGateEquiv i θ).norm_map ψ

/-- The inverse of `rxGateEquiv i θ` is `rxGateEquiv i (-θ)`. -/
@[simp] lemma rxGateEquiv_symm {n : ℕ} (i : Fin n) (θ : ℝ) :
    (rxGateEquiv i θ).symm = rxGateEquiv i (-θ) := by
  rw [rxGateEquiv_def, QuantumInformation.pauliXRotLinearIsometryEquiv_symm, ← neg_div,
    rxGateEquiv_def]

private noncomputable def ryGateOp {n : ℕ} (θ : ℝ) (i : Fin n) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  Complex.cos ((θ / 2 : ℝ) : ℂ) • LinearMap.id -
    (Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ)) • QuantumInformation.pauliYOp i

private lemma ryGateOp_apply {n : ℕ} (θ : ℝ) (i : Fin n)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (ryGateOp θ i ψ).ofLp x =
      Complex.cos ((θ / 2 : ℝ) : ℂ) * ψ.ofLp x -
        (QuantumInformation.bitSpin (x i) : ℂ) * Complex.sin ((θ / 2 : ℝ) : ℂ) *
          ψ.ofLp (QuantumInformation.bitFlip i x) := by
  rw [ryGateOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, QuantumInformation.pauliYOp_apply]
  linear_combination
    (Complex.sin ((θ / 2 : ℝ) : ℂ) * (QuantumInformation.bitSpin (x i) : ℂ) *
      ψ.ofLp (QuantumInformation.bitFlip i x)) * Complex.I_sq

private lemma ryGateOp_zero {n : ℕ} (i : Fin n) :
    ryGateOp (n := n) 0 i = LinearMap.id := by
  ext ψ x
  simp [ryGateOp_apply]

private lemma ryGateOp_add {n : ℕ} (θ₁ θ₂ : ℝ) (i : Fin n) :
    ryGateOp (n := n) (θ₁ + θ₂) i = ryGateOp θ₁ i ∘ₗ ryGateOp θ₂ i := by
  ext ψ x
  simp only [ryGateOp_apply, LinearMap.comp_apply, QuantumInformation.bitFlip_bitFlip,
    QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not, Complex.ofReal_neg]
  have hcos : Complex.cos (((θ₁ + θ₂) / 2 : ℝ) : ℂ) =
      Complex.cos ((θ₁ / 2 : ℝ) : ℂ) * Complex.cos ((θ₂ / 2 : ℝ) : ℂ) -
        Complex.sin ((θ₁ / 2 : ℝ) : ℂ) * Complex.sin ((θ₂ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, add_div, Real.cos_add]
  have hsin : Complex.sin (((θ₁ + θ₂) / 2 : ℝ) : ℂ) =
      Complex.sin ((θ₁ / 2 : ℝ) : ℂ) * Complex.cos ((θ₂ / 2 : ℝ) : ℂ) +
        Complex.cos ((θ₁ / 2 : ℝ) : ℂ) * Complex.sin ((θ₂ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, add_div, Real.sin_add]
  have hspin : (QuantumInformation.bitSpin (x i) : ℂ) * (QuantumInformation.bitSpin (x i) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, QuantumInformation.bitSpin_mul_self, Complex.ofReal_one]
  rw [hcos, hsin]
  linear_combination
    (Complex.sin ((θ₁ / 2 : ℝ) : ℂ) * Complex.sin ((θ₂ / 2 : ℝ) : ℂ) * ψ.ofLp x) * hspin

private lemma inner_ryGateOp_left {n : ℕ} (θ : ℝ) (i : Fin n)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪ryGateOp θ i ψ, φ⟫_ℂ = ⟪ψ, ryGateOp (-θ) i φ⟫_ℂ := by
  have hcos : starRingEnd ℂ (Complex.cos ((θ / 2 : ℝ) : ℂ)) =
      Complex.cos ((θ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin ((θ / 2 : ℝ) : ℂ)) =
      Complex.sin ((θ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  rw [ryGateOp, ryGateOp]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, neg_div, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, map_mul, Complex.conj_I, hcos, hsin,
    QuantumInformation.isSymmetric_pauliYOp i ψ φ]
  ring

private lemma inner_ryGateOp {n : ℕ} (θ : ℝ) (i : Fin n)
    (ψ φ : QuantumInformation.QubitSpace n) :
    ⟪ryGateOp θ i ψ, ryGateOp θ i φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [inner_ryGateOp_left, ← LinearMap.comp_apply, ← ryGateOp_add, neg_add_cancel,
    ryGateOp_zero, LinearMap.id_apply]

private lemma norm_ryGateOp {n : ℕ} (θ : ℝ) (i : Fin n)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖ryGateOp θ i ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_ryGateOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Single-qubit Pauli-$Y$ rotation gate
$R_{Y,i}(\theta) = \exp(-i\frac{\theta}{2} Y_i)$ on `QuantumInformation.QubitSpace n`,
acting on qubit $i$ by the unitary matrix
$\begin{pmatrix} \cos(\theta/2) & -\sin(\theta/2) \\ \sin(\theta/2) & \cos(\theta/2) \end{pmatrix}$.
-/
noncomputable def ryGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (ryGateOp θ i) (ryGateOp (-θ) i)
      (by rw [← ryGateOp_add, add_neg_cancel, ryGateOp_zero])
      (by rw [← ryGateOp_add, neg_add_cancel, ryGateOp_zero])
  norm_map' := norm_ryGateOp θ i

/-- Coordinate evaluation of `ryGateEquiv i θ`. -/
@[simp, grind =] lemma ryGateEquiv_apply {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (ryGateEquiv i θ ψ).ofLp x =
      Complex.cos ((θ / 2 : ℝ) : ℂ) * ψ.ofLp x -
        (QuantumInformation.bitSpin (x i) : ℂ) * Complex.sin ((θ / 2 : ℝ) : ℂ) *
          ψ.ofLp (QuantumInformation.bitFlip i x) :=
  ryGateOp_apply θ i ψ x

/-- Coordinate evaluation of `ryGateEquiv i θ` when bit $i$ is `false`. -/
lemma ryGateEquiv_apply_false {n : ℕ} {i : Fin n} (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) {x : Fin n → Bool} (hx : x i = false) :
    (ryGateEquiv i θ ψ).ofLp x =
      Real.cos (θ / 2) * ψ.ofLp x -
        Real.sin (θ / 2) * ψ.ofLp (QuantumInformation.bitFlip i x) := by
  rw [ryGateEquiv_apply, hx, QuantumInformation.bitSpin_false, Complex.ofReal_one, one_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Coordinate evaluation of `ryGateEquiv i θ` when bit $i$ is `true`. -/
lemma ryGateEquiv_apply_true {n : ℕ} {i : Fin n} (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) {x : Fin n → Bool} (hx : x i = true) :
    (ryGateEquiv i θ ψ).ofLp x =
      Real.sin (θ / 2) * ψ.ofLp (QuantumInformation.bitFlip i x) +
        Real.cos (θ / 2) * ψ.ofLp x := by
  rw [ryGateEquiv_apply, hx, QuantumInformation.bitSpin_true, Complex.ofReal_neg,
    Complex.ofReal_one, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- `ryGateEquiv i θ` preserves the $\ell^2$ norm. -/
lemma norm_ryGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖ryGateEquiv i θ ψ‖ = ‖ψ‖ :=
  (ryGateEquiv i θ).norm_map ψ

/-- The inverse of `ryGateEquiv i θ` is `ryGateEquiv i (-θ)`. -/
@[simp] lemma ryGateEquiv_symm {n : ℕ} (i : Fin n) (θ : ℝ) :
    (ryGateEquiv i θ).symm = ryGateEquiv i (-θ) := by
  ext ψ x
  rfl

/-- Single-qubit Pauli-$Z$ rotation gate $R_{Z,i}(\theta) = \exp(-i\frac{\theta}{2} Z_i)$ on
`QuantumInformation.QubitSpace n`, applying diagonal phase $e^{-i\theta/2}$ on `false` and
$e^{i\theta/2}$ on `true`. -/
noncomputable def rzGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.diagPhaseLinearIsometryEquiv (θ / 2)
    (fun x ↦ QuantumInformation.bitSpin (x i))

/-- Definitional expansion of `rzGateEquiv`. -/
lemma rzGateEquiv_def {n : ℕ} (i : Fin n) (θ : ℝ) :
    rzGateEquiv i θ =
      QuantumInformation.diagPhaseLinearIsometryEquiv (θ / 2)
        (fun x ↦ QuantumInformation.bitSpin (x i)) := by rfl

/-- Coordinate evaluation of `rzGateEquiv i θ`. -/
@[simp, grind =] lemma rzGateEquiv_apply {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (rzGateEquiv i θ ψ).ofLp x =
      (if x i then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
       else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) * ψ.ofLp x := by
  rw [rzGateEquiv_def, QuantumInformation.diagPhaseLinearIsometryEquiv_apply,
    QuantumInformation.diagPhaseUnitary_apply]
  cases hx : x i
  · simp [QuantumInformation.bitSpin_false]
  · simp [QuantumInformation.bitSpin_true]

/-- `rzGateEquiv i θ` preserves the $\ell^2$ norm. -/
lemma norm_rzGateEquiv {n : ℕ} (i : Fin n) (θ : ℝ)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖rzGateEquiv i θ ψ‖ = ‖ψ‖ :=
  (rzGateEquiv i θ).norm_map ψ

/-- The inverse of `rzGateEquiv i θ` is `rzGateEquiv i (-θ)`. -/
@[simp] lemma rzGateEquiv_symm {n : ℕ} (i : Fin n) (θ : ℝ) :
    (rzGateEquiv i θ).symm = rzGateEquiv i (-θ) := by
  rw [rzGateEquiv_def, QuantumInformation.diagPhaseLinearIsometryEquiv_symm, ← neg_div,
    rzGateEquiv_def]

/-- Computational-basis bit action of the controlled-NOT gate with control `ctrl` and target
`tgt`. -/
def cnotBit {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  if x ctrl then QuantumInformation.bitFlip tgt x else x

/-- Definitional expansion of `cnotBit`. -/
lemma cnotBit_def {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    cnotBit ctrl tgt x = if x ctrl then QuantumInformation.bitFlip tgt x else x := by rfl

/-- Coordinate evaluation of `cnotBit`. -/
@[simp, grind =] lemma cnotBit_apply {n : ℕ} (ctrl tgt : Fin n) (x : Fin n → Bool) :
    cnotBit ctrl tgt x = if x ctrl then QuantumInformation.bitFlip tgt x else x := by rfl

private lemma ctrlFlipEquiv_cnot_eq {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt)
    (x : Fin n → Bool) :
    QuantumInformation.ctrlFlipEquiv (Finset.notMem_singleton.mpr h.symm)
      (Finset.notMem_empty tgt) x = cnotBit ctrl tgt x := by
  rw [QuantumInformation.ctrlFlipEquiv_apply, cnotBit_apply]
  cases hx : x ctrl <;> simp [QuantumInformation.ctrlCond_def, hx]

/-- Controlled-NOT unitary gate on `QuantumInformation.QubitSpace n` with control qubit `ctrl` and
target qubit `tgt` (`ctrl ≠ tgt`), delegating to `QuantumInformation.cnotOp`. -/
noncomputable def cnotGateEquiv {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.cnotOp h

/-- Definitional expansion of `cnotGateEquiv`. -/
lemma cnotGateEquiv_def {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    cnotGateEquiv ctrl tgt h = QuantumInformation.cnotOp h := by rfl

/-- Coordinate evaluation of `cnotGateEquiv ctrl tgt h`. -/
@[simp, grind =] lemma cnotGateEquiv_apply {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (cnotGateEquiv ctrl tgt h ψ).ofLp x = ψ.ofLp (cnotBit ctrl tgt x) := by
  rw [cnotGateEquiv_def, QuantumInformation.cnotOp_def,
    QuantumInformation.multiControlledX_apply, ctrlFlipEquiv_cnot_eq h x]

/-- `cnotGateEquiv ctrl tgt h` preserves the $\ell^2$ norm. -/
lemma norm_cnotGateEquiv {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (ψ : QuantumInformation.QubitSpace n) :
    ‖cnotGateEquiv ctrl tgt h ψ‖ = ‖ψ‖ :=
  (cnotGateEquiv ctrl tgt h).norm_map ψ

/-- Applying `cnotGateEquiv ctrl tgt h` twice returns the original state. -/
@[simp] lemma cnotGateEquiv_cnotGateEquiv {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (ψ : QuantumInformation.QubitSpace n) :
    cnotGateEquiv ctrl tgt h (cnotGateEquiv ctrl tgt h ψ) = ψ :=
  QuantumInformation.multiControlledX_apply_self _ _ ψ

/-- `cnotGateEquiv ctrl tgt h` is an involution on `QuantumInformation.QubitSpace n`. -/
lemma cnotGateEquiv_involutive {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    Function.Involutive (cnotGateEquiv ctrl tgt h) :=
  cnotGateEquiv_cnotGateEquiv ctrl tgt h

/-- The inverse of `cnotGateEquiv ctrl tgt h` is itself. -/
@[simp] lemma cnotGateEquiv_symm {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    (cnotGateEquiv ctrl tgt h).symm = cnotGateEquiv ctrl tgt h :=
  QuantumInformation.multiControlledX_symm _ _

end CircuitGates

/-! ### Section 3: Circuit Topologies, Variational Ansatz Layers, and Prepared States -/

section CircuitArchitectures

/-- Sequential left-to-right composition of a list of linear isometric equivalences, so the head of
`gates` acts first (`(composeEquivList (g :: gs)) ψ = composeEquivList gs (g ψ)`). -/
noncomputable def composeEquivList {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (gates : List (H ≃ₗᵢ[ℂ] H)) : H ≃ₗᵢ[ℂ] H :=
  gates.foldr LinearIsometryEquiv.trans (LinearIsometryEquiv.refl ℂ H)

/-- Definitional expansion of `composeEquivList`. -/
lemma composeEquivList_def {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (gates : List (H ≃ₗᵢ[ℂ] H)) :
    composeEquivList gates =
      gates.foldr LinearIsometryEquiv.trans (LinearIsometryEquiv.refl ℂ H) := by rfl

/-- Composing an empty gate list yields the identity linear isometry equivalence. -/
@[simp, grind =] lemma composeEquivList_nil {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] :
    composeEquivList ([] : List (H ≃ₗᵢ[ℂ] H)) = LinearIsometryEquiv.refl ℂ H := by rfl

/-- Composing `g :: gs` applies `g` followed by `composeEquivList gs`. -/
@[simp, grind =] lemma composeEquivList_cons {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : H ≃ₗᵢ[ℂ] H) (gs : List (H ≃ₗᵢ[ℂ] H)) :
    composeEquivList (g :: gs) = g.trans (composeEquivList gs) := by rfl

/-- Composing a concatenated gate list `gs₁ ++ gs₂` equals composing `gs₁` then `gs₂`. -/
@[simp, grind =] lemma composeEquivList_append {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (gs₁ gs₂ : List (H ≃ₗᵢ[ℂ] H)) :
    composeEquivList (gs₁ ++ gs₂) =
      (composeEquivList gs₁).trans (composeEquivList gs₂) := by
  induction gs₁ with
  | nil => ext ψ; simp
  | cons g gs ih => ext ψ; simp [ih]

private lemma preserve_of_composeEquivList {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H → Prop) (gates : List (H ≃ₗᵢ[ℂ] H))
    (h : ∀ g ∈ gates, ∀ ψ, P ψ → P (g ψ)) (ψ : H) (hψ : P ψ) :
    P (composeEquivList gates ψ) := by
  induction gates generalizing ψ with
  | nil => exact hψ
  | cons g gs ih =>
    simp only [composeEquivList_cons, LinearIsometryEquiv.trans_apply]
    exact ih (fun g' hg' ↦ h g' (List.mem_cons_of_mem g hg'))
      (g ψ) (h g List.mem_cons_self ψ hψ)

/-- Ordered gate list `[R_{Y,0}(x_0), …, R_{Y,n-1}(x_{n-1})]` for single-qubit $R_Y$ angle
encoding. -/
noncomputable def angleEncodingGateList {n : ℕ} (x : Fin n → ℝ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange n).map fun i ↦ ryGateEquiv i (x i)

/-- Definitional expansion of `angleEncodingGateList`. -/
lemma angleEncodingGateList_def {n : ℕ} (x : Fin n → ℝ) :
    angleEncodingGateList x = (List.finRange n).map fun i ↦ ryGateEquiv i (x i) := by rfl

/-- Angle-encoding unitary applying single-qubit $R_{Y,i}(x_i)$ rotations across all $n$ qubits. -/
noncomputable def angleEncodingEquiv {n : ℕ} (x : Fin n → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  composeEquivList (angleEncodingGateList x)

/-- Definitional expansion of `angleEncodingEquiv`. -/
lemma angleEncodingEquiv_def {n : ℕ} (x : Fin n → ℝ) :
    angleEncodingEquiv x = composeEquivList (angleEncodingGateList x) := by rfl

/-- Any state predicate preserved by each encoding rotation `ryGateEquiv i (x i)` is preserved by
`angleEncodingEquiv x`. -/
theorem angleEncodingEquiv_preserves {n : ℕ} (P : QuantumInformation.QubitSpace n → Prop)
    (x : Fin n → ℝ) (hry : ∀ i : Fin n, ∀ ψ, P ψ → P (ryGateEquiv i (x i) ψ))
    {ψ : QuantumInformation.QubitSpace n} (hψ : P ψ) :
    P (angleEncodingEquiv x ψ) := by
  refine preserve_of_composeEquivList P _ (fun g hg φ hφ ↦ ?_) ψ hψ
  simp only [angleEncodingGateList, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨i, rfl⟩
  exact hry i φ hφ

/-- Two-axis single-qubit rotation gate list applying $R_{X,i}(\theta_{i,0})$ followed by
$R_{Y,i}(\theta_{i,1})$ on each qubit $i \in \{0, \dots, n - 1\}$ (used by `deep` and `pairwise`).
-/
noncomputable def twoAxisRotationGates {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange n).flatMap fun i ↦
    [rxGateEquiv i (params i 0), ryGateEquiv i (params i 1)]

/-- Definitional expansion of `twoAxisRotationGates`. -/
lemma twoAxisRotationGates_def {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    twoAxisRotationGates params =
      (List.finRange n).flatMap fun i ↦
        [rxGateEquiv i (params i 0), ryGateEquiv i (params i 1)] := by rfl

/-- Three-axis single-qubit rotation gate list applying $R_{X,i}(\theta_{i,0})$,
$R_{Y,i}(\theta_{i,1})$, and $R_{Z,i}(\theta_{i,2})$ on each qubit $i \in \{0, \dots, n - 1\}$
(used by `full`, `linear`, and `ring`). -/
noncomputable def threeAxisRotationGates {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange n).flatMap fun i ↦
    [rxGateEquiv i (params i 0), ryGateEquiv i (params i 1), rzGateEquiv i (params i 2)]

/-- Definitional expansion of `threeAxisRotationGates`. -/
lemma threeAxisRotationGates_def {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    threeAxisRotationGates params =
      (List.finRange n).flatMap fun i ↦
        [rxGateEquiv i (params i 0), ryGateEquiv i (params i 1), rzGateEquiv i (params i 2)] := by
  rfl

/-- Disjoint-pair CNOT gate list coupling $(2k, 2k + 1)$ for $0 \le k < \lfloor n / 2 \rfloor$. -/
noncomputable def pairwiseCnotGates (n : ℕ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange (n / 2)).map fun k ↦
    cnotGateEquiv ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
      (by simp [Fin.ext_iff])

/-- Definitional expansion of `pairwiseCnotGates`. -/
lemma pairwiseCnotGates_def (n : ℕ) :
    pairwiseCnotGates n =
      (List.finRange (n / 2)).map fun k ↦
        cnotGateEquiv ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          (by simp [Fin.ext_iff]) := by rfl

/-- Exact CNOT gate count for the `pairwise` topology: $\lfloor n / 2 \rfloor$ disjoint pairs. -/
theorem pairwiseCnotGates_length (n : ℕ) :
    (pairwiseCnotGates n).length = n / 2 := by
  rw [pairwiseCnotGates_def, List.length_map, List.length_finRange]

/-- Open nearest-neighbor CNOT chain coupling $(i, i + 1)$ for $0 \le i < n - 1$. -/
noncomputable def linearCnotGates (n : ℕ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange (n - 1)).map fun i ↦
    cnotGateEquiv ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      (by simp [Fin.ext_iff])

/-- Definitional expansion of `linearCnotGates`. -/
lemma linearCnotGates_def (n : ℕ) :
    linearCnotGates n =
      (List.finRange (n - 1)).map fun i ↦
        cnotGateEquiv ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
          (by simp [Fin.ext_iff]) := by rfl

/-- Exact CNOT gate count for the `linear` topology: $n - 1$ nearest-neighbor bonds. -/
theorem linearCnotGates_length (n : ℕ) :
    (linearCnotGates n).length = n - 1 := by
  rw [linearCnotGates_def, List.length_map, List.length_finRange]

/-- Periodic nearest-neighbor CNOT ring coupling $(0, 1), \dots, (n - 2, n - 1), (n - 1, 0)$. -/
noncomputable def ringCnotGates (n : ℕ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  linearCnotGates n ++
    if h : 1 < n then
      [cnotGateEquiv ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff]; omega)]
    else []

/-- Definitional expansion of `ringCnotGates`. -/
lemma ringCnotGates_def (n : ℕ) :
    ringCnotGates n =
      linearCnotGates n ++
        if h : 1 < n then
          [cnotGateEquiv ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by simp [Fin.ext_iff]; omega)]
        else [] := by rfl

/-- Exact CNOT gate count for the `ring` topology: $n$ periodic nearest-neighbor bonds when
$n > 1$, and $0$ when $n \le 1$. -/
theorem ringCnotGates_length (n : ℕ) :
    (ringCnotGates n).length = if 1 < n then n else 0 := by
  rw [ringCnotGates_def, List.length_append, linearCnotGates_length]
  split_ifs
  · rw [List.length_singleton]
    omega
  · rw [List.length_nil]
    omega

/-- All-to-all CNOT gate list over ordered pairs $(i, j)$ with $0 \le i < j < n$. -/
noncomputable def fullCnotGates (n : ℕ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).filterMap fun j ↦
      if h : i < j then some (cnotGateEquiv i j (Fin.ne_of_lt h)) else none

/-- Definitional expansion of `fullCnotGates`. -/
lemma fullCnotGates_def (n : ℕ) :
    fullCnotGates n =
      (List.finRange n).flatMap fun i ↦
        (List.finRange n).filterMap fun j ↦
          if h : i < j then some (cnotGateEquiv i j (Fin.ne_of_lt h)) else none := by rfl

private lemma length_filterMap_dite {α β : Type*} (l : List β) (p : β → Prop)
    [DecidablePred p] (f : ∀ b, p b → α) :
    (l.filterMap fun b ↦ if h : p b then some (f b h) else none).length =
      (l.filter fun b ↦ decide (p b)).length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    split_ifs with h1 h2 h2
    · rw [List.length_cons, List.length_cons, ih]
    · exact absurd (decide_eq_true h1) h2
    · exact absurd (of_decide_eq_true h2) h1
    · exact ih

private lemma length_filter_finRange_lt (n : ℕ) (i : Fin n) :
    ((List.finRange n).filter fun j : Fin n ↦ decide (i < j)).length = n - 1 - i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.finRange_succ, List.filter_cons]
    cases i using Fin.cases with
    | zero =>
      split_ifs with h0
      · exact absurd (of_decide_eq_true h0) (lt_irrefl _)
      · rw [List.filter_map]
        have hcomp : ((fun j : Fin (n + 1) ↦ decide ((0 : Fin (n + 1)) < j)) ∘ Fin.succ) =
            fun _ ↦ true := by
          ext j
          exact decide_eq_true (Fin.succ_pos j)
        rw [hcomp, List.filter_true, List.length_map, List.length_finRange, Fin.val_zero]
        omega
    | succ i' =>
      split_ifs with h0
      · exact absurd (of_decide_eq_true h0) (Fin.not_lt_zero _)
      · rw [List.filter_map]
        have hcomp : ((fun j : Fin (n + 1) ↦ decide (i'.succ < j)) ∘ Fin.succ) =
            fun j : Fin n ↦ decide (i' < j) := by
          ext j
          exact decide_eq_decide.mpr Fin.succ_lt_succ_iff
        rw [hcomp, List.length_map, ih i', Fin.val_succ]
        omega

private lemma sum_finRange_sub (n : ℕ) :
    ((List.finRange n).map fun i : Fin n ↦ n - 1 - i.val).sum = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hfn : ((fun i : Fin (n + 1) ↦ n + 1 - 1 - i.val) ∘ Fin.succ) =
        fun i : Fin n ↦ n - 1 - i.val := by
      ext i
      rw [Function.comp_apply, Fin.val_succ]
      omega
    have hch : (n + 1).choose 2 = n + n.choose 2 := by
      have h := Nat.choose_succ_succ n 1
      rw [Nat.choose_one_right] at h
      exact h
    rw [hfn, ih, hch, Fin.val_zero]
    omega

/-- Exact CNOT gate count for the `full` all-to-all topology: $\binom{n}{2}$ ordered pairs
$0 \le i < j < n$ (matching Section 4 and panel A of Supplementary Fig. 11). -/
theorem fullCnotGates_length (n : ℕ) :
    (fullCnotGates n).length = n.choose 2 := by
  rw [fullCnotGates_def, List.length_flatMap]
  have hmap : ((List.finRange n).map fun i : Fin n ↦
      ((List.finRange n).filterMap fun j : Fin n ↦
        if h : i < j then some (cnotGateEquiv i j (Fin.ne_of_lt h)) else none).length) =
      (List.finRange n).map fun i : Fin n ↦ n - 1 - i.val := by
    congr 1
    ext i
    rw [length_filterMap_dite, length_filter_finRange_lt]
  rw [hmap, sum_finRange_sub]

/-- Explicit product-division form for the `full` topology CNOT gate count:
$n(n - 1) / 2$ two-qubit gates. -/
theorem fullCnotGates_length_eq_mul (n : ℕ) :
    (fullCnotGates n).length = n * (n - 1) / 2 := by
  rw [fullCnotGates_length, Nat.choose_two_right]

/-- Brick-layer staggered nearest-neighbor CNOT gate list with periodic boundary: even-bond pairs
$(2k, 2k + 1)$ followed by odd-bond pairs $(2k + 1, (2k + 2) \bmod n)$ for
$0 \le k < \lfloor n / 2 \rfloor$. For even $n$ (including the paper's $n = 4$ instantiation),
the periodic wraparound $(n - 1, 0)$ closes the cycle, following the staggered
periodic-boundary prose specification in Section 4 and Supplementary Fig. 1 / Fig. 11 caption. -/
noncomputable def deepCnotGates (n : ℕ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  pairwiseCnotGates n ++
    if h : 1 < n then
      (List.finRange (n / 2)).map fun k ↦
        cnotGateEquiv ⟨2 * k.val + 1, by omega⟩
          ⟨(2 * k.val + 2) % n, Nat.mod_lt _ (by omega)⟩
          (by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            rcases lt_or_eq_of_le (show 2 * k.val + 2 ≤ n by omega) with hlt | heqn
            · rw [Nat.mod_eq_of_lt hlt] at hval
              omega
            · rw [heqn, Nat.mod_self] at hval
              omega)
    else []

/-- Definitional expansion of `deepCnotGates`. -/
lemma deepCnotGates_def (n : ℕ) :
    deepCnotGates n =
      pairwiseCnotGates n ++
        if h : 1 < n then
          (List.finRange (n / 2)).map fun k ↦
            cnotGateEquiv ⟨2 * k.val + 1, by omega⟩
              ⟨(2 * k.val + 2) % n, Nat.mod_lt _ (by omega)⟩
              (by
                intro heq
                have hval := congrArg Fin.val heq
                dsimp at hval
                rcases lt_or_eq_of_le (show 2 * k.val + 2 ≤ n by omega) with hlt | heqn
                · rw [Nat.mod_eq_of_lt hlt] at hval
                  omega
                · rw [heqn, Nat.mod_self] at hval
                  omega)
        else [] := by rfl

/-- Exact CNOT gate count for the `deep` staggered periodic brick-layer topology:
$2 \lfloor n / 2 \rfloor$ gates when $n > 1$, and $0$ when $n \le 1$. -/
theorem deepCnotGates_length (n : ℕ) :
    (deepCnotGates n).length = if 1 < n then 2 * (n / 2) else 0 := by
  rw [deepCnotGates_def, List.length_append, pairwiseCnotGates_length]
  split_ifs
  · rw [List.length_map, List.length_finRange]
    omega
  · rw [List.length_nil]
    omega

/-- Ordered gate list for a single variational ansatz layer under `topo`: two-axis $R_X, R_Y$
rotations for `deep` and `pairwise`, and three-axis $R_X, R_Y, R_Z$ rotations for `full`,
`linear`, and `ring`, followed by the corresponding entangling CNOT pattern. The `deep` branch
follows the Section 4 prose specification (two-axis $R_X, R_Y$ rotations and staggered
nearest-neighbor CNOT bonds `deepCnotGates n` with periodic wraparound closing the cycle for
even $n$, including $n = 4$; see also Supplementary Fig. 1 / Fig. 11). -/
noncomputable def ansatzLayerGateList (topo : CircuitTopology) {n : ℕ}
    (params : Fin n → Fin 3 → ℝ) :
    List (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n) :=
  match topo with
  | .deep => twoAxisRotationGates params ++ deepCnotGates n
  | .full => threeAxisRotationGates params ++ fullCnotGates n
  | .linear => threeAxisRotationGates params ++ linearCnotGates n
  | .ring => threeAxisRotationGates params ++ ringCnotGates n
  | .pairwise => twoAxisRotationGates params ++ pairwiseCnotGates n

/-- Gate list expansion for a `deep` ansatz layer. -/
@[simp, grind =] lemma ansatzLayerGateList_deep {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerGateList .deep params = twoAxisRotationGates params ++ deepCnotGates n := by rfl

/-- Gate list expansion for a `full` ansatz layer. -/
@[simp, grind =] lemma ansatzLayerGateList_full {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerGateList .full params = threeAxisRotationGates params ++ fullCnotGates n := by rfl

/-- Gate list expansion for a `linear` ansatz layer. -/
@[simp, grind =] lemma ansatzLayerGateList_linear {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerGateList .linear params =
      threeAxisRotationGates params ++ linearCnotGates n := by rfl

/-- Gate list expansion for a `ring` ansatz layer. -/
@[simp, grind =] lemma ansatzLayerGateList_ring {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerGateList .ring params = threeAxisRotationGates params ++ ringCnotGates n := by rfl

/-- Gate list expansion for a `pairwise` ansatz layer. -/
@[simp, grind =] lemma ansatzLayerGateList_pairwise {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerGateList .pairwise params =
      twoAxisRotationGates params ++ pairwiseCnotGates n := by rfl

/-- Single variational ansatz layer for a given `CircuitTopology` on $n$ qubits with rotation
angles `params : Fin n → Fin 3 → ℝ`. -/
noncomputable def ansatzLayerEquiv (topo : CircuitTopology) {n : ℕ}
    (params : Fin n → Fin 3 → ℝ) :
    QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n :=
  composeEquivList (ansatzLayerGateList topo params)

/-- Definitional expansion of `ansatzLayerEquiv`. -/
lemma ansatzLayerEquiv_def (topo : CircuitTopology) {n : ℕ} (params : Fin n → Fin 3 → ℝ) :
    ansatzLayerEquiv topo params = composeEquivList (ansatzLayerGateList topo params) := by rfl

/-- Any state predicate preserved by single-qubit $R_X, R_Y$ rotations and disjoint-pair CNOT gates
$(2k, 2k + 1)$ is preserved by a `pairwise` ansatz layer. -/
theorem ansatzLayerEquiv_pairwise_preserves {n : ℕ} (P : QuantumInformation.QubitSpace n → Prop)
    (params : Fin n → Fin 3 → ℝ)
    (hrx : ∀ i : Fin n, ∀ ψ, P ψ → P (rxGateEquiv i (params i 0) ψ))
    (hry : ∀ i : Fin n, ∀ ψ, P ψ → P (ryGateEquiv i (params i 1) ψ))
    (hcnot : ∀ k : Fin (n / 2), ∀ ψ, P ψ →
      P (cnotGateEquiv ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
        (by simp [Fin.ext_iff]) ψ))
    {ψ : QuantumInformation.QubitSpace n} (hψ : P ψ) :
    P (ansatzLayerEquiv .pairwise params ψ) := by
  refine preserve_of_composeEquivList P _ (fun g hg φ hφ ↦ ?_) ψ hψ
  simp only [ansatzLayerGateList_pairwise, List.mem_append] at hg
  rcases hg with hg | hg
  · simp only [twoAxisRotationGates, List.mem_flatMap, List.mem_finRange, List.mem_cons,
      List.not_mem_nil, or_false, true_and] at hg
    rcases hg with ⟨i, rfl | rfl⟩
    · exact hrx i φ hφ
    · exact hry i φ hφ
  · simp only [pairwiseCnotGates, List.mem_map, List.mem_finRange, true_and] at hg
    rcases hg with ⟨k, rfl⟩
    exact hcnot k φ hφ

/-- Multi-layer variational quantum circuit unitary of depth $d$ under topology `topo`. -/
noncomputable def variationalCircuitEquiv (topo : CircuitTopology) {n : ℕ} :
    (d : ℕ) → (Fin d → Fin n → Fin 3 → ℝ) →
      (QuantumInformation.QubitSpace n ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace n)
  | 0, _ => LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n)
  | k + 1, params =>
    (variationalCircuitEquiv topo k (params ∘ Fin.castSucc)).trans
      (ansatzLayerEquiv topo (params (Fin.last k)))

/-- At depth $d = 0$, `variationalCircuitEquiv` is the identity equivalence. -/
@[simp] lemma variationalCircuitEquiv_zero (topo : CircuitTopology) {n : ℕ}
    (params : Fin 0 → Fin n → Fin 3 → ℝ) :
    variationalCircuitEquiv topo 0 params =
      LinearIsometryEquiv.refl ℂ (QuantumInformation.QubitSpace n) := by rfl

/-- Recursive step of `variationalCircuitEquiv` at depth $k + 1$. -/
lemma variationalCircuitEquiv_succ (topo : CircuitTopology) {n k : ℕ}
    (params : Fin (k + 1) → Fin n → Fin 3 → ℝ) :
    variationalCircuitEquiv topo (k + 1) params =
      (variationalCircuitEquiv topo k (params ∘ Fin.castSucc)).trans
        (ansatzLayerEquiv topo (params (Fin.last k))) := by rfl

/-- Quantum state prepared by angle-encoding input $x \in \mathbb{R}^n$ on $|0\rangle^{\otimes n}$
followed by $d$ layers of the variational ansatz `topo`. -/
noncomputable def trainedCircuitState (topo : CircuitTopology) {n : ℕ} (d : ℕ)
    (x : Fin n → ℝ) (params : Fin d → Fin n → Fin 3 → ℝ) :
    QuantumInformation.QubitSpace n :=
  variationalCircuitEquiv topo d params (angleEncodingEquiv x (zeroKet n))

/-- Definitional expansion of `trainedCircuitState`. -/
lemma trainedCircuitState_def (topo : CircuitTopology) {n : ℕ} (d : ℕ)
    (x : Fin n → ℝ) (params : Fin d → Fin n → Fin 3 → ℝ) :
    trainedCircuitState topo d x params =
      variationalCircuitEquiv topo d params (angleEncodingEquiv x (zeroKet n)) := by rfl

/-- For every topology, depth $d$, input vector $x$, and parameter tensor `params`, the prepared
quantum state `trainedCircuitState topo d x params` is normalized. -/
theorem isNormalizedState_trainedCircuitState (topo : CircuitTopology) {n : ℕ} (d : ℕ)
    (x : Fin n → ℝ) (params : Fin d → Fin n → Fin 3 → ℝ) :
    QuantumInformation.IsNormalizedState (trainedCircuitState topo d x params) := by
  rw [trainedCircuitState_def, LinearIsometryEquiv.isNormalizedState_iff,
    LinearIsometryEquiv.isNormalizedState_iff]
  exact isNormalizedState_zeroKet n

end CircuitArchitectures

end Papers.arxiv_2603_16321
