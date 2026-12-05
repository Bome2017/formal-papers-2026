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

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Papers.arxiv_2603_16321.QuantumCircuits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Readout Probabilities, Loss Function, and Bipartite Quantum Mediators

This module formalizes the Pauli-$Z$ readout probability, directional probability transformation,
binary cross-entropy training loss, the four pure-state bipartite quantum information mediators
$(S_A, \gamma_A, L_A, I(A{:}B))$, their pure-state algebraic identities and spectral bounds, and
the two-qubit entangling $R_Y$--$\mathrm{CNOT}$ family including the maximally entangled Bell-state
circuit witness from Kesiku and Garcia-Zapirain (`arXiv:2603.16321v1`).

## Main declarations

- **Readout probabilities, directional outcome, and binary cross-entropy**:
  `predictedProb`, `predictedProb_nonneg`, `predictedProb_le_one`, `predictedProb_mem_Icc`,
  `directionalOutcome`, `directionalOutcome_true`, `directionalOutcome_false`,
  `directionalOutcome_mem_Icc`, `binaryCrossEntropy`, `binaryCrossEntropy_nonneg`,
  `binaryCrossEntropy_pos`.
- **Quantum information mediators and pure-state identities**:
  `bipartiteDensityMatrix`, `isDensityMatrix_bipartiteDensityMatrix`, `entanglementEntropy`,
  `subsystemPurity`, `subsystemLinearEntropy`, `bipartiteMutualInfo`, `mediatorVector`,
  `vonNeumannEntropy_bipartiteDensityMatrix_eq_zero`,
  `entanglementEntropy_subsystemB_eq_subsystemA`,
  `bipartiteMutualInfo_eq_two_mul_entanglementEntropy`,
  `subsystemLinearEntropy_eq_one_sub_subsystemPurity`, `entanglementEntropy_nonneg`,
  `entanglementEntropy_le`, `subsystemPurity_bounds`, `subsystemLinearEntropy_bounds`,
  `bipartiteMutualInfo_nonneg`, `bipartiteMutualInfo_le`.
- **Two-qubit $R_Y$--$\mathrm{CNOT}$ family and Bell-state circuit witness**:
  `ryCnotTwoQubitState`, `isNormalizedState_ryCnotTwoQubitState`,
  `partialTraceRight_ryCnotTwoQubitState`, `bellCircuitState`,
  `isNormalizedState_bellCircuitState`, `entanglementEntropy_bellCircuitState`,
  `bipartiteMutualInfo_bellCircuitState`, `subsystemPurity_bellCircuitState`,
  `subsystemLinearEntropy_bellCircuitState`, `exists_bellCircuitState_witness`.

## Source correspondence

- `arXiv:2603.16321v1`, Section 4 (*Model Training and Optimization* & *Directional Probability
  Transformation*): readout probability `predictedProb`, directional transformation
  `directionalOutcome`, and binary cross-entropy objective `binaryCrossEntropy`.
- `arXiv:2603.16321v1`, Section 4 (*Quantum Mediator Computation*, Appendix A.2, Remark 1,
  `eq:mutual_info_pure`, `eq:linear_entropy_purity`): reduced density matrix
  `bipartiteDensityMatrix`, entanglement entropy `entanglementEntropy`, subsystem purity
  `subsystemPurity`, linear entropy `subsystemLinearEntropy`, quantum mutual information
  `bipartiteMutualInfo`, mediator vector `mediatorVector`, pure-state identities $S_{AB} = 0$
  (`vonNeumannEntropy_bipartiteDensityMatrix_eq_zero`), $S_B = S_A$
  (`entanglementEntropy_subsystemB_eq_subsystemA`), $I(A{:}B) = 2 S_A$, and $L_A = 1 - \gamma_A$,
  spectral bounds, and the two-qubit Bell-state circuit witness `bellCircuitState`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_16321

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

/-! ### Section 1: Readout Probability, Directional Outcome, and Binary Cross-Entropy -/

section ReadoutAndLoss

/-- Predicted positive-class probability $p(\psi) = \frac{1 - \langle Z_0 \rangle_\psi}{2}$
obtained from the Pauli-$Z$ expectation value on qubit $0$ for $0 < n$. -/
noncomputable def predictedProb {n : ℕ} (hn : 0 < n)
    (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  (1 - QuantumInformation.expectationValue (QuantumInformation.pauliZOp ⟨0, hn⟩) ψ) / 2

/-- Definitional expansion of `predictedProb`. -/
lemma predictedProb_def {n : ℕ} (hn : 0 < n)
    (ψ : QuantumInformation.QubitSpace n) :
    predictedProb hn ψ =
      (1 - QuantumInformation.expectationValue (QuantumInformation.pauliZOp ⟨0, hn⟩) ψ) / 2 := by
  rfl

/-- Evaluation lemma for `predictedProb`. -/
@[simp, grind =] lemma predictedProb_apply {n : ℕ} (hn : 0 < n)
    (ψ : QuantumInformation.QubitSpace n) :
    predictedProb hn ψ =
      (1 - QuantumInformation.expectationValue (QuantumInformation.pauliZOp ⟨0, hn⟩) ψ) / 2 := by
  rfl

private lemma bitSpin_mem_Icc (b : Bool) :
    (-1 : ℝ) ≤ QuantumInformation.bitSpin b ∧ QuantumInformation.bitSpin b ≤ 1 := by
  cases b <;> simp

/-- For every normalized $n$-qubit state $\psi$ ($0 < n$), the predicted probability
`predictedProb hn ψ` is nonnegative. -/
theorem predictedProb_nonneg {n : ℕ} (hn : 0 < n)
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ predictedProb hn ψ := by
  rw [predictedProb_def, QuantumInformation.pauliZOp_eq_diagBasisOp]
  have hle : QuantumInformation.expectationValue
      (QuantumInformation.diagBasisOp fun x : Fin n → Bool ↦
        QuantumInformation.bitSpin (x ⟨0, hn⟩)) ψ ≤ 1 :=
    QuantumInformation.expectationValue_diagBasisOp_le
      (fun x ↦ (bitSpin_mem_Icc (x ⟨0, hn⟩)).2) hψ
  linarith

/-- For every normalized $n$-qubit state $\psi$ ($0 < n$), the predicted probability
`predictedProb hn ψ` is at most $1$. -/
theorem predictedProb_le_one {n : ℕ} (hn : 0 < n)
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    predictedProb hn ψ ≤ 1 := by
  rw [predictedProb_def, QuantumInformation.pauliZOp_eq_diagBasisOp]
  have hge : (-1 : ℝ) ≤ QuantumInformation.expectationValue
      (QuantumInformation.diagBasisOp fun x : Fin n → Bool ↦
        QuantumInformation.bitSpin (x ⟨0, hn⟩)) ψ :=
    QuantumInformation.le_expectationValue_diagBasisOp
      (fun x ↦ (bitSpin_mem_Icc (x ⟨0, hn⟩)).1) hψ
  linarith

/-- For every normalized $n$-qubit state $\psi$ ($0 < n$), `predictedProb hn ψ` lies in $[0, 1]$.
-/
theorem predictedProb_mem_Icc {n : ℕ} (hn : 0 < n)
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ predictedProb hn ψ ∧ predictedProb hn ψ ≤ 1 :=
  ⟨predictedProb_nonneg hn hψ, predictedProb_le_one hn hψ⟩

/-- Directional outcome transformation $Y^{\mathrm{dir}}(y, p) = p$ if $y = \mathrm{true}$ and
$1 - p$ if $y = \mathrm{false}$, measuring alignment with the true binary label $y$. -/
def directionalOutcome (y : Bool) (p : ℝ) : ℝ := if y then p else 1 - p

/-- Definitional expansion of `directionalOutcome`. -/
lemma directionalOutcome_def (y : Bool) (p : ℝ) :
    directionalOutcome y p = if y then p else 1 - p := by rfl

/-- When the true label is `true`, `directionalOutcome true p = p`. -/
@[simp, grind =] lemma directionalOutcome_true (p : ℝ) :
    directionalOutcome true p = p := by rfl

/-- When the true label is `false`, `directionalOutcome false p = 1 - p`. -/
@[simp, grind =] lemma directionalOutcome_false (p : ℝ) :
    directionalOutcome false p = 1 - p := by rfl

/-- If $p \in [0, 1]$, then `directionalOutcome y p` lies in $[0, 1]$ for any label $y$. -/
theorem directionalOutcome_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Bool) :
    0 ≤ directionalOutcome y p ∧ directionalOutcome y p ≤ 1 := by
  cases y
  · simp only [directionalOutcome_false]
    constructor <;> linarith
  · exact ⟨hp0, hp1⟩

/-- Empirical binary cross-entropy loss
$\mathcal{L}(y, p) = -\frac{1}{N} \sum_{i=0}^{N-1} [y_i \log p_i + (1 - y_i)\log(1 - p_i)]$
on $N$ binary labels $y_i \in \mathrm{Bool}$ and predicted probabilities $p_i \in (0, 1)$. -/
noncomputable def binaryCrossEntropy {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, if y i then Real.log (p i) else Real.log (1 - p i)

/-- Definitional expansion of `binaryCrossEntropy`. -/
lemma binaryCrossEntropy_def {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ) :
    binaryCrossEntropy y p =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, if y i then Real.log (p i) else Real.log (1 - p i) := by rfl

/-- Binary cross-entropy expressed in terms of `directionalOutcome`. -/
lemma binaryCrossEntropy_eq_sum_directionalOutcome {N : ℕ}
    (y : Fin N → Bool) (p : Fin N → ℝ) :
    binaryCrossEntropy y p =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (directionalOutcome (y i) (p i)) := by
  rw [binaryCrossEntropy_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases y i <;> simp

/-- For any predicted probabilities $p_i \in (0, 1)$, the binary cross-entropy loss is nonnegative.
-/
theorem binaryCrossEntropy_nonneg {N : ℕ} (y : Fin N → Bool) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    0 ≤ binaryCrossEntropy y p := by
  rw [binaryCrossEntropy_def]
  have hsum : (∑ i : Fin N, if y i then Real.log (p i) else Real.log (1 - p i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    obtain ⟨hp0, hp1⟩ := hp i
    cases y i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Real.log_nonpos (by linarith) (by linarith)
    · simp only [↓reduceIte]
      exact Real.log_nonpos hp0.le hp1.le
  have hinv : -(N : ℝ)⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact mul_nonneg_of_nonpos_of_nonpos hinv hsum

/-- When $0 < N$ and $p_i \in (0, 1)$ for all $i$, the binary cross-entropy loss is strictly
positive. -/
theorem binaryCrossEntropy_pos {N : ℕ} (hN : 0 < N) (y : Fin N → Bool) (p : Fin N → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    0 < binaryCrossEntropy y p := by
  rw [binaryCrossEntropy_def]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : (∑ i : Fin N, if y i then Real.log (p i) else Real.log (1 - p i)) < 0 := by
    refine Finset.sum_neg (fun i _ ↦ ?_) hne
    obtain ⟨hp0, hp1⟩ := hp i
    cases y i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Real.log_neg (by linarith) (by linarith)
    · simp only [↓reduceIte]
      exact Real.log_neg hp0 hp1
  have hinv : -(N : ℝ)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
  exact mul_pos_of_neg_of_neg hinv hsum

end ReadoutAndLoss

/-! ### Section 2: Quantum Information Mediators and Pure-State Identities -/

section QuantumMediators

/-- Bipartite pure-state density matrix $|\psi\rangle\langle\psi|$ associated with an $n$-qubit
state $\psi \in \mathrm{QubitSpace}(n)$ under the partition `bipartiteSpaceEquiv n`. -/
noncomputable def bipartiteDensityMatrix {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    Matrix ((Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool))
      ((Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool)) ℂ :=
  Matrix.pureStateDensity (bipartiteSpaceEquiv n ψ)

/-- Definitional expansion of `bipartiteDensityMatrix`. -/
lemma bipartiteDensityMatrix_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    bipartiteDensityMatrix ψ = Matrix.pureStateDensity (bipartiteSpaceEquiv n ψ) := by rfl

/-- Entrywise evaluation of `bipartiteDensityMatrix`. -/
@[simp, grind =] lemma bipartiteDensityMatrix_apply {n : ℕ}
    (ψ : QuantumInformation.QubitSpace n)
    (p q : (Fin (leftQubitCount n) → Bool) × (Fin (rightQubitCount n) → Bool)) :
    bipartiteDensityMatrix ψ p q =
      ψ.ofLp ((bipartiteBitEquiv n).symm p) *
        star (ψ.ofLp ((bipartiteBitEquiv n).symm q)) := by
  rw [bipartiteDensityMatrix_def, Matrix.pureStateDensity_apply, bipartiteSpaceEquiv_apply,
    bipartiteSpaceEquiv_apply]

/-- For any normalized $n$-qubit state $\psi$, `bipartiteDensityMatrix ψ` is a density matrix. -/
theorem isDensityMatrix_bipartiteDensityMatrix {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (bipartiteDensityMatrix ψ).IsDensityMatrix := by
  rw [bipartiteDensityMatrix_def]
  exact Matrix.isDensityMatrix_pureStateDensity
    ((bipartiteSpaceEquiv n).norm_map ψ |>.trans hψ.norm_eq_one)

/-- Base-2 bipartite entanglement entropy $S_A = -\mathrm{Tr}(\rho_A \log_2 \rho_A)$ of an
$n$-qubit state $\psi$, where $\rho_A = \mathrm{Tr}_B(|\psi\rangle\langle\psi|)$. -/
noncomputable def entanglementEntropy {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  (bipartiteDensityMatrix ψ).partialTraceRight.vonNeumannEntropyTwo

/-- Definitional expansion of `entanglementEntropy`. -/
lemma entanglementEntropy_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    entanglementEntropy ψ =
      (bipartiteDensityMatrix ψ).partialTraceRight.vonNeumannEntropyTwo := by rfl

/-- Subsystem quantum purity $\gamma_A = \mathrm{Tr}(\rho_A^2)$ of the reduced state $\rho_A$. -/
noncomputable def subsystemPurity {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  (bipartiteDensityMatrix ψ).partialTraceRight.purity

/-- Definitional expansion of `subsystemPurity`. -/
lemma subsystemPurity_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    subsystemPurity ψ = (bipartiteDensityMatrix ψ).partialTraceRight.purity := by rfl

/-- Subsystem linear entropy $L_A = 1 - \gamma_A = 1 - \mathrm{Tr}(\rho_A^2)$ of the reduced
state $\rho_A$. -/
noncomputable def subsystemLinearEntropy {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  (bipartiteDensityMatrix ψ).partialTraceRight.linearEntropy

/-- Definitional expansion of `subsystemLinearEntropy`. -/
lemma subsystemLinearEntropy_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    subsystemLinearEntropy ψ =
      (bipartiteDensityMatrix ψ).partialTraceRight.linearEntropy := by rfl

/-- Base-2 bipartite quantum mutual information $I(A:B) = S_A + S_B - S_{AB}$ of an $n$-qubit
state $\psi$. -/
noncomputable def bipartiteMutualInfo {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : ℝ :=
  (bipartiteDensityMatrix ψ).quantumMutualInfoTwo

/-- Definitional expansion of `bipartiteMutualInfo`. -/
lemma bipartiteMutualInfo_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    bipartiteMutualInfo ψ = (bipartiteDensityMatrix ψ).quantumMutualInfoTwo := by rfl

/-- Four-component vector of quantum mediators
$M(\psi) = (S_A(\psi), \gamma_A(\psi), L_A(\psi), I(A:B)(\psi))$ associated with an $n$-qubit
state $\psi$. -/
noncomputable def mediatorVector {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : Fin 4 → ℝ :=
  ![entanglementEntropy ψ, subsystemPurity ψ, subsystemLinearEntropy ψ,
    bipartiteMutualInfo ψ]

/-- Definitional expansion of `mediatorVector`. -/
lemma mediatorVector_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    mediatorVector ψ =
      ![entanglementEntropy ψ, subsystemPurity ψ, subsystemLinearEntropy ψ,
        bipartiteMutualInfo ψ] := by rfl

/-- Coordinate evaluations of `mediatorVector`. -/
@[simp, grind =] lemma mediatorVector_zero {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    mediatorVector ψ 0 = entanglementEntropy ψ := by rfl

/-- Second coordinate evaluation of `mediatorVector`. -/
@[simp, grind =] lemma mediatorVector_one {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    mediatorVector ψ 1 = subsystemPurity ψ := by rfl

/-- Third coordinate evaluation of `mediatorVector`. -/
@[simp, grind =] lemma mediatorVector_two {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    mediatorVector ψ 2 = subsystemLinearEntropy ψ := by rfl

/-- Fourth coordinate evaluation of `mediatorVector`. -/
@[simp, grind =] lemma mediatorVector_three {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    mediatorVector ψ 3 = bipartiteMutualInfo ψ := by rfl

/-- For any normalized pure $n$-qubit state $\psi$, the composite bipartite density matrix has
zero base-2 von Neumann entropy: $S_{AB}(\psi) = 0$ (Remark 1). -/
theorem vonNeumannEntropy_bipartiteDensityMatrix_eq_zero {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (bipartiteDensityMatrix ψ).vonNeumannEntropyTwo = 0 :=
  Matrix.vonNeumannEntropyTwo_pureStateDensity
    ((bipartiteSpaceEquiv n).norm_map ψ |>.trans hψ.norm_eq_one)

/-- For any normalized pure $n$-qubit state $\psi$, the base-2 von Neumann entropy of
subsystem $B$ equals that of subsystem $A$: $S_B(\psi) = S_A(\psi)$ (Remark 1). -/
theorem entanglementEntropy_subsystemB_eq_subsystemA {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (bipartiteDensityMatrix ψ).partialTraceLeft.vonNeumannEntropyTwo =
      entanglementEntropy ψ := by
  have hI := Matrix.quantumMutualInfoTwo_pureStateDensity
    ((bipartiteSpaceEquiv n).norm_map ψ |>.trans hψ.norm_eq_one)
  rw [Matrix.quantumMutualInfoTwo_def, ← bipartiteDensityMatrix_def,
    vonNeumannEntropy_bipartiteDensityMatrix_eq_zero hψ, sub_zero,
    ← entanglementEntropy_def] at hI
  linarith

/-- For any normalized pure $n$-qubit state $\psi$, the bipartite quantum mutual information equals
twice the entanglement entropy: $I(A:B) = 2 S_A$. -/
theorem bipartiteMutualInfo_eq_two_mul_entanglementEntropy {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    bipartiteMutualInfo ψ = 2 * entanglementEntropy ψ := by
  rw [bipartiteMutualInfo_def, bipartiteDensityMatrix_def,
    Matrix.quantumMutualInfoTwo_pureStateDensity
      ((bipartiteSpaceEquiv n).norm_map ψ |>.trans hψ.norm_eq_one),
    entanglementEntropy_def, bipartiteDensityMatrix_def]

/-- For any $n$-qubit state $\psi$, the subsystem linear entropy satisfies
$L_A = 1 - \gamma_A$. -/
theorem subsystemLinearEntropy_eq_one_sub_subsystemPurity {n : ℕ}
    (ψ : QuantumInformation.QubitSpace n) :
    subsystemLinearEntropy ψ = 1 - subsystemPurity ψ := by
  rw [subsystemLinearEntropy_def, Matrix.linearEntropy_def, subsystemPurity_def]

/-- For any normalized $n$-qubit state $\psi$, the entanglement entropy is nonnegative:
$0 \le S_A(\psi)$. -/
theorem entanglementEntropy_nonneg {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ entanglementEntropy ψ :=
  (isDensityMatrix_bipartiteDensityMatrix hψ).partialTraceRight.vonNeumannEntropyTwo_nonneg

private lemma card_leftBits_eq (n : ℕ) :
    Fintype.card (Fin (leftQubitCount n) → Bool) = 2 ^ leftQubitCount n := by
  simp

/-- For any normalized $n$-qubit state $\psi$, the base-2 entanglement entropy is bounded above by
the left subsystem qubit count: $S_A(\psi) \le \lceil n / 2 \rceil$. -/
theorem entanglementEntropy_le {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementEntropy ψ ≤ leftQubitCount n := by
  have hle :=
    (isDensityMatrix_bipartiteDensityMatrix hψ).partialTraceRight.vonNeumannEntropyTwo_le_log_card
  rw [← entanglementEntropy_def, card_leftBits_eq, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at hle
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rwa [mul_div_cancel_right₀ _ hlog2] at hle

/-- For any normalized $n$-qubit state $\psi$, the subsystem purity satisfies
$2^{-\lceil n/2 \rceil} \le \gamma_A(\psi) \le 1$. -/
theorem subsystemPurity_bounds {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (2 ^ leftQubitCount n : ℝ)⁻¹ ≤ subsystemPurity ψ ∧ subsystemPurity ψ ≤ 1 := by
  have hred := (isDensityMatrix_bipartiteDensityMatrix hψ).partialTraceRight
  have hlow := hred.inv_card_le_purity
  have hhigh := hred.purity_le_one
  rw [card_leftBits_eq, Nat.cast_pow, Nat.cast_ofNat] at hlow
  exact ⟨hlow, hhigh⟩

/-- For any normalized $n$-qubit state $\psi$, the subsystem linear entropy satisfies
$0 \le L_A(\psi) \le 1 - 2^{-\lceil n/2 \rceil}$. -/
theorem subsystemLinearEntropy_bounds {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ subsystemLinearEntropy ψ ∧
      subsystemLinearEntropy ψ ≤ 1 - (2 ^ leftQubitCount n : ℝ)⁻¹ := by
  rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity]
  obtain ⟨hlow, hhigh⟩ := subsystemPurity_bounds hψ
  exact ⟨by linarith, by linarith⟩

/-- For any normalized $n$-qubit state $\psi$, the bipartite quantum mutual information is
nonnegative: $0 \le I(A:B)(\psi)$. -/
theorem bipartiteMutualInfo_nonneg {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    0 ≤ bipartiteMutualInfo ψ := by
  rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy hψ]
  linarith [entanglementEntropy_nonneg hψ]

/-- For any normalized $n$-qubit state $\psi$, the base-2 bipartite quantum mutual information is
bounded above by $2 \lceil n/2 \rceil$: $I(A:B)(\psi) \le 2 \lceil n/2 \rceil$. -/
theorem bipartiteMutualInfo_le {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ) :
    bipartiteMutualInfo ψ ≤ 2 * leftQubitCount n := by
  rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy hψ]
  linarith [entanglementEntropy_le hψ]

end QuantumMediators

/-! ### Section 3: Two-Qubit $R_Y$--$\mathrm{CNOT}$ Family and Bell-State Witness -/

section BellCircuitWitness

/-- Two-qubit pure state $\cos(\theta / 2) |00\rangle + \sin(\theta / 2) |11\rangle$ prepared by
applying $R_{Y,0}(\theta)$ followed by $\mathrm{CNOT}_{0,1}$ to $|00\rangle$. -/
noncomputable def ryCnotTwoQubitState (θ : ℝ) : QuantumInformation.QubitSpace 2 :=
  cnotGateEquiv (0 : Fin 2) 1 (by decide) (ryGateEquiv (0 : Fin 2) θ (zeroKet 2))

/-- Definitional expansion of `ryCnotTwoQubitState`. -/
lemma ryCnotTwoQubitState_def (θ : ℝ) :
    ryCnotTwoQubitState θ =
      cnotGateEquiv (0 : Fin 2) 1 (by decide) (ryGateEquiv (0 : Fin 2) θ (zeroKet 2)) := by rfl

/-- Every state in the two-qubit $R_Y$--$\mathrm{CNOT}$ family is normalized. -/
lemma isNormalizedState_ryCnotTwoQubitState (θ : ℝ) :
    QuantumInformation.IsNormalizedState (ryCnotTwoQubitState θ) := by
  rw [ryCnotTwoQubitState_def, LinearIsometryEquiv.isNormalizedState_iff,
    LinearIsometryEquiv.isNormalizedState_iff]
  exact isNormalizedState_zeroKet 2

/-- Coordinate evaluation of `ryCnotTwoQubitState θ` on computational basis bitstrings. -/
theorem ryCnotTwoQubitState_apply (θ : ℝ) (x : Fin 2 → Bool) :
    (ryCnotTwoQubitState θ).ofLp x =
      if x 0 = x 1 then
        if x 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)
      else 0 := by
  rw [ryCnotTwoQubitState_def, cnotGateEquiv_apply, cnotBit_apply]
  cases hx0 : x 0 <;> cases hx1 : x 1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ryGateEquiv_apply_false θ (zeroKet 2) hx0, zeroKet_apply, zeroKet_apply]
    have hx_eq : x = zeroBasisBits 2 := by
      ext i; fin_cases i <;> simp [hx0, hx1]
    have hflip_ne : QuantumInformation.bitFlip (0 : Fin 2) x ≠ zeroBasisBits 2 := by
      intro h
      have h0 := congrFun h 0
      simp [QuantumInformation.bitFlip_same, hx0] at h0
    rw [show (if x = zeroBasisBits 2 then (1 : ℂ) else 0) = 1 from by simp [hx_eq],
      show (if QuantumInformation.bitFlip (0 : Fin 2) x = zeroBasisBits 2 then (1 : ℂ) else 0) = 0
        from by simp [hflip_ne]]
    simp
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ryGateEquiv_apply_false θ (zeroKet 2) hx0, zeroKet_apply, zeroKet_apply]
    have hx_ne : x ≠ zeroBasisBits 2 := by
      intro h
      have h1 := congrFun h 1
      simp [hx1] at h1
    have hflip_ne : QuantumInformation.bitFlip (0 : Fin 2) x ≠ zeroBasisBits 2 := by
      intro h
      have h0 := congrFun h 0
      simp [QuantumInformation.bitFlip_same, hx0] at h0
    simp [hx_ne, hflip_ne]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have hbit0 : QuantumInformation.bitFlip (1 : Fin 2) x 0 = true := by
      rw [QuantumInformation.bitFlip_ne x (by decide : (0 : Fin 2) ≠ 1)]
      exact hx0
    rw [ryGateEquiv_apply_true θ (zeroKet 2) hbit0, zeroKet_apply, zeroKet_apply]
    have h1_ne : QuantumInformation.bitFlip (1 : Fin 2) x ≠ zeroBasisBits 2 := by
      intro h
      have h0 := congrFun h 0
      simp [hbit0] at h0
    have h01_ne : QuantumInformation.bitFlip (0 : Fin 2) (QuantumInformation.bitFlip 1 x) ≠
        zeroBasisBits 2 := by
      intro h
      have h1 := congrFun h 1
      rw [QuantumInformation.bitFlip_ne _ (by decide : (1 : Fin 2) ≠ 0),
        QuantumInformation.bitFlip_same, hx1] at h1
      simp at h1
    simp [h1_ne, h01_ne]
  · simp only [↓reduceIte]
    have hbit0 : QuantumInformation.bitFlip (1 : Fin 2) x 0 = true := by
      rw [QuantumInformation.bitFlip_ne x (by decide : (0 : Fin 2) ≠ 1)]
      exact hx0
    rw [ryGateEquiv_apply_true θ (zeroKet 2) hbit0, zeroKet_apply, zeroKet_apply]
    have h1_ne : QuantumInformation.bitFlip (1 : Fin 2) x ≠ zeroBasisBits 2 := by
      intro h
      have h0 := congrFun h 0
      simp [hbit0] at h0
    have h01_eq : QuantumInformation.bitFlip (0 : Fin 2) (QuantumInformation.bitFlip 1 x) =
        zeroBasisBits 2 := by
      ext i
      fin_cases i
      · simp [QuantumInformation.bitFlip_same, hbit0]
      · dsimp
        change QuantumInformation.bitFlip (0 : Fin 2) (QuantumInformation.bitFlip 1 x) 1 =
          zeroBasisBits 2 1
        rw [QuantumInformation.bitFlip_ne _ (by decide : (1 : Fin 2) ≠ 0),
          QuantumInformation.bitFlip_same, hx1]
        simp
    rw [show (if QuantumInformation.bitFlip (0 : Fin 2) (QuantumInformation.bitFlip 1 x) =
          zeroBasisBits 2 then (1 : ℂ) else 0) = 1 from by simp [h01_eq],
      show (if QuantumInformation.bitFlip (1 : Fin 2) x = zeroBasisBits 2 then (1 : ℂ) else 0) = 0
        from by simp [h1_ne]]
    simp

/-- Reduced density matrix of `ryCnotTwoQubitState θ` on the first qubit: diagonal with entries
$\cos^2(\theta/2)$ on $|0\rangle$ and $\sin^2(\theta/2)$ on $|1\rangle$. -/
theorem partialTraceRight_ryCnotTwoQubitState (θ : ℝ) :
    (bipartiteDensityMatrix (ryCnotTwoQubitState θ)).partialTraceRight =
      Matrix.diagonal (fun xL : Fin (leftQubitCount 2) → Bool ↦
        if xL ⟨0, by simp⟩ then ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)
        else ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)) := by
  let eR : (Fin (rightQubitCount 2) → Bool) ≃ Bool :=
    { toFun := fun f ↦ f ⟨0, by simp⟩
      invFun := fun b _ ↦ b
      left_inv := fun f ↦ funext fun i ↦ by
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
        rw [hi]
      right_inv := fun _ ↦ rfl }
  ext xL yL
  rw [Matrix.partialTraceRight_apply, Matrix.diagonal_apply]
  rw [← eR.symm.sum_comp, Fintype.sum_bool]
  have hsym0 : ∀ (u : Fin (leftQubitCount 2) → Bool) (b : Bool),
      (bipartiteBitEquiv 2).symm (u, eR.symm b) 0 = u ⟨0, by simp⟩ := fun u b ↦ by
    exact bipartiteBitEquiv_symm_apply_left 2 u (eR.symm b) (by simp)
  have hsym1 : ∀ (u : Fin (leftQubitCount 2) → Bool) (b : Bool),
      (bipartiteBitEquiv 2).symm (u, eR.symm b) 1 = b := fun u b ↦ by
    have h := bipartiteBitEquiv_symm_apply_right 2 u (eR.symm b) (i := 1) (by simp)
    simpa [eR] using h
  have hxy : xL = yL ↔ xL ⟨0, by simp⟩ = yL ⟨0, by simp⟩ := by
    constructor
    · intro h; rw [h]
    · intro h
      funext i
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi, h]
  simp only [bipartiteDensityMatrix_apply, ryCnotTwoQubitState_apply, hsym0, hsym1, hxy]
  cases hx : xL ⟨0, by simp⟩ <;> cases hy : yL ⟨0, by simp⟩ <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_mul,
      add_zero, zero_add, star_zero, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, sq]

/-- Canonical two-qubit entangling circuit preparing the Bell state
$\frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ by applying $R_{Y,0}(\pi / 2)$ followed by
$\mathrm{CNOT}_{0,1}$ to $|00\rangle$. -/
noncomputable def bellCircuitState : QuantumInformation.QubitSpace 2 :=
  ryCnotTwoQubitState (Real.pi / 2)

/-- Definitional expansion of `bellCircuitState`. -/
lemma bellCircuitState_def :
    bellCircuitState = ryCnotTwoQubitState (Real.pi / 2) := by rfl

/-- The two-qubit Bell circuit state `bellCircuitState` is normalized. -/
lemma isNormalizedState_bellCircuitState :
    QuantumInformation.IsNormalizedState bellCircuitState := by
  rw [bellCircuitState_def]
  exact isNormalizedState_ryCnotTwoQubitState (Real.pi / 2)

private lemma partialTraceRight_bellCircuitState :
    (bipartiteDensityMatrix bellCircuitState).partialTraceRight =
      (Fintype.card (Fin (leftQubitCount 2) → Bool) : ℝ)⁻¹ •
        (1 : Matrix (Fin (leftQubitCount 2) → Bool) (Fin (leftQubitCount 2) → Bool) ℂ) := by
  have hcard : (Fintype.card (Fin (leftQubitCount 2) → Bool) : ℝ) = 2 := by simp
  have hpi4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hcos : Real.cos (Real.pi / 2 / 2) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [hpi4, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsin : Real.sin (Real.pi / 2 / 2) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [hpi4, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [bellCircuitState_def, partialTraceRight_ryCnotTwoQubitState, hcard]
  ext xL yL
  rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul]
  by_cases h : xL = yL
  · cases hx : xL ⟨0, by simp⟩ <;> simp [h, hcos, hsin]
  · simp [h]

/-- The two-qubit Bell circuit state `bellCircuitState` achieves maximal single-qubit entanglement
entropy $S_A = 1$ bit. -/
theorem entanglementEntropy_bellCircuitState :
    entanglementEntropy bellCircuitState = 1 := by
  rw [entanglementEntropy_def, partialTraceRight_bellCircuitState,
    Matrix.vonNeumannEntropyTwo_inv_card_smul_one, card_leftBits_eq, leftQubitCount_two, pow_one,
    Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne']

/-- The two-qubit Bell circuit state `bellCircuitState` achieves maximal bipartite quantum mutual
information $I(A:B) = 2$ bits. -/
theorem bipartiteMutualInfo_bellCircuitState :
    bipartiteMutualInfo bellCircuitState = 2 := by
  rw [bipartiteMutualInfo_eq_two_mul_entanglementEntropy isNormalizedState_bellCircuitState,
    entanglementEntropy_bellCircuitState, mul_one]

/-- The two-qubit Bell circuit state `bellCircuitState` has maximally mixed reduced subsystem purity
$\gamma_A = 1 / 2$. -/
theorem subsystemPurity_bellCircuitState :
    subsystemPurity bellCircuitState = 1 / 2 := by
  rw [subsystemPurity_def, partialTraceRight_bellCircuitState, Matrix.purity_inv_card_smul_one,
    card_leftBits_eq, leftQubitCount_two, pow_one, Nat.cast_ofNat, one_div]

/-- The two-qubit Bell circuit state `bellCircuitState` has subsystem linear entropy $L_A = 1 / 2$.
-/
theorem subsystemLinearEntropy_bellCircuitState :
    subsystemLinearEntropy bellCircuitState = 1 / 2 := by
  rw [subsystemLinearEntropy_eq_one_sub_subsystemPurity, subsystemPurity_bellCircuitState]
  norm_num

/-- **Maximal Two-Qubit Entanglement Witness**: there exists a normalized two-qubit circuit state
(`bellCircuitState`) achieving $S_A = 1$, $I(A:B) = 2$, $\gamma_A = 1/2$, and $L_A = 1/2$. -/
theorem exists_bellCircuitState_witness :
    ∃ ψ : QuantumInformation.QubitSpace 2,
      QuantumInformation.IsNormalizedState ψ ∧
      entanglementEntropy ψ = 1 ∧
      bipartiteMutualInfo ψ = 2 ∧
      subsystemPurity ψ = 1 / 2 ∧
      subsystemLinearEntropy ψ = 1 / 2 :=
  ⟨bellCircuitState, isNormalizedState_bellCircuitState, entanglementEntropy_bellCircuitState,
    bipartiteMutualInfo_bellCircuitState, subsystemPurity_bellCircuitState,
    subsystemLinearEntropy_bellCircuitState⟩

end BellCircuitWitness

end Papers.arxiv_2603_16321
