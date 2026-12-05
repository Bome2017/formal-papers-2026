module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quantum Annealing, Ising–QUBO Equivalence, and Minor Embedding

Quantum annealing foundations: adiabatic interpolation Hamiltonians, Ising–QUBO equivalence via
$z_i = (s_i + 1) / 2$, Pauli-$Z$ problem-Hamiltonian ground-state equivalence on `QubitSpace n`,
and minor embedding on hardware connectivity graphs `SimpleGraph V`.

## Main declarations

- `adiabaticSchedule`, `adiabaticHamiltonian`, `isSymmetric_adiabaticHamiltonian`,
  `expectationValue_adiabaticHamiltonian`, `expectationValue_adiabaticHamiltonian_mem_Icc`.
- `isingEnergy`, `IsIsingMinSol`, `spinToZeroOne`, `zeroOneToSpin`, `spinZeroOneEquiv`,
  `isBinaryVec_spinToZeroOne_iff`, `isIsingSpinVec_zeroOneToSpin_iff`, `quboToIsingCoupling`,
  `quboToIsingField`, `quboToIsingConst`, `quboObj_spinToZeroOne_eq_isingEnergy`,
  `isQUBOMinSol_iff_isIsingMinSol`, `exists_isIsingMinSol`.
- `quboProblemOp`, `bitstringToBinary`, `exists_ground_ket_quboProblemOp`,
  `isQUBOMinSol_bitstringToBinary_iff`, `sInf_expectationValue_quboProblemOp_eq_sInf_quboObj`.
- `isingCouplingGraph`, `ChainEmbedding`, `chainEdges`, `interChainEdges`, `embeddedChainShift`,
  `embeddedIsingEnergy`, `logicalSpin`, `embeddedIsingEnergy_eq_isingEnergy_sub_of_unbroken`,
  `embeddedIsingEnergy_chainBreak_ge`, `fin3Cycle4ChainEmbedding`.

## Source correspondence

- `main.tex` (Section 2.2 `\label{sec:Background}`, lines 205--222,
  `arXiv:2609.00861`): Eq. (12) (`adiabaticSchedule`, `adiabaticHamiltonian`), Eqs. (13)--(14)
  (`isingEnergy`, `spinToZeroOne`, `quboObj_spinToZeroOne_eq_isingEnergy`, `quboProblemOp`,
  `sInf_expectationValue_quboProblemOp_eq_sInf_quboObj`), and minor embedding (`ChainEmbedding`,
  `embeddedIsingEnergy`, `embeddedIsingEnergy_eq_isingEnergy_sub_of_unbroken`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2609_00861

/-! ### Adiabatic interpolation Hamiltonian and annealing schedule -/

section AdiabaticInterpolation

/-- Linear annealing schedule $s(t) = t / \mathcal{T}$ for annealing duration $\mathcal{T}$. -/
noncomputable def adiabaticSchedule (T t : ℝ) : ℝ := t / T
lemma adiabaticSchedule_def (T t : ℝ) : adiabaticSchedule T t = t / T := rfl
@[simp, grind =] lemma adiabaticSchedule_apply (T t : ℝ) : adiabaticSchedule T t = t / T := rfl
lemma adiabaticSchedule_zero (T : ℝ) : adiabaticSchedule T 0 = 0 := zero_div T
lemma adiabaticSchedule_self {T : ℝ} (hT : 0 < T) : adiabaticSchedule T T = 1 := div_self hT.ne'
lemma adiabaticSchedule_mem_Icc {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    adiabaticSchedule T t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht0 hT.le, (div_le_one hT).mpr htT⟩
lemma adiabaticSchedule_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (adiabaticSchedule T) :=
  fun _ _ h ↦ div_lt_div_of_pos_right h hT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Adiabatic interpolation Hamiltonian $H(s) = (1 - s) H_D + s H_P$. -/
def adiabaticHamiltonian (HD HP : H →ₗ[ℂ] H) (s : ℝ) : H →ₗ[ℂ] H :=
  ((1 - s : ℝ) : ℂ) • HD + (s : ℂ) • HP
lemma adiabaticHamiltonian_def (HD HP : H →ₗ[ℂ] H) (s : ℝ) :
    adiabaticHamiltonian HD HP s = ((1 - s : ℝ) : ℂ) • HD + (s : ℂ) • HP := rfl
@[simp, grind =] lemma adiabaticHamiltonian_apply (HD HP : H →ₗ[ℂ] H) (s : ℝ) (ψ : H) :
    adiabaticHamiltonian HD HP s ψ = ((1 - s : ℝ) : ℂ) • HD ψ + (s : ℂ) • HP ψ := rfl
@[simp] lemma adiabaticHamiltonian_zero (HD HP : H →ₗ[ℂ] H) :
    adiabaticHamiltonian HD HP 0 = HD := by simp [adiabaticHamiltonian_def]
@[simp] lemma adiabaticHamiltonian_one (HD HP : H →ₗ[ℂ] H) :
    adiabaticHamiltonian HD HP 1 = HP := by simp [adiabaticHamiltonian_def]
lemma adiabaticHamiltonian_adiabaticSchedule_zero (T : ℝ) (HD HP : H →ₗ[ℂ] H) :
    adiabaticHamiltonian HD HP (adiabaticSchedule T 0) = HD := by simp
lemma adiabaticHamiltonian_adiabaticSchedule_self {T : ℝ} (hT : 0 < T) (HD HP : H →ₗ[ℂ] H) :
    adiabaticHamiltonian HD HP (adiabaticSchedule T T) = HP := by
  rw [adiabaticSchedule_self hT, adiabaticHamiltonian_one]
/-- Symmetry (Hermiticity) is preserved under adiabatic interpolation. -/
theorem isSymmetric_adiabaticHamiltonian {HD HP : H →ₗ[ℂ] H}
    (hD : HD.IsSymmetric) (hP : HP.IsSymmetric) (s : ℝ) :
    (adiabaticHamiltonian HD HP s).IsSymmetric := by
  rw [adiabaticHamiltonian_def]
  exact (hD.smul (Complex.conj_ofReal (1 - s))).add (hP.smul (Complex.conj_ofReal s))
/-- Expectation-value interpolation identity for `adiabaticHamiltonian`. -/
theorem expectationValue_adiabaticHamiltonian (HD HP : H →ₗ[ℂ] H) (s : ℝ) (ψ : H) :
    QuantumInformation.expectationValue (adiabaticHamiltonian HD HP s) ψ =
      (1 - s) * QuantumInformation.expectationValue HD ψ +
        s * QuantumInformation.expectationValue HP ψ := by
  rw [adiabaticHamiltonian_def, QuantumInformation.expectationValue_add,
    QuantumInformation.expectationValue_real_smul, QuantumInformation.expectationValue_real_smul]
/-- For $s \in [0, 1]$, $\langle H(s) \rangle_\psi$ lies between $\langle H_D \rangle_\psi$ and
$\langle H_P \rangle_\psi$. -/
theorem expectationValue_adiabaticHamiltonian_mem_Icc (HD HP : H →ₗ[ℂ] H) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ψ : H) :
    QuantumInformation.expectationValue (adiabaticHamiltonian HD HP s) ψ ∈
      Set.Icc (min (QuantumInformation.expectationValue HD ψ)
          (QuantumInformation.expectationValue HP ψ))
        (max (QuantumInformation.expectationValue HD ψ)
          (QuantumInformation.expectationValue HP ψ)) := by
  rw [expectationValue_adiabaticHamiltonian]
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  exact ⟨le_trans (le_of_eq (by ring)) (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _)
      h1s) (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.1)),
    le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1s)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)) (le_of_eq (by ring))⟩

end AdiabaticInterpolation

/-! ### Ising energy and QUBO–Ising bijection -/

section IsingAndQubo

variable {n : ℕ}

/-- Upper-triangular Ising energy
$J_{\mathrm{Is}}(s) = \sum_i h_i s_i + \sum_{i < j} J_{ij} s_i s_j$. -/
def isingEnergy (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ i, h i * s i + ∑ i, ∑ j, if i < j then J i j * s i * s j else 0
lemma isingEnergy_def (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    isingEnergy h J s = ∑ i, h i * s i + ∑ i, ∑ j, if i < j then J i j * s i * s j else 0 := rfl
@[simp, grind =] lemma isingEnergy_apply (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) :
    isingEnergy h J s = ∑ i, h i * s i + ∑ i, ∑ j, if i < j then J i j * s i * s j else 0 := rfl
/-- Predicate asserting that `s` minimizes `isingEnergy h J` over `{-1, 1}^n`. -/
def IsIsingMinSol (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec s ∧
    ∀ s', Optimization.Qubo.IsIsingSpinVec s' → isingEnergy h J s ≤ isingEnergy h J s'
lemma isIsingMinSol_def (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    IsIsingMinSol h J s = (Optimization.Qubo.IsIsingSpinVec s ∧
      ∀ s', Optimization.Qubo.IsIsingSpinVec s' → isingEnergy h J s ≤ isingEnergy h J s') := rfl
@[simp, grind =] lemma isIsingMinSol_iff (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) : IsIsingMinSol h J s ↔ Optimization.Qubo.IsIsingSpinVec s ∧
      ∀ s', Optimization.Qubo.IsIsingSpinVec s' → isingEnergy h J s ≤ isingEnergy h J s' := Iff.rfl
/-- Affine map $z_i = (s_i + 1) / 2$ sending spins `{-1, 1}` to binary `{0, 1}`. -/
noncomputable def spinToZeroOne (s : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (s i + 1) / 2
lemma spinToZeroOne_def (s : Fin n → ℝ) : spinToZeroOne s = fun i ↦ (s i + 1) / 2 := rfl
@[simp, grind =] lemma spinToZeroOne_apply (s : Fin n → ℝ) (i : Fin n) :
    spinToZeroOne s i = (s i + 1) / 2 := rfl
/-- Inverse affine map $s_i = 2 z_i - 1$ sending binary `{0, 1}` to spins `{-1, 1}`. -/
def zeroOneToSpin (z : Fin n → ℝ) : Fin n → ℝ := fun i ↦ 2 * z i - 1
lemma zeroOneToSpin_def (z : Fin n → ℝ) : zeroOneToSpin z = fun i ↦ 2 * z i - 1 := rfl
@[simp, grind =] lemma zeroOneToSpin_apply (z : Fin n → ℝ) (i : Fin n) :
    zeroOneToSpin z i = 2 * z i - 1 := rfl
lemma spinToZeroOne_eq_isingToBinary_neg (s : Fin n → ℝ) :
    spinToZeroOne s = Optimization.Qubo.isingToBinary (-s) := by
  ext i; rw [spinToZeroOne_apply, Optimization.Qubo.isingToBinary_apply, Pi.neg_apply]; ring
@[simp] lemma zeroOneToSpin_spinToZeroOne (s : Fin n → ℝ) :
    zeroOneToSpin (spinToZeroOne s) = s := by ext i; simp; ring
@[simp] lemma spinToZeroOne_zeroOneToSpin (z : Fin n → ℝ) :
    spinToZeroOne (zeroOneToSpin z) = z := by ext i; simp
/-- Explicit affine equivalence between spin space and binary space on `Fin n → ℝ`. -/
noncomputable def spinZeroOneEquiv (n : ℕ) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := spinToZeroOne; invFun := zeroOneToSpin
  left_inv := zeroOneToSpin_spinToZeroOne; right_inv := spinToZeroOne_zeroOneToSpin
@[simp, grind =] lemma spinZeroOneEquiv_apply (s : Fin n → ℝ) :
    spinZeroOneEquiv n s = spinToZeroOne s := rfl
@[simp, grind =] lemma spinZeroOneEquiv_symm_apply (z : Fin n → ℝ) :
    (spinZeroOneEquiv n).symm z = zeroOneToSpin z := rfl
private lemma isIsingSpinVec_neg_iff {ι : Type*} (s : ι → ℝ) :
    Optimization.Qubo.IsIsingSpinVec (-s) ↔ Optimization.Qubo.IsIsingSpinVec s := by
  rw [Optimization.Qubo.isIsingSpinVec_iff, Optimization.Qubo.isIsingSpinVec_iff]
  refine forall_congr' fun i ↦ ?_; simp only [Pi.neg_apply]
  exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun _ ↦ Or.inr (by linarith)) (fun _ ↦ Or.inl (by linarith))⟩
/-- `spinToZeroOne s` is binary if and only if `s` is an Ising spin vector. -/
theorem isBinaryVec_spinToZeroOne_iff (s : Fin n → ℝ) :
    UnitCommitment.IsBinaryVec (spinToZeroOne s) ↔ Optimization.Qubo.IsIsingSpinVec s := by
  rw [spinToZeroOne_eq_isingToBinary_neg, Optimization.Qubo.isBinaryVec_isingToBinary_iff,
    isIsingSpinVec_neg_iff]
/-- `zeroOneToSpin z` is an Ising spin vector if and only if `z` is binary. -/
theorem isIsingSpinVec_zeroOneToSpin_iff (z : Fin n → ℝ) :
    Optimization.Qubo.IsIsingSpinVec (zeroOneToSpin z) ↔ UnitCommitment.IsBinaryVec z := by
  rw [← isBinaryVec_spinToZeroOne_iff, spinToZeroOne_zeroOneToSpin]
/-- Symmetric Ising coupling matrix $J_{ij} = (Q_{ij} + Q_{ji}) / 4$ induced by $Q$. -/
noncomputable def quboToIsingCoupling (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Q i j + Q j i) / 4
lemma quboToIsingCoupling_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboToIsingCoupling Q = Matrix.of fun i j ↦ (Q i j + Q j i) / 4 := rfl
@[simp, grind =] lemma quboToIsingCoupling_apply (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    quboToIsingCoupling Q i j = (Q i j + Q j i) / 4 := rfl
lemma isSymm_quboToIsingCoupling (Q : Matrix (Fin n) (Fin n) ℝ) :
    (quboToIsingCoupling Q).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quboToIsingCoupling_apply, add_comm]
/-- Local Ising fields $h_i = \frac{1}{4}\sum_j (Q_{ij} + Q_{ji})$ induced by $Q$. -/
noncomputable def quboToIsingField (Q : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ j, (Q i j + Q j i)) / 4
lemma quboToIsingField_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboToIsingField Q = fun i ↦ (∑ j, (Q i j + Q j i)) / 4 := rfl
@[simp, grind =] lemma quboToIsingField_apply (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quboToIsingField Q i = (∑ j, (Q i j + Q j i)) / 4 := rfl
/-- Constant offset $\frac{1}{4}(\sum_{i,j} Q_{ij} + \sum_i Q_{ii})$ from $z = (s + 1)/2$. -/
noncomputable def quboToIsingConst (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((∑ i, ∑ j, Q i j) + ∑ i, Q i i) / 4
lemma quboToIsingConst_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboToIsingConst Q = ((∑ i, ∑ j, Q i j) + ∑ i, Q i i) / 4 := rfl
private lemma sum_matrix_quad_split (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * s i * s j) =
      (∑ i, A i i * s i ^ 2) + ∑ i, ∑ j, if i < j then (A i j + A j i) * s i * s j else 0 := by
  have h1 : (∑ i, ∑ j, if i = j then A i j * s i * s j else 0) = ∑ i, A i i * s i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_ite_eq, sq, mul_assoc]
  have h2 : (∑ i, ∑ j, if j < i then A i j * s i * s j else 0) =
      ∑ i, ∑ j, if i < j then A j i * s i * s j else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsplit : (∑ i, ∑ j, A i j * s i * s j) =
      (∑ i, ∑ j, if i = j then A i j * s i * s j else 0) +
        (∑ i, ∑ j, if i < j then A i j * s i * s j else 0) +
        ∑ i, ∑ j, if j < i then A i j * s i * s j else 0 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy i j with h | rfl | h <;>
        [simp [h, h.ne, h.not_gt]; simp; simp [h, h.ne', h.not_gt]]
  rw [hsplit, h1, h2, add_assoc]; congr 1; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
/-- **Exact QUBO-to-Ising Equivalence**: for any QUBO matrix $Q$ and Ising spin vector
$s \in \{-1, 1\}^n$, `quboObj Q 0 0 (spinToZeroOne s)` equals
`isingEnergy (quboToIsingField Q) (quboToIsingCoupling Q) s + quboToIsingConst Q`. -/
theorem quboObj_spinToZeroOne_eq_isingEnergy (Q : Matrix (Fin n) (Fin n) ℝ)
    {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    Optimization.Qubo.quboObj Q 0 0 (spinToZeroOne s) =
      isingEnergy (quboToIsingField Q) (quboToIsingCoupling Q) s + quboToIsingConst Q := by
  rw [Optimization.Qubo.quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, spinToZeroOne_apply]
  have hexp : ∑ i, ∑ j, Q i j * ((s i + 1) / 2) * ((s j + 1) / 2) =
      (∑ i, ∑ j, Q i j * s i * s j) / 4 + (∑ i, ∑ j, Q i j * s i) / 4 +
        (∑ i, ∑ j, Q i j * s j) / 4 + (∑ i, ∑ j, Q i j) / 4 := by
    simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (∑ i, ∑ j, Q i j * s i) / 4 + (∑ i, ∑ j, Q i j * s j) / 4 =
      ∑ i, quboToIsingField Q i * s i := by
    rw [Finset.sum_comm (f := fun i j ↦ Q i j * s j)]; simp only [Finset.sum_div,
      quboToIsingField_apply, div_mul_eq_mul_div, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiag : (∑ i, Q i i * s i ^ 2) = ∑ i, Q i i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hs.sq_eq_one i, mul_one]
  have hcoup : (∑ i, ∑ j, if i < j then (Q i j + Q j i) * s i * s j else 0) / 4 =
      ∑ i, ∑ j, if i < j then quboToIsingCoupling Q i j * s i * s j else 0 := by
    simp only [Finset.sum_div, quboToIsingCoupling_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hexp, sum_matrix_quad_split Q s, hdiag, add_div, hcoup, isingEnergy_def,
    quboToIsingConst_def]; linarith
/-- Minimizing `quboObj Q 0 0` over `{0, 1}^n` at `spinToZeroOne s` is equivalent to minimizing
`isingEnergy (quboToIsingField Q) (quboToIsingCoupling Q)` over `{-1, 1}^n` at `s`. -/
theorem isQUBOMinSol_iff_isIsingMinSol (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    Optimization.Qubo.IsQUBOMinSol Q 0 0 (spinToZeroOne s) ↔
      IsIsingMinSol (quboToIsingField Q) (quboToIsingCoupling Q) s := by
  rw [Optimization.Qubo.isQUBOMinSol_iff, isBinaryVec_spinToZeroOne_iff, isIsingMinSol_iff]
  refine and_congr_right fun hs ↦ ⟨fun h s' hs' ↦ ?_, fun h z' hz' ↦ ?_⟩
  · have hle := h (spinToZeroOne s') ((isBinaryVec_spinToZeroOne_iff s').mpr hs')
    rw [quboObj_spinToZeroOne_eq_isingEnergy Q hs,
      quboObj_spinToZeroOne_eq_isingEnergy Q hs'] at hle; linarith
  · have hs' := (isIsingSpinVec_zeroOneToSpin_iff z').mpr hz'
    have hz_eq := quboObj_spinToZeroOne_eq_isingEnergy Q hs'
    rw [spinToZeroOne_zeroOneToSpin] at hz_eq
    rw [quboObj_spinToZeroOne_eq_isingEnergy Q hs, hz_eq]; linarith [h (zeroOneToSpin z') hs']
/-- Every finite Ising energy function attains a global minimum over `{-1, 1}^n`. -/
theorem exists_isIsingMinSol (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) :
    ∃ s, IsIsingMinSol h J s := by
  let spinOf : (Fin n → Bool) → (Fin n → ℝ) := fun x i ↦ QuantumInformation.bitSpin (x i)
  obtain ⟨xStar, _, hxStar⟩ :=
    Finset.exists_min_image Finset.univ (fun x ↦ isingEnergy h J (spinOf x)) Finset.univ_nonempty
  refine ⟨spinOf xStar, fun i ↦ ?_, fun s' hs' ↦ ?_⟩
  · dsimp only [spinOf]; cases xStar i
    · exact Or.inl QuantumInformation.bitSpin_false
    · exact Or.inr QuantumInformation.bitSpin_true
  · classical
    let x' : Fin n → Bool := fun i ↦ decide (s' i = -1)
    have hx'eq : spinOf x' = s' := funext fun i ↦ by
      rcases hs' i with h1 | hm1
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp [spinOf, x', h1, hne]
      · simp [spinOf, x', hm1]
    rw [← hx'eq]; exact hxStar x' (Finset.mem_univ x')

end IsingAndQubo

/-! ### Quantum operator realization and adiabatic ground-state equivalence -/

section QuantumProblemOperator

variable {n : ℕ}

/-- Problem Hamiltonian $H_P$ on `QubitSpace n` encoding `quboObj Q 0 0` via Pauli-$Z$. -/
noncomputable def quboProblemOp (Q : Matrix (Fin n) (Fin n) ℝ) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.generalIsingHamiltonianOp
    (Matrix.of fun i j ↦ if i < j then quboToIsingCoupling Q i j else 0)
    (quboToIsingField Q) (quboToIsingConst Q)
lemma quboProblemOp_def (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboProblemOp Q = QuantumInformation.generalIsingHamiltonianOp
      (Matrix.of fun i j ↦ if i < j then quboToIsingCoupling Q i j else 0)
      (quboToIsingField Q) (quboToIsingConst Q) := rfl
/-- Binary vector `Fin n → ℝ` decoded from a computational basis bitstring `x : Fin n → Bool`. -/
noncomputable def bitstringToBinary (x : Fin n → Bool) : Fin n → ℝ :=
  spinToZeroOne (fun i ↦ QuantumInformation.bitSpin (x i))
lemma bitstringToBinary_def (x : Fin n → Bool) :
    bitstringToBinary x = spinToZeroOne (fun i ↦ QuantumInformation.bitSpin (x i)) := rfl
@[simp, grind =] lemma bitstringToBinary_apply (x : Fin n → Bool) (i : Fin n) :
    bitstringToBinary x i = if x i then 0 else 1 := by
  rw [bitstringToBinary_def, spinToZeroOne_apply, add_comm, QuantumInformation.half_one_add_bitSpin]
theorem isBinaryVec_bitstringToBinary (x : Fin n → Bool) :
    UnitCommitment.IsBinaryVec (bitstringToBinary x) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by rw [bitstringToBinary_apply]; cases x i <;> simp
theorem exists_bitstring_bitstringToBinary_eq {z : Fin n → ℝ}
    (hz : UnitCommitment.IsBinaryVec z) : ∃ x : Fin n → Bool, bitstringToBinary x = z := by
  classical
  refine ⟨fun i ↦ decide (z i = 0), funext fun i ↦ ?_⟩; rw [bitstringToBinary_apply]
  rcases (UnitCommitment.isBinaryVec_iff z).mp hz i with h0 | h1 <;> [simp [h0]; simp [h1]]
/-- Diagonal computational-basis representation of `quboProblemOp Q`. -/
theorem quboProblemOp_eq_diagBasisOp (Q : Matrix (Fin n) (Fin n) ℝ) :
    quboProblemOp Q = QuantumInformation.diagBasisOp
      (fun x ↦ Optimization.Qubo.quboObj Q 0 0 (bitstringToBinary x)) := by
  rw [quboProblemOp_def, QuantumInformation.generalIsingHamiltonianOp_eq_diagBasisOp]
  congr 1; ext x
  have hs : Optimization.Qubo.IsIsingSpinVec (fun i ↦ QuantumInformation.bitSpin (x i)) :=
    (Optimization.Qubo.isIsingSpinVec_iff _).mpr fun i ↦ by
      cases x i <;> [exact Or.inl QuantumInformation.bitSpin_false;
        exact Or.inr QuantumInformation.bitSpin_true]
  rw [bitstringToBinary_def, quboObj_spinToZeroOne_eq_isingEnergy Q hs, isingEnergy_def]
  have hquad : (∑ i, ∑ j, (Matrix.of fun i j ↦ if i < j then quboToIsingCoupling Q i j else 0)
      i j * (QuantumInformation.bitSpin (x i) * QuantumInformation.bitSpin (x j))) =
      ∑ i, ∑ j, if i < j then quboToIsingCoupling Q i j *
        QuantumInformation.bitSpin (x i) * QuantumInformation.bitSpin (x j) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.of_apply]; split_ifs <;> ring
  rw [hquad]; ring
theorem isSymmetric_quboProblemOp (Q : Matrix (Fin n) (Fin n) ℝ) : (quboProblemOp Q).IsSymmetric :=
  QuantumInformation.isSymmetric_generalIsingHamiltonianOp _ (quboToIsingField Q)
    (quboToIsingConst Q)
theorem isSymmetric_adiabaticQuboHamiltonian (Q : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    (adiabaticHamiltonian QuantumInformation.qaoaMixerHamiltonian
      (quboProblemOp Q) s).IsSymmetric :=
  isSymmetric_adiabaticHamiltonian QuantumInformation.isSymmetric_qaoaMixerHamiltonian
    (isSymmetric_quboProblemOp Q) s
theorem quboProblemOp_ket (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    quboProblemOp Q (QuantumInformation.ket x) = (Optimization.Qubo.quboObj Q 0 0
      (bitstringToBinary x) : ℂ) • QuantumInformation.ket x := by
  rw [quboProblemOp_eq_diagBasisOp, QuantumInformation.diagBasisOp_ket]
theorem expectationValue_quboProblemOp_ket (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    QuantumInformation.expectationValue (quboProblemOp Q) (QuantumInformation.ket x) =
      Optimization.Qubo.quboObj Q 0 0 (bitstringToBinary x) := by
  rw [quboProblemOp_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]
/-- **Adiabatic Ground-State Attainment Theorem**: there exists `xStar : Fin n → Bool` whose
decoded binary vector minimizes `quboObj Q 0 0` over `{0, 1}^n` and whose ket `|xStar⟩` minimizes
`expectationValue (quboProblemOp Q)` over all normalized states. -/
theorem exists_ground_ket_quboProblemOp (Q : Matrix (Fin n) (Fin n) ℝ) :
    ∃ xStar : Fin n → Bool, Optimization.Qubo.IsQUBOMinSol Q 0 0 (bitstringToBinary xStar) ∧
      (∀ ψ : QuantumInformation.QubitSpace n, QuantumInformation.IsNormalizedState ψ →
        QuantumInformation.expectationValue (quboProblemOp Q) (QuantumInformation.ket xStar) ≤
          QuantumInformation.expectationValue (quboProblemOp Q) ψ) ∧
      QuantumInformation.expectationValue (quboProblemOp Q) (QuantumInformation.ket xStar) =
        Optimization.Qubo.quboObj Q 0 0 (bitstringToBinary xStar) := by
  obtain ⟨xStar, hxStar⟩ := QuantumInformation.exists_ground_ket_diagBasisOp
    (fun x ↦ Optimization.Qubo.quboObj Q 0 0 (bitstringToBinary x))
  refine ⟨xStar, ⟨isBinaryVec_bitstringToBinary xStar, fun z' hz' ↦ ?_⟩, fun ψ hψ ↦ ?_,
    expectationValue_quboProblemOp_ket Q xStar⟩
  · obtain ⟨x', rfl⟩ := exists_bitstring_bitstringToBinary_eq hz'
    have hle := hxStar (QuantumInformation.ket x') (QuantumInformation.isNormalizedState_ket x')
    rwa [QuantumInformation.expectationValue_diagBasisOp_ket,
      QuantumInformation.expectationValue_diagBasisOp_ket] at hle
  · rw [quboProblemOp_eq_diagBasisOp]; exact hxStar ψ hψ
/-- A basis ket `|x⟩` minimizes `expectationValue (quboProblemOp Q)` over normalized states iff
`bitstringToBinary x` is a QUBO minimizer. -/
theorem isQUBOMinSol_bitstringToBinary_iff (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Bool) :
    Optimization.Qubo.IsQUBOMinSol Q 0 0 (bitstringToBinary x) ↔
      ∀ ψ : QuantumInformation.QubitSpace n, QuantumInformation.IsNormalizedState ψ →
        QuantumInformation.expectationValue (quboProblemOp Q) (QuantumInformation.ket x) ≤
          QuantumInformation.expectationValue (quboProblemOp Q) ψ := by
  refine ⟨fun hmin ψ hψ ↦ ?_, fun hmin ↦ ⟨isBinaryVec_bitstringToBinary x, fun z' hz' ↦ ?_⟩⟩
  · rw [quboProblemOp_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]
    exact QuantumInformation.le_expectationValue_diagBasisOp
      (fun y ↦ hmin.le_of_isBinaryVec (isBinaryVec_bitstringToBinary y)) hψ
  · obtain ⟨x', rfl⟩ := exists_bitstring_bitstringToBinary_eq hz'
    have hle := hmin (QuantumInformation.ket x') (QuantumInformation.isNormalizedState_ket x')
    rwa [expectationValue_quboProblemOp_ket, expectationValue_quboProblemOp_ket] at hle
/-- The infimum of `quboObj Q 0 0` over binary vectors equals its value at any QUBO minimizer. -/
lemma sInf_quboObj_eq_of_isQUBOMinSol {Q : Matrix (Fin n) (Fin n) ℝ} {zStar : Fin n → ℝ}
    (hzStar : Optimization.Qubo.IsQUBOMinSol Q 0 0 zStar) :
    sInf (Optimization.Qubo.quboObj Q 0 0 '' {z : Fin n → ℝ | UnitCommitment.IsBinaryVec z}) =
      Optimization.Qubo.quboObj Q 0 0 zStar :=
  le_antisymm (csInf_le ⟨_, fun _ ⟨_, hz, e⟩ ↦ e ▸ hzStar.le_of_isBinaryVec hz⟩
      ⟨zStar, hzStar.isBinaryVec, rfl⟩)
    (le_csInf ⟨_, zStar, hzStar.isBinaryVec, rfl⟩ fun _ ⟨_, hz, e⟩ ↦
      e ▸ hzStar.le_of_isBinaryVec hz)
/-- **Adiabatic Ground-State Equivalence Theorem**: the infimum of
`expectationValue (quboProblemOp Q) ψ` over all normalized states `ψ` equals the infimum of
`quboObj Q 0 0 z` over all binary vectors `z ∈ {0, 1}^n`. -/
theorem sInf_expectationValue_quboProblemOp_eq_sInf_quboObj (Q : Matrix (Fin n) (Fin n) ℝ) :
    sInf (QuantumInformation.expectationValue (quboProblemOp Q) ''
        {ψ : QuantumInformation.QubitSpace n | QuantumInformation.IsNormalizedState ψ}) =
      sInf (Optimization.Qubo.quboObj Q 0 0 '' {z : Fin n → ℝ | UnitCommitment.IsBinaryVec z}) := by
  obtain ⟨xStar, hmin, hq, heq⟩ := exists_ground_ket_quboProblemOp Q
  have hQ_eq : sInf (QuantumInformation.expectationValue (quboProblemOp Q) ''
      {ψ : QuantumInformation.QubitSpace n | QuantumInformation.IsNormalizedState ψ}) =
      QuantumInformation.expectationValue (quboProblemOp Q) (QuantumInformation.ket xStar) :=
    le_antisymm (csInf_le ⟨_, fun _ ⟨ψ, hψ, e⟩ ↦ e ▸ hq ψ hψ⟩ ⟨QuantumInformation.ket xStar,
        QuantumInformation.isNormalizedState_ket xStar, rfl⟩)
      (le_csInf ⟨_, QuantumInformation.ket xStar, QuantumInformation.isNormalizedState_ket xStar,
        rfl⟩ fun _ ⟨ψ, hψ, e⟩ ↦ e ▸ hq ψ hψ)
  rw [hQ_eq, heq, sInf_quboObj_eq_of_isQUBOMinSol hmin]

end QuantumProblemOperator

/-! ### Minor embedding on hardware connectivity graphs -/

section MinorEmbedding

/-- Logical Ising interaction graph on `Fin n` connecting pairs with nonzero coupling in `J`. -/
def isingCouplingGraph {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ J i j ≠ 0) ∨ (j < i ∧ J j i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩
@[simp, grind =] lemma isingCouplingGraph_adj {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (isingCouplingGraph J).Adj i j ↔ (i < j ∧ J i j ≠ 0) ∨ (j < i ∧ J j i ≠ 0) := Iff.rfl
/-- Minor embedding of a logical interaction graph `L : SimpleGraph (Fin n)` into a physical
hardware graph `G : SimpleGraph V` using nonempty, pairwise disjoint, connected chains. -/
@[ext]
structure ChainEmbedding (n : ℕ) {V : Type*} (G : SimpleGraph V) (L : SimpleGraph (Fin n)) where
  /-- Physical qubit chain assigned to each logical variable `i : Fin n`. -/
  chains : Fin n → Finset V
  /-- Every logical variable is represented by at least one physical qubit. -/
  nonempty_chain : ∀ i, (chains i).Nonempty
  /-- Physical chains representing distinct logical variables are disjoint. -/
  disjoint_chains : Pairwise fun i j ↦ Disjoint (chains i) (chains j)
  /-- Each chain induces a connected subgraph of `G`. -/
  connected_chain : ∀ i, (G.induce (chains i : Set V)).Connected
  /-- Every logical coupling `(i, j)` has a physical `G`-edge between chains. -/
  adjacent_chains : ∀ ⦃i j : Fin n⦄, L.Adj i j → ∃ u ∈ chains i, ∃ v ∈ chains j, G.Adj u v
/-- Physical `G`-edges lying inside a chain `c : Finset V`. -/
def chainEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    Finset (Sym2 V) := c.sym2.filter (· ∈ G.edgeSet)
lemma chainEdges_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    chainEdges G c = c.sym2.filter (· ∈ G.edgeSet) := rfl
@[simp, grind =] lemma mem_chainEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Finset V) {e : Sym2 V} : e ∈ chainEdges G c ↔ (∀ u ∈ e, u ∈ c) ∧ e ∈ G.edgeSet := by
  rw [chainEdges_def, Finset.mem_filter, Finset.mem_sym2_iff]
/-- Ordered physical `G`-edges connecting two chains `c₁` and `c₂`. -/
def interChainEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₁ c₂ : Finset V) : Finset (V × V) := (c₁ ×ˢ c₂).filter (fun p ↦ G.Adj p.1 p.2)
lemma interChainEdges_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₁ c₂ : Finset V) :
    interChainEdges G c₁ c₂ = (c₁ ×ˢ c₂).filter (fun p ↦ G.Adj p.1 p.2) := rfl
@[simp, grind =] lemma mem_interChainEdges {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₁ c₂ : Finset V) {p : V × V} :
    p ∈ interChainEdges G c₁ c₂ ↔ p.1 ∈ c₁ ∧ p.2 ∈ c₂ ∧ G.Adj p.1 p.2 := by
  rw [interChainEdges_def, Finset.mem_filter, Finset.mem_product, and_assoc]

section ChainOps

variable {n : ℕ} {V : Type*} {G : SimpleGraph V} {L : SimpleGraph (Fin n)}

/-- Connectedness guarantees at least one physical edge in every chain of size at least `2`. -/
theorem ChainEmbedding.nonempty_chainEdges_of_one_lt_card [DecidableRel G.Adj]
    (E : ChainEmbedding n G L) {i : Fin n} (hcard : 1 < (E.chains i).card) :
    (chainEdges G (E.chains i)).Nonempty := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨w⟩ := (E.connected_chain i) ⟨u, hu⟩ ⟨v, hv⟩
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ =>
    exact ⟨s(u, z.1), (mem_chainEdges G _).mpr ⟨fun x hx ↦ by
        rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> [exact hu; exact z.2],
      (SimpleGraph.mem_edgeSet G).mpr ((SimpleGraph.induce_adj ..).mp hadj)⟩⟩
/-- Whenever `L.Adj i j`, there is a physical `G`-edge connecting `E.chains i` and `E.chains j`. -/
theorem ChainEmbedding.nonempty_interChainEdges [DecidableRel G.Adj] (E : ChainEmbedding n G L)
    {i j : Fin n} (hij : L.Adj i j) : (interChainEdges G (E.chains i) (E.chains j)).Nonempty := by
  obtain ⟨u, hu, v, hv, huv⟩ := E.adjacent_chains hij
  exact ⟨(u, v), (mem_interChainEdges G _ _).mpr ⟨hu, hv, huv⟩⟩
/-- Decoded logical spin vector $s_{L, i} = \frac{1}{|C_i|} \sum_{v \in C_i} s_v$. -/
noncomputable def logicalSpin (E : ChainEmbedding n G L) (s : V → ℝ) : Fin n → ℝ :=
  fun i ↦ (∑ v ∈ E.chains i, s v) / (E.chains i).card
lemma logicalSpin_def (E : ChainEmbedding n G L) (s : V → ℝ) :
    logicalSpin E s = fun i ↦ (∑ v ∈ E.chains i, s v) / (E.chains i).card := rfl
@[simp, grind =] lemma logicalSpin_apply (E : ChainEmbedding n G L) (s : V → ℝ) (i : Fin n) :
    logicalSpin E s i = (∑ v ∈ E.chains i, s v) / (E.chains i).card := rfl
lemma logicalSpin_eq_of_unbroken (E : ChainEmbedding n G L) {s : V → ℝ} {i : Fin n}
    (hunbroken : ∀ u ∈ E.chains i, ∀ v ∈ E.chains i, s u = s v)
    {u : V} (hu : u ∈ E.chains i) : logicalSpin E s i = s u := by
  rw [logicalSpin_apply, Finset.sum_congr rfl fun v hv ↦ hunbroken v hv u hu, Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (E.nonempty_chain i).card_pos).ne']
/-- Constant ferromagnetic ground-state energy shift along all physical chain edges. -/
noncomputable def embeddedChainShift [DecidableRel G.Adj] (E : ChainEmbedding n G L)
    (chainStrength : ℝ) : ℝ :=
  chainStrength * ∑ i : Fin n, ((chainEdges G (E.chains i)).card : ℝ)
lemma embeddedChainShift_def [DecidableRel G.Adj] (E : ChainEmbedding n G L) (chainStrength : ℝ) :
    embeddedChainShift E chainStrength =
      chainStrength * ∑ i : Fin n, ((chainEdges G (E.chains i)).card : ℝ) := rfl
/-- Embedded physical Ising energy on `G` with ferromagnetic chain coupling `-chainStrength`. -/
noncomputable def embeddedIsingEnergy [DecidableRel G.Adj] (E : ChainEmbedding n G L)
    (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (chainStrength : ℝ) (s : V → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ v ∈ E.chains i, (h i / (E.chains i).card) * s v) +
    (∑ i : Fin n, ∑ j : Fin n, if i < j then ∑ p ∈ interChainEdges G (E.chains i) (E.chains j),
      (J i j / (interChainEdges G (E.chains i) (E.chains j)).card) * s p.1 * s p.2 else 0) -
    chainStrength * ∑ i : Fin n, ∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s)
lemma embeddedIsingEnergy_def [DecidableRel G.Adj] (E : ChainEmbedding n G L)
    (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ) (chainStrength : ℝ) (s : V → ℝ) :
    embeddedIsingEnergy E h J chainStrength s =
      (∑ i : Fin n, ∑ v ∈ E.chains i, (h i / (E.chains i).card) * s v) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then
          ∑ p ∈ interChainEdges G (E.chains i) (E.chains j),
            (J i j / (interChainEdges G (E.chains i) (E.chains j)).card) * s p.1 * s p.2 else 0) -
        chainStrength * ∑ i : Fin n, ∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s) := rfl
/-- **Minor-Embedding Energy Equivalence Theorem**: for unbroken spins in `{-1, 1}` on chains
when every nonzero upper-triangular coupling `J i j` (`i < j`) is an edge of `L`, `logicalSpin E s`
is an Ising spin vector and `embeddedIsingEnergy` shifts `isingEnergy` by `-embeddedChainShift`. -/
theorem embeddedIsingEnergy_eq_isingEnergy_sub_of_unbroken [DecidableRel G.Adj]
    (E : ChainEmbedding n G L) (h : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (hJL : ∀ i j, i < j → J i j ≠ 0 → L.Adj i j) (chainStrength : ℝ) {s : V → ℝ}
    (hs : ∀ i, ∀ u ∈ E.chains i, s u = 1 ∨ s u = -1)
    (hunbroken : ∀ i, ∀ u ∈ E.chains i, ∀ v ∈ E.chains i, s u = s v) :
    Optimization.Qubo.IsIsingSpinVec (logicalSpin E s) ∧
      embeddedIsingEnergy E h J chainStrength s =
        isingEnergy h J (logicalSpin E s) - embeddedChainShift E chainStrength := by
  have hlog : ∀ i, ∀ u ∈ E.chains i, s u = logicalSpin E s i := fun i u hu ↦
    (logicalSpin_eq_of_unbroken E (hunbroken i) hu).symm
  have hspin : Optimization.Qubo.IsIsingSpinVec (logicalSpin E s) :=
    (Optimization.Qubo.isIsingSpinVec_iff _).mpr fun i ↦ by
      obtain ⟨u, hu⟩ := E.nonempty_chain i; rw [← hlog i u hu]; exact hs i u hu
  refine ⟨hspin, ?_⟩
  have hfield : (∑ i : Fin n, ∑ v ∈ E.chains i, (h i / (E.chains i).card) * s v) =
      ∑ i : Fin n, h i * logicalSpin E s i := Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hlog i v hv], Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr (E.nonempty_chain i).card_pos).ne']
  have hcoup : (∑ i : Fin n, ∑ j : Fin n, if i < j then
        ∑ p ∈ interChainEdges G (E.chains i) (E.chains j),
          (J i j / (interChainEdges G (E.chains i) (E.chains j)).card) * s p.1 * s p.2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then J i j * logicalSpin E s i * logicalSpin E s j
        else 0 := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hij
    · by_cases hJ : J i j = 0
      · simp [hJ]
      · rw [Finset.sum_congr rfl fun p hp ↦ by
            obtain ⟨hp1, hp2, _⟩ := (mem_interChainEdges G _ _).mp hp
            rw [hlog i p.1 hp1, hlog j p.2 hp2], Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr
            (E.nonempty_interChainEdges (hJL i j hij hJ)).card_pos).ne']
    · rfl
  have hchain : (∑ i : Fin n, ∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s)) =
      ∑ i : Fin n, ((chainEdges G (E.chains i)).card : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
    have h1 : ∀ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s) = 1 := fun e he ↦ by
      obtain ⟨hmem, _⟩ := (mem_chainEdges G (E.chains i)).mp he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [Sym2.map_mk, Sym2.mul_mk]
        rw [hlog i u (hmem u (Sym2.mem_mk_left u v)), hlog i v (hmem v (Sym2.mem_mk_right u v)),
          ← sq, hspin.sq_eq_one i]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [embeddedIsingEnergy_def, hfield, hcoup, hchain, isingEnergy_def, embeddedChainShift_def]
/-- **Chain-Break Penalty Lower Bound**: breaking a physical chain edge `(u₀, v₀)` increases the
ferromagnetic chain energy by at least `2 * chainStrength` above `-embeddedChainShift`. -/
theorem embeddedIsingEnergy_chainBreak_ge [DecidableRel G.Adj]
    (E : ChainEmbedding n G L) {chainStrength : ℝ} (hc : 0 ≤ chainStrength)
    {s : V → ℝ} (hs : ∀ i, ∀ u ∈ E.chains i, s u = 1 ∨ s u = -1) {i₀ : Fin n} {u₀ v₀ : V}
    (hu₀ : u₀ ∈ E.chains i₀) (hv₀ : v₀ ∈ E.chains i₀) (hadj : G.Adj u₀ v₀)
    (hbreak : s u₀ ≠ s v₀) : -embeddedChainShift E chainStrength + 2 * chainStrength ≤
      -chainStrength * ∑ i : Fin n, ∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s) := by
  classical
  have he_le : ∀ i, ∀ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s) ≤ 1 := fun i e he ↦ by
    obtain ⟨hmem, _⟩ := (mem_chainEdges G (E.chains i)).mp he
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Sym2.map_mk, Sym2.mul_mk]
      rcases hs i u (hmem u (Sym2.mem_mk_left u v)) with h1 | h1 <;>
        rcases hs i v (hmem v (Sym2.mem_mk_right u v)) with h2 | h2 <;> (rw [h1, h2]; norm_num)
  have hbreak_prod : Sym2.mul (s(u₀, v₀).map s) = -1 := by
    simp only [Sym2.map_mk, Sym2.mul_mk]
    rcases hs i₀ u₀ hu₀ with h1 | h1 <;> rcases hs i₀ v₀ hv₀ with h2 | h2 <;>
      first | exact absurd (h1.trans h2.symm) hbreak | (rw [h1, h2]; norm_num)
  have he₀ : s(u₀, v₀) ∈ chainEdges G (E.chains i₀) := (mem_chainEdges G (E.chains i₀)).mpr
    ⟨fun x hx ↦ by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption,
      (SimpleGraph.mem_edgeSet G).mpr hadj⟩
  have hinner_le : ∀ i : Fin n, (∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s)) ≤
      ((chainEdges G (E.chains i)).card : ℝ) := fun i ↦ by
    calc (∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s))
        ≤ ∑ _e ∈ chainEdges G (E.chains i), (1 : ℝ) := Finset.sum_le_sum fun e he ↦ he_le i e he
      _ = ((chainEdges G (E.chains i)).card : ℝ) := by simp
  have hi₀_le : (∑ e ∈ chainEdges G (E.chains i₀), Sym2.mul (e.map s)) ≤
      ((chainEdges G (E.chains i₀)).card : ℝ) - 2 := by
    rw [← Finset.add_sum_erase _ _ he₀, hbreak_prod]
    have herase : (∑ e ∈ (chainEdges G (E.chains i₀)).erase s(u₀, v₀), Sym2.mul (e.map s)) ≤
        (((chainEdges G (E.chains i₀)).erase s(u₀, v₀)).card : ℝ) := by
      calc (∑ e ∈ (chainEdges G (E.chains i₀)).erase s(u₀, v₀), Sym2.mul (e.map s))
          ≤ ∑ _e ∈ (chainEdges G (E.chains i₀)).erase s(u₀, v₀), (1 : ℝ) :=
            Finset.sum_le_sum fun e he ↦ he_le i₀ e (Finset.erase_subset _ _ he)
        _ = (((chainEdges G (E.chains i₀)).erase s(u₀, v₀)).card : ℝ) := by simp
    have hcard : (((chainEdges G (E.chains i₀)).erase s(u₀, v₀)).card : ℝ) =
        ((chainEdges G (E.chains i₀)).card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem he₀, Nat.cast_sub (Finset.card_pos.mpr ⟨_, he₀⟩), Nat.cast_one]
    linarith
  have hsum_le : (∑ i : Fin n, ∑ e ∈ chainEdges G (E.chains i), Sym2.mul (e.map s)) ≤
      (∑ i : Fin n, ((chainEdges G (E.chains i)).card : ℝ)) - 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase
      (Finset.univ : Finset (Fin n)) (fun i ↦ ((chainEdges G (E.chains i)).card : ℝ))
      (Finset.mem_univ i₀)]
    linarith [Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ ↦ hinner_le i]
  exact le_trans (le_of_eq (by rw [embeddedChainShift_def]; ring))
    (le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hsum_le hc)) (le_of_eq (by ring)))

end ChainOps

end MinorEmbedding

/-! ### Non-degenerate concrete witnesses -/

section Witnesses

/-- Non-symmetric `2 × 2` QUBO matrix used for concrete ground-state verification. -/
def nonSymmQuboFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => 0 | 1, 1 => -1
/-- Concrete non-symmetric `Fin 2` QUBO-to-Ising and ground-state equivalence witness. -/
theorem quboProblemOp_fin2_ground_witness :
    Optimization.Qubo.IsQUBOMinSol nonSymmQuboFin2 0 0 ![1, 1] ∧
      QuantumInformation.expectationValue (quboProblemOp nonSymmQuboFin2)
        (QuantumInformation.ket (fun _ : Fin 2 ↦ false)) = -2 ∧
      sInf (QuantumInformation.expectationValue (quboProblemOp nonSymmQuboFin2) ''
        {ψ : QuantumInformation.QubitSpace 2 | QuantumInformation.IsNormalizedState ψ}) = -2 := by
  have hbin : UnitCommitment.IsBinaryVec (![(1 : ℝ), 1]) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> exact Or.inr rfl
  have hmin : Optimization.Qubo.IsQUBOMinSol nonSymmQuboFin2 0 0 ![1, 1] := by
    rw [Optimization.Qubo.isQUBOMinSol_iff]; refine ⟨hbin, fun x hx ↦ ?_⟩
    rw [Optimization.Qubo.quboObj_eq_sum, Optimization.Qubo.quboObj_eq_sum]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, nonSymmQuboFin2, Matrix.of_apply]
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx 0 with h0 | h0 <;>
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx 1 with h1 | h1 <;> simp [h0, h1]
    norm_num
  refine ⟨hmin, ?_, ?_⟩
  · rw [expectationValue_quboProblemOp_ket, Optimization.Qubo.quboObj_eq_sum]
    simp [Fin.sum_univ_two, nonSymmQuboFin2]
  · rw [sInf_expectationValue_quboProblemOp_eq_sInf_quboObj,
      sInf_quboObj_eq_of_isQUBOMinSol hmin, Optimization.Qubo.quboObj_eq_sum]
    simp [Fin.sum_univ_two, nonSymmQuboFin2]
/-- The $4$-cycle hardware connectivity graph on `Fin 4` (`0 - 1 - 2 - 3 - 0`). -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩
instance instDecidableRelCycle4Adj : DecidableRel cycle4Graph.Adj :=
  fun u v ↦ decidable_of_iff ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val) Iff.rfl
/-- Concrete non-degenerate minor embedding of $K_3$ (`⊤ : SimpleGraph (Fin 3)`) into `cycle4Graph`,
assigning `{0, 1}` to logical variable `0`, `{2}` to `1`, and `{3}` to `2`. -/
def fin3Cycle4ChainEmbedding : ChainEmbedding 3 cycle4Graph (⊤ : SimpleGraph (Fin 3)) where
  chains | 0 => {0, 1} | 1 => {2} | 2 => {3}
  nonempty_chain i := by fin_cases i <;> simp
  disjoint_chains i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  connected_chain i := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; fin_cases i
    · refine ⟨⟨0, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;>
        [exact SimpleGraph.Reachable.rfl; exact SimpleGraph.Adj.reachable (by simp [cycle4Graph])]
    · refine ⟨⟨2, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw; subst hw; rfl
    · refine ⟨⟨3, by simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw; subst hw; rfl
  adjacent_chains i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
private lemma fin3Cycle4_chainEdges_zero :
    chainEdges cycle4Graph (fin3Cycle4ChainEmbedding.chains 0) = {s(0, 1)} := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_chainEdges, fin3Cycle4ChainEmbedding, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
    fin_cases u <;> fin_cases v <;> simp [cycle4Graph]
private lemma fin3Cycle4_chainEdges_singleton (i : Fin 3) (v : Fin 4)
    (hchain : fin3Cycle4ChainEmbedding.chains i = {v}) :
    chainEdges cycle4Graph (fin3Cycle4ChainEmbedding.chains i) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he; obtain ⟨hmem, hadj⟩ := (mem_chainEdges cycle4Graph _).mp he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : a = v := by simpa [hchain] using hmem a (Sym2.mem_mk_left a b)
    have hb : b = v := by simpa [hchain] using hmem b (Sym2.mem_mk_right a b)
    rw [ha, hb] at hadj; exact cycle4Graph.loopless.irrefl v ((SimpleGraph.mem_edgeSet _).mp hadj)
/-- The embedded $4$-cycle witness has one physical chain edge (`s(0, 1)`), so unbroken energy
equivalence shifts by `chainStrength`, while breaking chain `0` strictly increases energy by
`2 * chainStrength` for `0 < chainStrength`. -/
theorem fin3Cycle4ChainEmbedding_energy_witness (h : Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    {chainStrength : ℝ} (hc : 0 < chainStrength) :
    embeddedChainShift fin3Cycle4ChainEmbedding chainStrength = chainStrength ∧
      embeddedIsingEnergy fin3Cycle4ChainEmbedding h J chainStrength ![1, 1, -1, 1] =
        isingEnergy h J ![1, -1, 1] - chainStrength ∧
      embeddedIsingEnergy fin3Cycle4ChainEmbedding 0 0 chainStrength ![1, 1, -1, 1] <
        embeddedIsingEnergy fin3Cycle4ChainEmbedding 0 0 chainStrength ![-1, 1, -1, 1] := by
  have h1 := fin3Cycle4_chainEdges_singleton 1 2 rfl
  have h2 := fin3Cycle4_chainEdges_singleton 2 3 rfl
  have hshift : embeddedChainShift fin3Cycle4ChainEmbedding chainStrength = chainStrength := by
    rw [embeddedChainShift_def, Fin.sum_univ_three, fin3Cycle4_chainEdges_zero, h1, h2]; simp
  have hunb_fn : ∀ (h' : Fin 3 → ℝ) (J' : Matrix (Fin 3) (Fin 3) ℝ),
      embeddedIsingEnergy fin3Cycle4ChainEmbedding h' J' chainStrength ![1, 1, -1, 1] =
        isingEnergy h' J' ![1, -1, 1] - chainStrength := fun h' J' ↦ by
    have heq := (embeddedIsingEnergy_eq_isingEnergy_sub_of_unbroken fin3Cycle4ChainEmbedding h' J'
      (fun _ _ hij _ ↦ hij.ne) chainStrength (s := ![1, 1, -1, 1])
      (fun i u hu ↦ by fin_cases i <;> fin_cases u <;> simp_all [fin3Cycle4ChainEmbedding])
      (fun i u hu v hv ↦ by
        fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all [fin3Cycle4ChainEmbedding])).2
    have hlog : logicalSpin fin3Cycle4ChainEmbedding ![1, 1, -1, 1] = ![1, -1, 1] := by
      ext i; fin_cases i <;> simp [logicalSpin_apply, fin3Cycle4ChainEmbedding]
    rwa [hlog, hshift] at heq
  refine ⟨hshift, hunb_fn h J, ?_⟩
  have h0 : embeddedIsingEnergy fin3Cycle4ChainEmbedding 0 0 chainStrength ![1, 1, -1, 1] =
      -chainStrength := by
    have heq0 := hunb_fn 0 0; rw [isingEnergy_def] at heq0; simpa using heq0
  have hbr : embeddedIsingEnergy fin3Cycle4ChainEmbedding 0 0 chainStrength ![-1, 1, -1, 1] =
      chainStrength := by
    rw [embeddedIsingEnergy_def]; simp [Fin.sum_univ_three, fin3Cycle4_chainEdges_zero, h1, h2]
  linarith [hc]

end Witnesses

end Papers.arxiv_2609_00861
