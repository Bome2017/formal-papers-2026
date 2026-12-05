module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28234.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitflip Gauge Transforms and NDAR Algorithm 1 (Sections 2.1–2.2)

Formalizes Section 2.1 (bitflip transforms, Eq. (3) `eq:gauge_transformation_local`, eigenvalue
preservation, QAOA initial-state and mixer invariance) and Section 2.2 (Noise-Directed Adaptive
Remapping Algorithm 1 `alg:NDAR_main`, feasibility preservation, penalty-Hamiltonian compatibility,
and multi-iteration invariance) of `arXiv:2606.28234`.

## Main definitions

- `Papers.arxiv_2606_28234.bitflipPerm`, `bitflipRule`: bitflip permutation group action and
  the unique binary NDAR gauge selection rule.
- `Papers.arxiv_2606_28234.qubitUniformState`, `qubitTransverseMixer`: standard QAOA initial
  state `|+⟩^{⊗ n}` and transverse-field mixing Hamiltonian `∑_i X_i`.
- `Papers.arxiv_2606_28234.ndarCumulativePerm`: cumulative gauge permutation across iterations
  of Algorithm 1.

## Main results

- `Papers.arxiv_2606_28234.pauliXPow_mulVec_ket_zero`: bitflip attractor alignment
  `P_y |0…0⟩ = |y⟩` (Sec. 2.1, line 451).
- `Papers.arxiv_2606_28234.gaugeTransform_pauliXPow_ising`: Eq. (3) sign-flip formula for
  1- and 2-body (and general Pauli-`Z`) diagonal Hamiltonians.
- `Papers.arxiv_2606_28234.gaugeTransform_pauliXPow_exp_qubitTransverseMixer`: invariance of
  the QAOA mixing unitary `exp(-i β ∑ X_i)` under bitflip gauges.
- `Papers.arxiv_2606_28234.bitflip_unique_gauge`: simple transitivity of the bitflip group.
- `Papers.arxiv_2606_28234.ndarStep_attractor_expectation`,
  `Papers.arxiv_2606_28234.ndarStep_attractor_feasible`: Algorithm 1 Steps 5–6 align the
  attractor `|0…0⟩` with `E*` while preserving feasibility.
- `Papers.arxiv_2606_28234.ndarRun_charpoly_eq`,
  `Papers.arxiv_2606_28234.ndarRun_feasible_card_eq`,
  `Papers.arxiv_2606_28234.ndarRun_max_feasible_cost_eq`: spectrum, feasible-set cardinality,
  and optimal feasible objective invariance across all iterations of Algorithm 1.
- `Papers.arxiv_2606_28234.gaugeTransform_penaltyHamiltonian`: compatibility of unitary gauge
  transforms with quadratic penalty Hamiltonians `H + λ ∑_j A_j^2`.
- `Papers.arxiv_2606_28234.ndar_constrained_witness`: unconditional non-degenerate witness on
  3 qubits with a hard constraint and two NDAR iterations.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Cslib.BitString Matrix

private lemma boolVec_add_self' {ι : Type*} (a : ι → Bool) : a + a = 0 := by
  ext i
  change xor (a i) (a i) = false
  cases a i <;> rfl

/-! ### Unitary Conjugation of Spectrum and Matrix Exponentials -/

section UnitaryInvariance

/-- Unitary gauge transformations preserve the characteristic polynomial (hence eigenvalues with
algebraic multiplicity; Sec. 2.1, line 455). -/
theorem gaugeTransform_unitary_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) (H : Matrix ι ι ℂ) :
    (gaugeTransform P H).charpoly = H.charpoly := by
  have hPP : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP
  rw [gaugeTransform_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPP, Matrix.one_mul]

/-- Unitary gauge transformations permute eigenvectors while preserving eigenvalues
(Sec. 2.1, line 455). -/
theorem gaugeTransform_unitary_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) {H : Matrix ι ι ℂ} {v : ι → ℂ} {μ : ℂ}
    (hv : H *ᵥ v = μ • v) :
    gaugeTransform P H *ᵥ (Pᴴ *ᵥ v) = μ • (Pᴴ *ᵥ v) := by
  have hPP : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP
  calc
    gaugeTransform P H *ᵥ (Pᴴ *ᵥ v)
        = (Pᴴ * H) *ᵥ ((P * Pᴴ) *ᵥ v) := by
            simp [gaugeTransform_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Pᴴ *ᵥ (H *ᵥ v) := by rw [hPP, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    _ = Pᴴ *ᵥ (μ • v) := by rw [hv]
    _ = μ • (Pᴴ *ᵥ v) := Matrix.mulVec_smul Pᴴ μ v

/-- Unitary gauge transformations commute with the matrix exponential:
`Pᴴ exp(A) P = exp(Pᴴ A P)`. -/
theorem gaugeTransform_exp_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    gaugeTransform P (NormedSpace.exp A) = NormedSpace.exp (gaugeTransform P A) := by
  have hPP : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP
  have hPP' : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff').mp hP
  have hPunit : IsUnit P := ⟨⟨P, Pᴴ, hPP, hPP'⟩, rfl⟩
  have hinv : P⁻¹ = Pᴴ := Matrix.inv_eq_right_inv hPP
  rw [gaugeTransform_eq, gaugeTransform_eq, ← hinv]
  exact (Matrix.exp_conj' P A hPunit).symm

end UnitaryInvariance

/-! ### Bitflip Gauge Transformations (Section 2.1, Eq. (3)) -/

section BitflipTransforms

/-- Bitwise XOR permutation `x ↦ x + y` on bitstrings `ι → Bool`. -/
def bitflipPerm {ι : Type*} (y : ι → Bool) : Equiv.Perm (ι → Bool) :=
  Equiv.addRight y

/-- Evaluation of `bitflipPerm`. -/
@[simp]
theorem bitflipPerm_apply {ι : Type*} (y x : ι → Bool) :
    bitflipPerm y x = x + y := by
  simp [bitflipPerm]

/-- `bitflipPerm` is an involution. -/
theorem bitflipPerm_inv {ι : Type*} (y : ι → Bool) :
    (bitflipPerm y)⁻¹ = bitflipPerm y := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext x i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, bitflipPerm_apply, Pi.add_apply, add_assoc]
  cases x i <;> cases y i <;> rfl

/-- The permutation matrix of `bitflipPerm y` is literally `Cslib.Quantum.pauliXPow y`
(`P_y = ⊗_i X_i^{y_i}`, Sec. 2.1, line 440). -/
theorem permMatrix_bitflipPerm {ι : Type*} [Fintype ι] (y : ι → Bool) :
    permMatrix (bitflipPerm y) = pauliXPow y := by
  ext a b
  rw [permMatrix_apply, pauliXPow_apply, bitflipPerm_apply]
  have hiff : a = b + y ↔ b = a + y := by
    constructor <;> intro h
    · rw [h, add_assoc, boolVec_add_self', add_zero]
    · rw [h, add_assoc, boolVec_add_self', add_zero]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

/-- Bitflip operators map `|0…0⟩` to `|y⟩` (Sec. 2.1, line 456). -/
theorem pauliXPow_mulVec_ket_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → Bool) :
    pauliXPow y *ᵥ (ket (0 : ι → Bool)).ofLp = (ket y).ofLp := by
  rw [← permMatrix_bitflipPerm, permMatrix_mulVec_ket, bitflipPerm_apply, zero_add]

/-- Action of a bitflip gauge on any single-qubit `Z_i`: `P_y† Z_i P_y = (-1)^{y_i} Z_i`
(Sec. 2.1, Eq. (3)). -/
theorem gaugeTransform_pauliXPow_singleQubitZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (i : ι) :
    gaugeTransform (pauliXPow y) (singleQubitZ i) =
      ((-1 : ℂ) ^ (y i).toNat) • singleQubitZ i := by
  have hcoeff : ∀ a b : ι → Bool,
      pauliCoeff (gaugeTransform (pauliXPow y) (singleQubitZ i)) a b =
        pauliCoeff (((-1 : ℂ) ^ (y i).toNat) • singleQubitZ i) a b := by
    intro a b
    rw [pauliCoeff_gaugeTransform_pauliXPow, pauliCoeff_smul, singleQubitZ_eq_pauliZPow,
      pauliCoeff_pauliZPow]
    by_cases h : a = 0 ∧ b = fun j ↦ decide (j = i)
    · rcases h with ⟨rfl, rfl⟩
      have hdot : y ⬝ᵥ (fun j : ι ↦ decide (j = i)) = y i := by
        change (∑ j : ι, y j * decide (j = i)) = y i
        have hpt : ∀ j : ι, y j * decide (j = i) = if j = i then y i else 0 := by
          intro j
          by_cases hj : j = i
          · subst hj; simp only [decide_true, ↓reduceIte]; exact Bool.and_true _
          · simp only [hj, decide_false, ↓reduceIte]; exact Bool.and_false _
        simp [hpt]
      simp only [and_self, ↓reduceIte, mul_one, hdot, signVal_eq_neg_one_pow]
      push_cast
      rfl
    · simp [h]
  rw [pauli_reconstruction (gaugeTransform (pauliXPow y) (singleQubitZ i)),
    pauli_reconstruction (((-1 : ℂ) ^ (y i).toNat) • singleQubitZ i)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hcoeff a b]

/-- Action of a bitflip gauge on any 2-body `Z_i Z_j`:
`P_y† (Z_i Z_j) P_y = (-1)^{y_i + y_j} Z_i Z_j` (Sec. 2.1, Eq. (3)). -/
theorem gaugeTransform_pauliXPow_singleQubitZ_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (i j : ι) :
    gaugeTransform (pauliXPow y) (singleQubitZ i * singleQubitZ j) =
      ((-1 : ℂ) ^ ((y i).toNat + (y j).toNat)) • (singleQubitZ i * singleQubitZ j) := by
  rw [gaugeTransform_mul_of_mem_unitaryGroup (pauliXPow_mem_unitaryGroup y),
    gaugeTransform_pauliXPow_singleQubitZ, gaugeTransform_pauliXPow_singleQubitZ,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

/-- Action of a bitflip gauge on an arbitrary Pauli-`Z` string `Z_s`:
`P_y† Z_s P_y = (-1)^{y · s} Z_s` (Sec. 2.1, line 454). -/
theorem gaugeTransform_pauliXPow_pauliZPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y s : ι → Bool) :
    gaugeTransform (pauliXPow y) (pauliZPow s) =
      (signVal (y ⬝ᵥ s) : ℂ) • pauliZPow s := by
  rw [gaugeTransform_eq, (pauliXPow_isHermitian y).eq]
  have hcomm : pauliXPow y * pauliZPow s =
      (signVal (y ⬝ᵥ s) : ℂ) • (pauliZPow s * pauliXPow y) := by
    rw [pauliZPow_mul_pauliXPow, smul_smul]
    have hs : (signVal (y ⬝ᵥ s) : ℂ) * (signVal (y ⬝ᵥ s) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (y ⬝ᵥ s)
    rw [hs, one_smul]
  rw [hcomm, Matrix.smul_mul, Matrix.mul_assoc, pauliXPow_mul_self, Matrix.mul_one]

/-- Exact Ising / 2-local diagonal Hamiltonian bitflip transformation (Sec. 2.1, Eq. (3)
`eq:gauge_transformation_local`, lines 447–453):
`P_y† (h₀ I + ∑_i h_i Z_i + ∑_{i,j} h_{ij} Z_i Z_j) P_y` flips the signs of each `h_i` by
`(-1)^{y_i}` and each `h_{ij}` by `(-1)^{y_i + y_j}`. -/
theorem gaugeTransform_pauliXPow_ising {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (h₀ : ℝ) (h₁ : ι → ℝ) (h₂ : ι → ι → ℝ) :
    gaugeTransform (pauliXPow y)
        ((h₀ : ℂ) • 1 + (∑ i : ι, (h₁ i : ℂ) • singleQubitZ i) +
          ∑ i : ι, ∑ j : ι, (h₂ i j : ℂ) • (singleQubitZ i * singleQubitZ j)) =
      (h₀ : ℂ) • 1 +
        (∑ i : ι, (((-1 : ℂ) ^ (y i).toNat) * (h₁ i : ℂ)) • singleQubitZ i) +
        ∑ i : ι, ∑ j : ι,
          (((-1 : ℂ) ^ ((y i).toNat + (y j).toNat)) * (h₂ i j : ℂ)) •
            (singleQubitZ i * singleQubitZ j) := by
  simp only [gaugeTransform_add, gaugeTransform_smul, gaugeTransform_sum,
    gaugeTransform_one_of_mem_unitaryGroup (pauliXPow_mem_unitaryGroup y),
    gaugeTransform_pauliXPow_singleQubitZ, gaugeTransform_pauliXPow_singleQubitZ_mul,
    smul_smul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]

/-- Standard QAOA equal-superposition initial state `|+⟩^{⊗ n}` on `ι` qubits
(Sec. 2.1 line 459, Sec. 4.1 line 951). -/
noncomputable def qubitUniformState (ι : Type*) [Fintype ι] : EuclideanSpace ℂ (ι → Bool) :=
  WithLp.toLp 2 fun _ : ι → Bool ↦ ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℂ)⁻¹)

/-- `qubitUniformState ι` is a unit vector (`‖|+⟩^{⊗ n}‖ = 1`). -/
theorem norm_qubitUniformState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖qubitUniformState ι‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hsq : ‖qubitUniformState ι‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [qubitUniformState, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp [hpos.ne']
  nlinarith [norm_nonneg (qubitUniformState ι)]

/-- Every bitflip operator leaves the QAOA initial state `|+⟩^{⊗ n}` invariant
(Sec. 2.1, line 459). -/
theorem pauliXPow_mulVec_qubitUniformState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) :
    pauliXPow y *ᵥ (qubitUniformState ι).ofLp = (qubitUniformState ι).ofLp := by
  ext x
  simp [Matrix.mulVec, dotProduct, pauliXPow_apply, qubitUniformState]

/-- Standard QAOA transverse-field mixing Hamiltonian `B = ∑_i X_i` on `ι` qubits
(Sec. 2.1 line 459, Sec. 4.1 Eq. (13)). -/
noncomputable def qubitTransverseMixer (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  ∑ i : ι, singleQubitX i

/-- The transverse-field mixer is Hermitian. -/
theorem qubitTransverseMixer_isHermitian (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (qubitTransverseMixer ι).IsHermitian := by
  rw [qubitTransverseMixer, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (singleQubitX_isHermitian i).eq

/-- The transverse-field mixer is 1-local (Table 1, Binary row). -/
theorem isLocalQubitOp_qubitTransverseMixer (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsLocalQubitOp 1 (qubitTransverseMixer ι) := by
  rw [qubitTransverseMixer]
  exact isLocalQubitOp_sum Finset.univ singleQubitX fun i _ ↦ isLocalQubitOp_singleQubitX i

/-- On any nonempty qubit register, the transverse-field mixer has exact locality 1
(Table 1, Binary row). -/
theorem hasExactQubitLocality_qubitTransverseMixer (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    HasExactQubitLocality 1 (qubitTransverseMixer ι) := by
  rw [hasExactQubitLocality_iff]
  refine ⟨isLocalQubitOp_qubitTransverseMixer ι, ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun j ↦ decide (j = i₀), 0, ?_, ?_⟩
  · rw [qubitTransverseMixer, pauliCoeff_sum]
    have hpt : ∀ i : ι, pauliCoeff (singleQubitX i) (fun j ↦ decide (j = i₀)) 0 =
        if i = i₀ then 1 else 0 := by
      intro i
      rw [singleQubitX_eq_pauliXPow, pauliCoeff_pauliXPow]
      have hiff : ((fun j : ι ↦ decide (j = i₀)) = (fun j : ι ↦ decide (j = i)) ∧
          (0 : ι → Bool) = 0) ↔ i = i₀ := by
        constructor
        · rintro ⟨heq, _⟩
          have h := congrFun heq i
          simpa using h
        · rintro rfl
          exact ⟨rfl, rfl⟩
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
    simp
  · rw [pauliWeight_zero_right]
    simp [Cslib.BitString.weight, Finset.filter_eq']

/-- Every bitflip operator commutes with the transverse-field mixer:
`P_y† (∑_i X_i) P_y = ∑_i X_i` (Sec. 2.1, line 459). -/
theorem gaugeTransform_pauliXPow_qubitTransverseMixer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) :
    gaugeTransform (pauliXPow y) (qubitTransverseMixer ι) = qubitTransverseMixer ι := by
  rw [qubitTransverseMixer, gaugeTransform_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaugeTransform_eq, (pauliXPow_isHermitian y).eq, singleQubitX_eq_pauliXPow, pauliXPow_mul,
    pauliXPow_mul, add_comm y _, add_assoc, boolVec_add_self', add_zero]

/-- The QAOA transverse-field mixing unitary `exp(-i β ∑_i X_i)` is invariant under every
bitflip gauge transformation (Sec. 2.1, line 459). -/
theorem gaugeTransform_pauliXPow_exp_qubitTransverseMixer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → Bool) (β : ℝ) :
    gaugeTransform (pauliXPow y)
        (NormedSpace.exp ((-Complex.I * (β : ℂ)) • qubitTransverseMixer ι)) =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • qubitTransverseMixer ι) := by
  rw [gaugeTransform_exp_of_mem_unitaryGroup (pauliXPow_mem_unitaryGroup y),
    gaugeTransform_smul, gaugeTransform_pauliXPow_qubitTransverseMixer]

/-- The QAOA transverse-field mixing unitary factorizes as the product of single-qubit
`X`-rotations `∏_i exp(-i β X_i)` (Sec. 2.3 & Sec. 4.1, Eq. (13)). -/
theorem exp_qubitTransverseMixer_eq_noncommProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • qubitTransverseMixer ι) =
      Finset.univ.noncommProd
        (fun i : ι ↦ NormedSpace.exp ((-Complex.I * (β : ℂ)) • singleQubitX i))
        (by
          intro i _ j _ _
          have hcomm : Commute ((-Complex.I * (β : ℂ)) • singleQubitX i)
              ((-Complex.I * (β : ℂ)) • singleQubitX j) :=
            (singleQubitX_commute i j).smul_left _ |>.smul_right _
          exact hcomm.exp) := by
  rw [qubitTransverseMixer, Finset.smul_sum]
  exact Matrix.exp_sum_of_commute Finset.univ
    (fun i : ι ↦ (-Complex.I * (β : ℂ)) • singleQubitX i)
    (fun i _ j _ _ ↦ (singleQubitX_commute i j).smul_left _ |>.smul_right _)

/-- The canonical binary NDAR gauge rule with attractor `0` and bitflip gauge
`y ↦ bitflipPerm y`. -/
def bitflipRule (ι : Type*) : NdarGaugeRule (ι → Bool) where
  attractor := 0
  gauge := bitflipPerm
  maps_attractor y := by simp

/-- Simple transitivity of the bitflip group on `{0, 1}^n` (Sec. 2.2 Ingredient 3, line 531):
for any source `x` and target `y`, there is a unique bitflip vector `z` sending `x` to `y`. -/
theorem bitflip_unique_gauge {ι : Type*} (x y : ι → Bool) :
    ∃! z : ι → Bool, bitflipPerm z x = y := by
  refine ⟨x + y, ?_, ?_⟩
  · simp only [bitflipPerm_apply, ← add_assoc, boolVec_add_self', zero_add]
  · intro z hz
    simp only [bitflipPerm_apply] at hz
    have h := congrArg (fun v ↦ x + v) hz
    simpa [← add_assoc, boolVec_add_self'] using h

end BitflipTransforms

/-! ### NDAR Algorithm 1 and Hard Constraints (Section 2.2, `alg:NDAR_main`) -/

section NdarAlgorithm

/-- Algorithm 1 Step 5 (line 504): after applying `P_{x*}` to `H_{(j-1)}`, the expectation value
of the remapped Hamiltonian in the attractor state equals the expectation value of `x*` in
`H_{(j-1)}`: `⟨0…0 | H_{(j)} | 0…0⟩ = ⟨x* | H_{(j-1)} | x*⟩`. -/
theorem ndarStep_attractor_expectation {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (xStar : ι) :
    ketExpectation (ndarStep rule state xStar).costHam rule.attractor =
      ketExpectation state.costHam xStar := by
  simp [ndarStep_costHam, rule.maps_attractor]

/-- Algorithm 1 Step 6 (lines 505, 518, 565): if the selected candidate `x*` is feasible for the
current constraint Hamiltonians, then the attractor state `|0…0⟩` is feasible for the remapped
constraint Hamiltonians `A_i ← P_{x*}† A_i P_{x*}`. -/
theorem ndarStep_attractor_feasible {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (xStar : ι)
    (hfeas : ∀ j : J, ketExpectation (state.constraints j) xStar = 0) :
    ∀ j : J, ketExpectation ((ndarStep rule state xStar).constraints j) rule.attractor = 0 := by
  intro j
  simpa [ndarStep_constraints, rule.maps_attractor] using hfeas j

/-- Greedy improvement monotonicity: whenever the selected candidate `x*` has cost at least the
current attractor cost, one NDAR step does not decrease the attractor cost. -/
theorem ndarStep_greedy_monotone {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (state : NdarState ι J) (xStar : ι)
    (himp : (ketExpectation state.costHam rule.attractor).re ≤
      (ketExpectation state.costHam xStar).re) :
    (ketExpectation state.costHam rule.attractor).re ≤
      (ketExpectation (ndarStep rule state xStar).costHam rule.attractor).re := by
  rw [ndarStep_attractor_expectation]
  exact himp

/-- Cumulative gauge permutation applied across a sequence of NDAR iterations. -/
def ndarCumulativePerm {ι : Type*} (rule : NdarGaugeRule ι) (targets : List ι) : Equiv.Perm ι :=
  targets.foldl (fun acc t ↦ acc * rule.gauge t) 1

/-- `ndarCumulativePerm` on the empty list is `1`. -/
@[simp]
theorem ndarCumulativePerm_nil {ι : Type*} (rule : NdarGaugeRule ι) :
    ndarCumulativePerm rule [] = 1 := by
  simp [ndarCumulativePerm]

private lemma foldl_mul_left {ι G : Type*} [Monoid G] (f : ι → G) (a : G) (l : List ι) :
    l.foldl (fun acc t ↦ acc * f t) a = a * l.foldl (fun acc t ↦ acc * f t) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f t), ih (f t), mul_assoc]

/-- `ndarCumulativePerm` on `t :: ts` factors as `rule.gauge t * ndarCumulativePerm rule ts`. -/
theorem ndarCumulativePerm_cons {ι : Type*} (rule : NdarGaugeRule ι) (t : ι) (ts : List ι) :
    ndarCumulativePerm rule (t :: ts) = rule.gauge t * ndarCumulativePerm rule ts := by
  simp only [ndarCumulativePerm, List.foldl_cons, one_mul]
  exact foldl_mul_left rule.gauge (rule.gauge t) ts

/-- After `T` iterations of Algorithm 1, the cost Hamiltonian equals the cumulative unitary gauge
transform of the initial cost Hamiltonian. -/
theorem ndarRun_costHam {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) :
    (ndarRun rule init targets).costHam =
      gaugeTransform (permMatrix (ndarCumulativePerm rule targets)) init.costHam := by
  induction targets generalizing init with
  | nil => simp
  | cons t ts ih =>
    rw [ndarRun_cons, ih, ndarCumulativePerm_cons, permMatrix_mul, gaugeTransform_mul,
      ndarStep_costHam]

/-- After `T` iterations of Algorithm 1, each constraint Hamiltonian equals the cumulative unitary
gauge transform of the initial constraint Hamiltonian. -/
theorem ndarRun_constraints {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) (j : J) :
    (ndarRun rule init targets).constraints j =
      gaugeTransform (permMatrix (ndarCumulativePerm rule targets)) (init.constraints j) := by
  induction targets generalizing init with
  | nil => simp
  | cons t ts ih =>
    rw [ndarRun_cons, ih, ndarCumulativePerm_cons, permMatrix_mul, gaugeTransform_mul,
      ndarStep_constraints]

/-- Spectrum invariance across arbitrary iterations of NDAR Algorithm 1. -/
theorem ndarRun_charpoly_eq {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) :
    (ndarRun rule init targets).costHam.charpoly = init.costHam.charpoly := by
  rw [ndarRun_costHam]
  exact gaugeTransform_unitary_charpoly (permMatrix_mem_unitaryGroup _) init.costHam

/-- Cardinality of the feasible set is invariant across arbitrary iterations of Algorithm 1. -/
theorem ndarRun_feasible_card_eq {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) :
    Nat.card { x : ι //
        ∀ j : J, ketExpectation ((ndarRun rule init targets).constraints j) x = 0 } =
      Nat.card { x : ι // ∀ j : J, ketExpectation (init.constraints j) x = 0 } := by
  let σ := ndarCumulativePerm rule targets
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨σ x.1, fun j ↦ by
        have hxj := x.2 j
        rw [ndarRun_constraints] at hxj
        simpa [σ] using hxj⟩
      invFun := fun y ↦ ⟨σ⁻¹ y.1, fun j ↦ by
        rw [ndarRun_constraints]
        simpa [σ] using y.2 j⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }

/-- Maximum feasible diagonal cost is invariant across arbitrary iterations of Algorithm 1. -/
theorem ndarRun_max_feasible_cost_eq {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (rule : NdarGaugeRule ι) (init : NdarState ι J) (targets : List ι) :
    { r : ℝ | ∃ x : ι,
        (∀ j : J, ketExpectation ((ndarRun rule init targets).constraints j) x = 0) ∧
        r = (ketExpectation (ndarRun rule init targets).costHam x).re } =
    { r : ℝ | ∃ x : ι,
        (∀ j : J, ketExpectation (init.constraints j) x = 0) ∧
        r = (ketExpectation init.costHam x).re } := by
  let σ := ndarCumulativePerm rule targets
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hfeas, rfl⟩
    refine ⟨σ x, fun j ↦ ?_, ?_⟩
    · have hxj := hfeas j
      rw [ndarRun_constraints] at hxj
      simpa [σ] using hxj
    · rw [ndarRun_costHam]
      simp [σ]
  · rintro ⟨y, hfeas, rfl⟩
    refine ⟨σ⁻¹ y, fun j ↦ ?_, ?_⟩
    · rw [ndarRun_constraints]
      simpa [σ] using hfeas j
    · rw [ndarRun_costHam]
      simp [σ]

/-- Penalty-Hamiltonian compatibility (Sec. 2.2, "Remarks on hard constraints", lines 558–565):
any unitary gauge transformation `P` distributes cleanly across `H' = H + λ ∑_j A_j^2`. -/
theorem gaugeTransform_penaltyHamiltonian {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {P : Matrix ι ι ℂ} (hP : P ∈ unitaryGroup ι ℂ)
    (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) :
    gaugeTransform P (penaltyHamiltonian c a lam) =
      gaugeTransform P (costHamiltonian c) +
        (lam : ℂ) • ∑ j : J, (gaugeTransform P (constraintHamiltonian (a j))) ^ 2 := by
  rw [penaltyHamiltonian_eq_add_sum, gaugeTransform_add, gaugeTransform_smul, gaugeTransform_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact gaugeTransform_sq_of_mem_unitaryGroup hP (constraintHamiltonian (a j))

/-- Under a permutation gauge `P_σ`, the penalty Hamiltonian transforms to the penalty Hamiltonian
of the permuted cost and constraint functions `c ∘ σ` and `a_j ∘ σ`. -/
theorem gaugeTransform_permMatrix_penaltyHamiltonian {ι J : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] (σ : Equiv.Perm ι) (c : ι → ℝ) (a : J → ι → ℝ) (lam : ℝ) :
    gaugeTransform (permMatrix σ) (penaltyHamiltonian c a lam) =
      penaltyHamiltonian (c ∘ σ) (fun j ↦ a j ∘ σ) lam := by
  rw [gaugeTransform_penaltyHamiltonian (permMatrix_mem_unitaryGroup σ),
    gaugeTransform_permMatrix_costHamiltonian, penaltyHamiltonian_eq_add_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constraintHamiltonian_eq_costHamiltonian, gaugeTransform_permMatrix_costHamiltonian,
    constraintHamiltonian_eq_costHamiltonian]

/-- Unconditional non-degenerate intended-domain witness for NDAR Algorithm 1 (`ndarRun`,
`NdarGaugeRule`, `penaltyHamiltonian`) on 3 qubits with a nontrivial parity hard constraint
and two greedy NDAR iterations increasing the attractor cost `0 < 3 < 5`. -/
theorem ndar_constrained_witness :
    let c : (Fin 3 → Bool) → ℝ := fun x ↦
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 3 else 0)
    let a : Fin 1 → (Fin 3 → Bool) → ℝ := fun _ x ↦
      if (x 0 ^^ x 1 ^^ x 2) = false then 0 else 1
    let init : NdarState (Fin 3 → Bool) (Fin 1) :=
      ⟨costHamiltonian c, fun j ↦ constraintHamiltonian (a j)⟩
    let rule := bitflipRule (Fin 3)
    let t₁ : Fin 3 → Bool := fun i ↦ i = 0 ∨ i = 1
    let t₂ : Fin 3 → Bool := fun i ↦ i = 0 ∨ i = 2
    let s₁ := ndarStep rule init t₁
    let s₂ := ndarRun rule init [t₁, t₂]
    (∀ j, ketExpectation (init.constraints j) 0 = 0) ∧
    (∀ j, ketExpectation (s₁.constraints j) 0 = 0) ∧
    (∀ j, ketExpectation (s₂.constraints j) 0 = 0) ∧
    (ketExpectation init.costHam 0).re = 0 ∧
    (ketExpectation s₁.costHam 0).re = 3 ∧
    (ketExpectation s₂.costHam 0).re = 5 ∧
    s₂.costHam.charpoly = init.costHam.charpoly := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j; simp
  · intro j; fin_cases j
    simp [bitflipRule]
  · intro j; fin_cases j
    simp only [ndarRun_cons, ndarRun_nil, ndarStep_constraints, ketExpectation_eq_diag,
      gaugeTransform_permMatrix_apply, bitflipRule, bitflipPerm_apply,
      constraintHamiltonian_apply, ↓reduceIte, zero_add]
    have hsum : (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 2)) +
        (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 1)) =
        fun i : Fin 3 ↦ decide (i = 1 ∨ i = 2) := by
      ext i; fin_cases i <;> decide
    rw [hsum]
    simp
  · simp
  · simp [bitflipRule]
    norm_num
  · simp only [ndarRun_cons, ndarRun_nil, ndarStep_costHam, ketExpectation_eq_diag,
      gaugeTransform_permMatrix_apply, bitflipRule, bitflipPerm_apply,
      costHamiltonian_apply, ↓reduceIte, Complex.ofReal_re, zero_add]
    have hsum : (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 2)) +
        (fun i : Fin 3 ↦ decide (i = 0 ∨ i = 1)) =
        fun i : Fin 3 ↦ decide (i = 1 ∨ i = 2) := by
      ext i; fin_cases i <;> decide
    rw [hsum]
    simp
    norm_num
  · exact ndarRun_charpoly_eq _ _ _

end NdarAlgorithm

end Papers.arxiv_2606_28234
