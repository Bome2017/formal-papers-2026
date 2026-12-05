module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Finite-Dimensional Quantum States, Trace Distance, and Hamiltonian Evolution

This module formalizes the finite-dimensional quantum mechanics setup of Section 1 ("Notation and
setup") and the Appendix of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence
time in closed quantum systems"* (`arXiv:2601.10409v3`):

1. **Quantum states and rank-one density matrices**: unit state vectors in the canonical complex
   Hilbert space `EuclideanSpace ℂ (Fin d)` (`IsPureStateVec`), rank-one pure-state density
   matrices `|ψ⟩⟨ψ|` (`pureStateMatrix`), and global-phase invariance.
2. **Fidelity, pure-state trace distance, Bures distance, and projective Euclidean distance**:
   fidelity `pureFidelity ψ φ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = Re Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|)`, pure-state trace
   distance `pureTraceDist ψ φ = √(1 - pureFidelity ψ φ)`, Bures distance
   `pureBuresDist ψ φ = √(2 - 2 ‖⟪ψ, φ⟫_ℂ‖)`, projective Euclidean distance
   `projEuclideanDist ψ φ = ⨅ θ : ℝ, ‖ψ - e^{iθ} φ‖` (coinciding with `pureBuresDist` on pure
   states via `pureBuresDist_eq_projEuclideanDist`), their comparison inequalities, the triangle
   inequality `pureTraceDist_triangle`, and the resulting
   `PseudoMetricSpace (PureState d)` structure.
3. **Schrödinger time evolution, spectral decomposition, and Hamiltonian moments**: diagonal
   Hamiltonians (`diagonalHamiltonian`), eigenbasis Schrödinger evolution (`eigenEvolveVec`,
   `eigenEvolvePureState`), general Hermitian Hamiltonian evolution (`toEigenbasis`,
   `fromEigenbasis`, `evolveVec`, `evolvePureState`) via the spectral theorem
   (`Matrix.IsHermitian.spectral_theorem`), and operator expectation values (`expectation`),
   variance (`hamiltonianVariance`), and fourth central moment (`hamiltonianFourthMoment`).
4. **Schatten-1 trace norm equivalence**: `pureTraceDist_eq_half_traceNorm` connecting
   `pureTraceDist` to `(1 / 2) * Matrix.traceNorm (pureStateMatrix ψ - pureStateMatrix φ)`
   (`PaperLib.LinearAlgebra.TraceNorm.DaySo`).

## Main declarations

* `IsPureStateVec`: unit-norm predicate `‖ψ‖ = 1` on
  `EuclideanSpace ℂ (Fin d)`.
* `pureStateMatrix`: rank-one density matrix `|ψ⟩⟨ψ|` in
  `Matrix (Fin d) (Fin d) ℂ`.
* `pureFidelity`: pure-state fidelity `‖⟪ψ, φ⟫_ℂ‖ ^ 2`.
* `pureTraceDist`: pure-state trace distance `√(1 - pureFidelity ψ φ)`.
* `pureBuresDist` and `pureBuresDist_eq_projEuclideanDist`: Bures distance
  `√(2 - 2 ‖⟪ψ, φ⟫_ℂ‖)` and its equality with `projEuclideanDist` on pure states.
* `projEuclideanDist`: projective Euclidean distance
  `⨅ θ : ℝ, ‖ψ - e^{iθ} φ‖`.
* `one_div_sqrt_two_mul_pureBuresDist_le_pureTraceDist`, `pureTraceDist_le_pureBuresDist`,
  `one_div_sqrt_two_mul_projEuclideanDist_le_pureTraceDist`, and
  `pureTraceDist_le_projEuclideanDist`: two-sided comparisons between Bures / projective
  Euclidean distance and pure-state trace distance.
* `PureState`: the subtype of unit vectors in `EuclideanSpace ℂ (Fin d)` equipped
  with `PseudoMetricSpace` via `pureTraceDist`.
* `eigenEvolveVec` and `evolveVec`: Schrödinger time evolution
  `e^{-iHt} |ψ₀⟩` in the eigenbasis and for a general Hermitian Hamiltonian `H`.
* `expectation`, `shiftedHamiltonian`,
  `hamiltonianVariance`, `hamiltonianFourthMoment`:
  expectation values `⟨A⟩ = Re Tr(|ψ₀⟩⟨ψ₀| A)` and second and fourth central moments of `H`.
* `pureTraceDist_eq_half_traceNorm`: equivalence between `pureTraceDist ψ φ` and
  `(1 / 2) * (pureStateMatrix ψ - pureStateMatrix φ).traceNorm`.

## Source correspondence

* `PRL_main.tex:262, 276` (Section "Notation and setup"): `IsPureStateVec`,
  `pureStateMatrix`, `pureFidelity`, `pureTraceDist`, `pureTraceDist_eq_half_traceNorm`,
  `eigenEvolveVec`, `evolveVec`, `expectation`, `hamiltonianVariance`, `hamiltonianFourthMoment`.
*  (`PRL_appendix.tex:88-92`): `pureBuresDist`,
  `pureBuresDist_eq_projEuclideanDist`, `one_div_sqrt_two_mul_pureBuresDist_le_pureTraceDist`,
  `pureTraceDist_le_pureBuresDist`, `one_div_sqrt_two_mul_projEuclideanDist_le_pureTraceDist`,
  `pureTraceDist_le_projEuclideanDist` (and auxiliary `projEuclideanDist`,
  `projEuclideanDist_eq_sqrt`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. Finite-Dimensional Quantum States and Rank-One Density Matrices -/

section PureStates

variable {d : ℕ}

/-- A vector `ψ` in the `d`-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin d)` is a pure
quantum state vector if it has unit Euclidean norm `‖ψ‖ = 1`. -/
def IsPureStateVec (ψ : EuclideanSpace ℂ (Fin d)) : Prop :=
  ‖ψ‖ = 1

@[simp, grind =]
theorem isPureStateVec_iff {ψ : EuclideanSpace ℂ (Fin d)} :
    IsPureStateVec ψ ↔ ‖ψ‖ = 1 :=
  Iff.rfl

theorem IsPureStateVec.norm_eq_one {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    ‖ψ‖ = 1 :=
  hψ

theorem IsPureStateVec.inner_self {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    ⟪ψ, ψ⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hψ.norm_eq_one]

/-- A vector `ψ : EuclideanSpace ℂ (Fin d)` is a pure quantum state vector if and only if its
squared coordinate amplitudes sum to `1` (`∑ k, ‖ψ k‖ ^ 2 = 1`). -/
theorem isPureStateVec_iff_sum_norm_sq {ψ : EuclideanSpace ℂ (Fin d)} :
    IsPureStateVec ψ ↔ ∑ k : Fin d, ‖ψ k‖ ^ 2 = 1 := by
  rw [isPureStateVec_iff, ← EuclideanSpace.norm_sq_eq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  nlinarith [norm_nonneg ψ]

/-- The rank-one density matrix `|ψ⟩⟨ψ|` associated with a vector `ψ : EuclideanSpace ℂ (Fin d)`,
with `(i, j)`-entry `ψ i * star (ψ j)`. -/
def pureStateMatrix (ψ : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

theorem pureStateMatrix_def (ψ : EuclideanSpace ℂ (Fin d)) :
    pureStateMatrix ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) :=
  rfl

@[simp, grind =]
theorem pureStateMatrix_apply (ψ : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    pureStateMatrix ψ i j = ψ i * star (ψ j) :=
  rfl

/-- The rank-one matrix `|ψ⟩⟨ψ|` is Hermitian. -/
@[simp]
theorem isHermitian_pureStateMatrix (ψ : EuclideanSpace ℂ (Fin d)) :
    (pureStateMatrix ψ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- The trace of `|ψ⟩⟨ψ|` equals `‖ψ‖ ^ 2`. -/
@[simp]
theorem trace_pureStateMatrix (ψ : EuclideanSpace ℂ (Fin d)) :
    (pureStateMatrix ψ).trace = (‖ψ‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureStateMatrix_apply, RCLike.star_def,
    Complex.mul_conj']
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]

/-- For a unit state vector `ψ`, the density matrix `|ψ⟩⟨ψ|` has trace `1`. -/
theorem IsPureStateVec.trace_pureStateMatrix {ψ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) : (pureStateMatrix ψ).trace = 1 := by
  rw [Papers.arxiv_2601_10409.trace_pureStateMatrix, hψ.norm_eq_one, Complex.ofReal_one, one_pow]

/-- The trace of the product of two rank-one matrices `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` equals
`‖⟪ψ, φ⟫_ℂ‖ ^ 2`. -/
@[simp]
theorem trace_pureStateMatrix_mul_pureStateMatrix (ψ φ : EuclideanSpace ℂ (Fin d)) :
    (pureStateMatrix ψ * pureStateMatrix φ).trace = (‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℂ) := by
  have h1 : (pureStateMatrix ψ * pureStateMatrix φ).trace =
      (∑ i : Fin d, ψ i * star (φ i)) * (∑ j : Fin d, φ j * star (ψ j)) := by
    rw [Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateMatrix_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hinner : ⟪ψ, φ⟫_ℂ = ∑ j : Fin d, φ j * star (ψ j) := by
    simp [PiLp.inner_apply]
  have hstar : star ⟪ψ, φ⟫_ℂ = ∑ i : Fin d, ψ i * star (φ i) := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [h1, ← hinner, ← hstar, mul_comm, RCLike.star_def, Complex.mul_conj']

/-- Global phase invariance of `|ψ⟩⟨ψ|`: scaling `ψ` by a unit-modulus complex scalar `c` leaves
`pureStateMatrix` unchanged. -/
@[simp]
theorem pureStateMatrix_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    pureStateMatrix (c • ψ) = pureStateMatrix ψ := by
  ext i j
  simp only [pureStateMatrix_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
  calc
    c * ψ i * (star c * star (ψ j)) = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = ((‖c‖ : ℂ) ^ 2) * (ψ i * star (ψ j)) := by rw [RCLike.star_def, Complex.mul_conj']
    _ = ψ i * star (ψ j) := by rw [hc, Complex.ofReal_one, one_pow, one_mul]

end PureStates

/-! ### 2. Fidelity, Pure-State Trace Distance, and Projective Euclidean Distance -/

section Distances

variable {d : ℕ}

/-- Fidelity `F(ψ, φ) = |⟨ψ | φ⟩|² = Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|)` between two vectors in
`EuclideanSpace ℂ (Fin d)`. -/
noncomputable def pureFidelity (ψ φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ‖⟪ψ, φ⟫_ℂ‖ ^ 2

theorem pureFidelity_def (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity ψ φ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 :=
  rfl

/-- Fidelity coincides with the real part of the trace `Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|)`. -/
theorem pureFidelity_eq_re_trace (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity ψ φ = ((pureStateMatrix ψ * pureStateMatrix φ).trace).re := by
  rw [trace_pureStateMatrix_mul_pureStateMatrix, ← Complex.ofReal_pow, Complex.ofReal_re,
    pureFidelity_def]

theorem pureFidelity_comm (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity ψ φ = pureFidelity φ ψ := by
  simp only [pureFidelity_def, norm_inner_symm]

@[simp]
theorem pureFidelity_nonneg (ψ φ : EuclideanSpace ℂ (Fin d)) :
    0 ≤ pureFidelity ψ φ :=
  sq_nonneg _

theorem pureFidelity_self {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    pureFidelity ψ ψ = 1 := by
  rw [pureFidelity_def, hψ.inner_self, norm_one, one_pow]

theorem pureFidelity_le_one {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureFidelity ψ φ ≤ 1 := by
  have hcs : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
    calc
      ‖⟪ψ, φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ.norm_eq_one, hφ.norm_eq_one, mul_one]
  rw [pureFidelity_def]
  nlinarith [norm_nonneg ⟪ψ, φ⟫_ℂ]

@[simp]
theorem pureFidelity_smul_left {ψ φ : EuclideanSpace ℂ (Fin d)} {c : ℂ} (hc : ‖c‖ = 1) :
    pureFidelity (c • ψ) φ = pureFidelity ψ φ := by
  simp [pureFidelity_def, inner_smul_left, hc]

@[simp]
theorem pureFidelity_smul_right {ψ φ : EuclideanSpace ℂ (Fin d)} {c : ℂ} (hc : ‖c‖ = 1) :
    pureFidelity ψ (c • φ) = pureFidelity ψ φ := by
  simp [pureFidelity_def, inner_smul_right, hc]

/-- The trace distance `d_tr(ψ, φ) = √(1 - |⟨ψ | φ⟩|²)` between pure quantum states. -/
noncomputable def pureTraceDist (ψ φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  Real.sqrt (1 - pureFidelity ψ φ)

theorem pureTraceDist_def (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist ψ φ = Real.sqrt (1 - pureFidelity ψ φ) :=
  rfl

theorem pureTraceDist_comm (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist ψ φ = pureTraceDist φ ψ := by
  rw [pureTraceDist_def, pureFidelity_comm, ← pureTraceDist_def]

@[simp]
theorem pureTraceDist_nonneg (ψ φ : EuclideanSpace ℂ (Fin d)) :
    0 ≤ pureTraceDist ψ φ :=
  Real.sqrt_nonneg _

theorem pureTraceDist_self {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    pureTraceDist ψ ψ = 0 := by
  simp [pureTraceDist_def, pureFidelity_self hψ]

theorem pureTraceDist_le_one (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist ψ φ ≤ 1 := by
  rw [pureTraceDist_def, Real.sqrt_le_one]
  exact sub_le_self 1 (pureFidelity_nonneg ψ φ)

theorem sq_pureTraceDist {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureTraceDist ψ φ ^ 2 = 1 - pureFidelity ψ φ :=
  Real.sq_sqrt (sub_nonneg.mpr (pureFidelity_le_one hψ hφ))

@[simp]
theorem pureTraceDist_smul_left {ψ φ : EuclideanSpace ℂ (Fin d)} {c : ℂ} (hc : ‖c‖ = 1) :
    pureTraceDist (c • ψ) φ = pureTraceDist ψ φ := by
  simp [pureTraceDist_def, pureFidelity_smul_left hc]

@[simp]
theorem pureTraceDist_smul_right {ψ φ : EuclideanSpace ℂ (Fin d)} {c : ℂ} (hc : ‖c‖ = 1) :
    pureTraceDist ψ (c • φ) = pureTraceDist ψ φ := by
  simp [pureTraceDist_def, pureFidelity_smul_right hc]

/-- The projective Euclidean distance `D(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = inf_θ ‖ψ - e^{iθ} φ‖₂` between vectors
representing quantum states. -/
noncomputable def projEuclideanDist (ψ φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ⨅ θ : ℝ, ‖ψ - Complex.exp (Complex.I * (θ : ℂ)) • φ‖

theorem projEuclideanDist_def (ψ φ : EuclideanSpace ℂ (Fin d)) :
    projEuclideanDist ψ φ = ⨅ θ : ℝ, ‖ψ - Complex.exp (Complex.I * (θ : ℂ)) • φ‖ :=
  rfl

theorem projEuclideanDist_le (ψ φ : EuclideanSpace ℂ (Fin d)) (θ : ℝ) :
    projEuclideanDist ψ φ ≤ ‖ψ - Complex.exp (Complex.I * (θ : ℂ)) • φ‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ θ

private lemma norm_exp_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sub_exp_I_smul_sq {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) (θ : ℝ) :
    ‖ψ - Complex.exp (Complex.I * (θ : ℂ)) • φ‖ ^ 2 =
      2 - 2 * (Complex.exp (Complex.I * (θ : ℂ)) * ⟪ψ, φ⟫_ℂ).re := by
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, norm_exp_I_mul_ofReal, one_mul,
    hψ.norm_eq_one, hφ.norm_eq_one]
  simp only [RCLike.re_eq_complex_re]
  ring

/-- Closed-form expression for the projective Euclidean distance between pure state vectors:
`projEuclideanDist ψ φ = √(2 - 2 ‖⟪ψ, φ⟫_ℂ‖)`. -/
theorem projEuclideanDist_eq_sqrt {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    projEuclideanDist ψ φ = Real.sqrt (2 - 2 * ‖⟪ψ, φ⟫_ℂ‖) := by
  apply le_antisymm
  · let θ₀ : ℝ := -Complex.arg ⟪ψ, φ⟫_ℂ
    have harg : Complex.exp (Complex.I * (θ₀ : ℂ)) * ⟪ψ, φ⟫_ℂ = (‖⟪ψ, φ⟫_ℂ‖ : ℂ) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I ⟪ψ, φ⟫_ℂ]
      have hexp : Complex.exp (Complex.I * (θ₀ : ℂ)) *
          Complex.exp ((Complex.arg ⟪ψ, φ⟫_ℂ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        suffices Complex.I * (θ₀ : ℂ) + (Complex.arg ⟪ψ, φ⟫_ℂ : ℂ) * Complex.I = 0 by
          rw [this, Complex.exp_zero]
        simp only [θ₀, Complex.ofReal_neg]
        ring
      calc
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
            (↑‖⟪ψ, φ⟫_ℂ‖ * Complex.exp (↑(Complex.arg ⟪ψ, φ⟫_ℂ) * Complex.I))
          = ↑‖⟪ψ, φ⟫_ℂ‖ * (Complex.exp (Complex.I * (θ₀ : ℂ)) *
              Complex.exp (↑(Complex.arg ⟪ψ, φ⟫_ℂ) * Complex.I)) := by ring
        _ = (‖⟪ψ, φ⟫_ℂ‖ : ℂ) := by rw [hexp, mul_one]
    have hnorm : ‖ψ - Complex.exp (Complex.I * (θ₀ : ℂ)) • φ‖ =
        Real.sqrt (2 - 2 * ‖⟪ψ, φ⟫_ℂ‖) := by
      rw [← Real.sqrt_sq (norm_nonneg (ψ - Complex.exp (Complex.I * (θ₀ : ℂ)) • φ)),
        norm_sub_exp_I_smul_sq hψ hφ θ₀, harg, Complex.ofReal_re]
    exact (projEuclideanDist_le ψ φ θ₀).trans_eq hnorm
  · refine le_ciInf fun θ ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (ψ - Complex.exp (Complex.I * (θ : ℂ)) • φ)),
      norm_sub_exp_I_smul_sq hψ hφ θ]
    apply Real.sqrt_le_sqrt
    have hre : (Complex.exp (Complex.I * (θ : ℂ)) * ⟪ψ, φ⟫_ℂ).re ≤ ‖⟪ψ, φ⟫_ℂ‖ := by
      calc
        (Complex.exp (Complex.I * (θ : ℂ)) * ⟪ψ, φ⟫_ℂ).re
          ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) * ⟪ψ, φ⟫_ℂ‖ := Complex.re_le_norm _
        _ = ‖⟪ψ, φ⟫_ℂ‖ := by rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
    linarith

/-- Lower bound (, `PRL_appendix.tex:88`):
`(1 / √2) * projEuclideanDist ψ φ ≤ pureTraceDist ψ φ`. -/
theorem one_div_sqrt_two_mul_projEuclideanDist_le_pureTraceDist
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    (1 / Real.sqrt 2) * projEuclideanDist ψ φ ≤ pureTraceDist ψ φ := by
  rw [projEuclideanDist_eq_sqrt hψ hφ, pureTraceDist_def, pureFidelity_def]
  have hr0 : 0 ≤ ‖⟪ψ, φ⟫_ℂ‖ := norm_nonneg _
  have hr1 : ‖⟪ψ, φ⟫_ℂ‖ ≤ 1 := by
    calc
      ‖⟪ψ, φ⟫_ℂ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ.norm_eq_one, hφ.norm_eq_one, mul_one]
  rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- Upper bound (, `PRL_appendix.tex:88`):
`pureTraceDist ψ φ ≤ projEuclideanDist ψ φ`. -/
theorem pureTraceDist_le_projEuclideanDist
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureTraceDist ψ φ ≤ projEuclideanDist ψ φ := by
  rw [projEuclideanDist_eq_sqrt hψ hφ, pureTraceDist_def, pureFidelity_def]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg (1 - ‖⟪ψ, φ⟫_ℂ‖)]

/-- Bures distance `D_B(ψ, φ) = √(2 - 2 |⟨ψ | φ⟩|)` between quantum state vectors
(`PRL_appendix.tex:88`). -/
noncomputable def pureBuresDist (ψ φ : EuclideanSpace ℂ (Fin d)) : ℝ :=
  Real.sqrt (2 - 2 * ‖⟪ψ, φ⟫_ℂ‖)

theorem pureBuresDist_def (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureBuresDist ψ φ = Real.sqrt (2 - 2 * ‖⟪ψ, φ⟫_ℂ‖) :=
  rfl

theorem pureBuresDist_eq_projEuclideanDist {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureBuresDist ψ φ = projEuclideanDist ψ φ :=
  (projEuclideanDist_eq_sqrt hψ hφ).symm

/-- Lower bound (, `PRL_appendix.tex:89-92`):
`(1 / √2) * D_B(ψ, φ) ≤ D_tr(ψ, φ)`. -/
theorem one_div_sqrt_two_mul_pureBuresDist_le_pureTraceDist
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    (1 / Real.sqrt 2) * pureBuresDist ψ φ ≤ pureTraceDist ψ φ := by
  rw [pureBuresDist_eq_projEuclideanDist hψ hφ]
  exact one_div_sqrt_two_mul_projEuclideanDist_le_pureTraceDist hψ hφ

/-- Upper bound (, `PRL_appendix.tex:89-92`):
`D_tr(ψ, φ) ≤ D_B(ψ, φ)`. -/
theorem pureTraceDist_le_pureBuresDist
    {ψ φ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureTraceDist ψ φ ≤ pureBuresDist ψ φ := by
  rw [pureBuresDist_eq_projEuclideanDist hψ hφ]
  exact pureTraceDist_le_projEuclideanDist hψ hφ

/-- The pure-state trace distance satisfies the triangle inequality on pure quantum state
vectors. -/
theorem pureTraceDist_triangle {ψ φ χ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) (hχ : IsPureStateVec χ) :
    pureTraceDist ψ χ ≤ pureTraceDist ψ φ + pureTraceDist φ χ := by
  let u : EuclideanSpace ℂ (Fin d) := ψ - ⟪φ, ψ⟫_ℂ • φ
  let v : EuclideanSpace ℂ (Fin d) := χ - ⟪φ, χ⟫_ℂ • φ
  have hφu : ⟪φ, u⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hφ.inner_self, mul_one, sub_self]
  have hφv : ⟪φ, v⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hφ.inner_self, mul_one, sub_self]
  have hu_sq : ‖u‖ ^ 2 = pureTraceDist ψ φ ^ 2 := by
    rw [sq_pureTraceDist hψ hφ, pureFidelity_comm, pureFidelity_def]
    have hu_inner : ⟪u, u⟫_ℂ = 1 - (‖⟪φ, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
      calc
        ⟪u, u⟫_ℂ = ⟪ψ, u⟫_ℂ - star ⟪φ, ψ⟫_ℂ * ⟪φ, u⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left, ← RCLike.star_def]
        _ = ⟪ψ, ψ⟫_ℂ - ⟪φ, ψ⟫_ℂ * ⟪ψ, φ⟫_ℂ := by
          rw [hφu, mul_zero, sub_zero, inner_sub_right, inner_smul_right]
        _ = 1 - (‖⟪φ, ψ⟫_ℂ‖ ^ 2 : ℂ) := by
          rw [hψ.inner_self, ← inner_conj_symm ψ φ, Complex.mul_conj']
    have hre := congrArg RCLike.re hu_inner
    rw [inner_self_eq_norm_sq] at hre
    simpa [← Complex.ofReal_pow] using hre
  have hv_sq : ‖v‖ ^ 2 = pureTraceDist φ χ ^ 2 := by
    rw [sq_pureTraceDist hφ hχ, pureFidelity_def]
    have hv_inner : ⟪v, v⟫_ℂ = 1 - (‖⟪φ, χ⟫_ℂ‖ ^ 2 : ℂ) := by
      calc
        ⟪v, v⟫_ℂ = ⟪χ, v⟫_ℂ - star ⟪φ, χ⟫_ℂ * ⟪φ, v⟫_ℂ := by
          rw [inner_sub_left, inner_smul_left, ← RCLike.star_def]
        _ = ⟪χ, χ⟫_ℂ - ⟪φ, χ⟫_ℂ * ⟪χ, φ⟫_ℂ := by
          rw [hφv, mul_zero, sub_zero, inner_sub_right, inner_smul_right]
        _ = 1 - (‖⟪φ, χ⟫_ℂ‖ ^ 2 : ℂ) := by
          rw [hχ.inner_self, ← inner_conj_symm χ φ, Complex.mul_conj']
    have hre := congrArg RCLike.re hv_inner
    rw [inner_self_eq_norm_sq] at hre
    simpa [← Complex.ofReal_pow] using hre
  have hu_norm : ‖u‖ = pureTraceDist ψ φ := by
    nlinarith [norm_nonneg u, pureTraceDist_nonneg ψ φ]
  have hv_norm : ‖v‖ = pureTraceDist φ χ := by
    nlinarith [norm_nonneg v, pureTraceDist_nonneg φ χ]
  have hdecomp : ⟪ψ, χ⟫_ℂ = star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ + ⟪u, v⟫_ℂ := by
    have hψ_eq : ψ = ⟪φ, ψ⟫_ℂ • φ + u := by simp [u]
    have hχ_eq : χ = ⟪φ, χ⟫_ℂ • φ + v := by simp [v]
    have huφ : ⟪u, φ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hφu, map_zero]
    calc
      ⟪ψ, χ⟫_ℂ = ⟪⟪φ, ψ⟫_ℂ • φ + u, ⟪φ, χ⟫_ℂ • φ + v⟫_ℂ := by
         rw [← hψ_eq, ← hχ_eq]
      _ = star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ + ⟪u, v⟫_ℂ := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, hφ.inner_self, hφv, huφ, ← RCLike.star_def]
        ring
  let c₁ : ℝ := ‖⟪ψ, φ⟫_ℂ‖
  let c₂ : ℝ := ‖⟪φ, χ⟫_ℂ‖
  let c₃ : ℝ := ‖⟪ψ, χ⟫_ℂ‖
  let s₁ : ℝ := pureTraceDist ψ φ
  let s₂ : ℝ := pureTraceDist φ χ
  let s₃ : ℝ := pureTraceDist ψ χ
  have hc₁_sq : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    simp [c₁, s₁, sq_pureTraceDist hψ hφ, pureFidelity_def]
  have hc₂_sq : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    simp [c₂, s₂, sq_pureTraceDist hφ hχ, pureFidelity_def]
  have hc₃_sq : c₃ ^ 2 + s₃ ^ 2 = 1 := by
    simp [c₃, s₃, sq_pureTraceDist hψ hχ, pureFidelity_def]
  have hc₃_ge : c₁ * c₂ - s₁ * s₂ ≤ c₃ := by
    have h1 : ‖star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ‖ = c₁ * c₂ := by
      rw [norm_mul, norm_star, norm_inner_symm]
    have h2 : ‖⟪u, v⟫_ℂ‖ ≤ s₁ * s₂ := by
      dsimp only [s₁, s₂]
      rw [← hu_norm, ← hv_norm]
      exact norm_inner_le_norm u v
    have h3 : ‖star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ‖ - ‖⟪u, v⟫_ℂ‖ ≤ c₃ := by
      have hsub : star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ = ⟪ψ, χ⟫_ℂ - ⟪u, v⟫_ℂ := by
        linear_combination -hdecomp
      calc
        ‖star ⟪φ, ψ⟫_ℂ * ⟪φ, χ⟫_ℂ‖ - ‖⟪u, v⟫_ℂ‖
          = ‖⟪ψ, χ⟫_ℂ - ⟪u, v⟫_ℂ‖ - ‖⟪u, v⟫_ℂ‖ := by rw [← hsub]
        _ ≤ ‖⟪ψ, χ⟫_ℂ‖ := sub_le_iff_le_add.mpr (norm_sub_le ⟪ψ, χ⟫_ℂ ⟪u, v⟫_ℂ)
    linarith
  have hc₁_le : c₁ ≤ 1 := by nlinarith [sq_nonneg s₁]
  have hc₂_le : c₂ ≤ 1 := by nlinarith [sq_nonneg s₂]
  have hs₁_nn : 0 ≤ s₁ := pureTraceDist_nonneg ψ φ
  have hs₂_nn : 0 ≤ s₂ := pureTraceDist_nonneg φ χ
  have hs₃_nn : 0 ≤ s₃ := pureTraceDist_nonneg ψ χ
  have hs_sq_le : s₃ ^ 2 ≤ (s₁ + s₂) ^ 2 := by
    by_cases hcase : 0 ≤ c₁ * c₂ - s₁ * s₂
    · have hsq : (c₁ * c₂ - s₁ * s₂) ^ 2 ≤ c₃ ^ 2 := by nlinarith
      have hid : 1 - (c₁ * c₂ - s₁ * s₂) ^ 2 = (c₁ * s₂ + s₁ * c₂) ^ 2 := by
        calc
          1 - (c₁ * c₂ - s₁ * s₂) ^ 2
            = (c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) - (c₁ * c₂ - s₁ * s₂) ^ 2 := by
              rw [hc₁_sq, hc₂_sq, mul_one]
          _ = (c₁ * s₂ + s₁ * c₂) ^ 2 := by ring
      have hsum_le : c₁ * s₂ + s₁ * c₂ ≤ s₁ + s₂ := by nlinarith
      have hsum_nn : 0 ≤ c₁ * s₂ + s₁ * c₂ := by
        have : 0 ≤ c₁ := norm_nonneg _
        have : 0 ≤ c₂ := norm_nonneg _
        positivity
      nlinarith
    · have hc12_nn : 0 ≤ c₁ * c₂ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hlt : c₁ * c₂ ≤ s₁ * s₂ := by linarith
      have hprod : (c₁ * c₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
        nlinarith [mul_le_mul hlt hlt hc12_nn (by linarith)]
      have hexpand : 1 - s₁ ^ 2 - s₂ ^ 2 = (c₁ * c₂) ^ 2 - (s₁ * s₂) ^ 2 := by
        calc
          1 - s₁ ^ 2 - s₂ ^ 2 = (1 - s₁ ^ 2) * (1 - s₂ ^ 2) - (s₁ * s₂) ^ 2 := by ring
          _ = c₁ ^ 2 * c₂ ^ 2 - (s₁ * s₂) ^ 2 := by
            have h1' : 1 - s₁ ^ 2 = c₁ ^ 2 := by linarith
            have h2' : 1 - s₂ ^ 2 = c₂ ^ 2 := by linarith
            rw [h1', h2']
          _ = (c₁ * c₂) ^ 2 - (s₁ * s₂) ^ 2 := by ring
      nlinarith [sq_nonneg c₃]
  nlinarith

/-- The space of pure quantum state vectors in `EuclideanSpace ℂ (Fin d)`, equipped with the
pure-state trace distance. -/
def PureState (d : ℕ) : Type :=
  { ψ : EuclideanSpace ℂ (Fin d) // IsPureStateVec ψ }

/-- Pseudo-metric space structure on `PureState d` induced by the pure-state trace distance
`pureTraceDist`. -/
noncomputable instance instPseudoMetricSpacePureState (d : ℕ) :
    PseudoMetricSpace (PureState d) where
  dist ψ φ := pureTraceDist ψ.1 φ.1
  dist_self ψ := pureTraceDist_self ψ.2
  dist_comm ψ φ := pureTraceDist_comm ψ.1 φ.1
  dist_triangle ψ φ χ := pureTraceDist_triangle ψ.2 φ.2 χ.2

@[simp, grind =]
theorem PureState.dist_eq (ψ φ : PureState d) :
    dist ψ φ = pureTraceDist ψ.1 φ.1 :=
  rfl

/-- The trace distance between pure states is bounded above by the Euclidean distance between
their state vector representatives. -/
theorem PureState.dist_le_norm_sub (ψ φ : PureState d) :
    dist ψ φ ≤ ‖ψ.1 - φ.1‖ := by
  calc
    dist ψ φ = pureTraceDist ψ.1 φ.1 := rfl
    _ ≤ projEuclideanDist ψ.1 φ.1 := pureTraceDist_le_projEuclideanDist ψ.2 φ.2
    _ ≤ ‖ψ.1 - Complex.exp (Complex.I * (0 : ℂ)) • φ.1‖ := projEuclideanDist_le ψ.1 φ.1 0
    _ = ‖ψ.1 - φ.1‖ := by simp

end Distances

/-! ### 3. Schrödinger Evolution, Diagonal Hamiltonians, Expectations, and Moments -/

section EvolutionAndMoments

variable {d : ℕ}

/-- The diagonal Hamiltonian matrix `diag(λ₁, …, λ_d)` with real eigenvalues `lam : Fin d → ℝ`. -/
def diagonalHamiltonian (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun k ↦ (lam k : ℂ)

theorem diagonalHamiltonian_def (lam : Fin d → ℝ) :
    diagonalHamiltonian lam = Matrix.diagonal fun k ↦ (lam k : ℂ) :=
  rfl

/-- A diagonal Hamiltonian with real eigenvalues is Hermitian. -/
@[simp]
theorem isHermitian_diagonalHamiltonian (lam : Fin d → ℝ) :
    (diagonalHamiltonian lam).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [diagonalHamiltonian]
  · simp [diagonalHamiltonian, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- Schrödinger time evolution in the Hamiltonian eigenbasis (`PRL_main.tex:262`):
`|ψ_t⟩ = ∑_k a_k e^{-i λ_k t} |k⟩`. -/
noncomputable def eigenEvolveVec (lam : Fin d → ℝ) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ψ₀ k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))

theorem eigenEvolveVec_def (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    eigenEvolveVec lam t ψ₀ =
      WithLp.toLp 2 fun k ↦ ψ₀ k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) :=
  rfl

@[simp, grind =]
theorem eigenEvolveVec_apply (lam : Fin d → ℝ) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (k : Fin d) :
    eigenEvolveVec lam t ψ₀ k = ψ₀ k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) :=
  rfl

private lemma norm_exp_neg_I_mul_lam_mul_t (lam : Fin d → ℝ) (t : ℝ) (k : Fin d) :
    ‖Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))‖ = 1 := by
  have h : -Complex.I * (lam k : ℂ) * (t : ℂ) = ((-lam k * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_neg_I_mul_lam_mul_t (lam : Fin d → ℝ) (t : ℝ) (k : Fin d) :
    star (Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp

@[simp]
theorem eigenEvolveVec_zero (lam : Fin d → ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    eigenEvolveVec lam 0 ψ₀ = ψ₀ := by
  ext k
  simp [eigenEvolveVec_apply]

theorem eigenEvolveVec_add (lam : Fin d → ℝ) (s t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    eigenEvolveVec lam (s + t) ψ₀ = eigenEvolveVec lam s (eigenEvolveVec lam t ψ₀) := by
  ext k
  simp only [eigenEvolveVec_apply, Complex.ofReal_add, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

@[simp]
theorem inner_eigenEvolveVec_left_right (lam : Fin d → ℝ) (t : ℝ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪eigenEvolveVec lam t ψ, eigenEvolveVec lam t φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, eigenEvolveVec_apply, RCLike.inner_apply, map_mul,
    ← RCLike.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_exp_neg_I_mul_lam_mul_t]
  have hexp : Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    suffices -Complex.I * (lam k : ℂ) * (t : ℂ) + Complex.I * (lam k : ℂ) * (t : ℂ) = 0 by
      rw [this, Complex.exp_zero]
    ring
  calc
    φ k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) *
        (star (ψ k) * Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ)))
      = (φ k * star (ψ k)) * (Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (lam k : ℂ) * (t : ℂ))) := by ring
    _ = φ k * star (ψ k) := by rw [hexp, mul_one]

@[simp]
theorem norm_eigenEvolveVec (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    ‖eigenEvolveVec lam t ψ₀‖ = ‖ψ₀‖ := by
  rw [ norm_eq_sqrt_re_inner (𝕜 := ℂ) (eigenEvolveVec lam t ψ₀),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ₀, inner_eigenEvolveVec_left_right]

theorem isPureStateVec_eigenEvolveVec {lam : Fin d → ℝ} {t : ℝ}
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) :
    IsPureStateVec (eigenEvolveVec lam t ψ₀) := by
  simpa [isPureStateVec_iff] using hψ.norm_eq_one

@[simp]
theorem pureFidelity_eigenEvolveVec (lam : Fin d → ℝ) (t : ℝ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity (eigenEvolveVec lam t ψ) (eigenEvolveVec lam t φ) = pureFidelity ψ φ := by
  simp [pureFidelity_def]

@[simp]
theorem pureTraceDist_eigenEvolveVec (lam : Fin d → ℝ) (t : ℝ)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist (eigenEvolveVec lam t ψ) (eigenEvolveVec lam t φ) = pureTraceDist ψ φ := by
  simp [pureTraceDist_def]

/-- Inner product `⟨ψ₀ | ψ_t⟩ = ∑_k ‖ψ₀ k‖² e^{-i λ_k t}` between the initial state vector and
its time-evolved state vector in the Hamiltonian eigenbasis. -/
theorem inner_eigenEvolveVec (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    ⟪ψ₀, eigenEvolveVec lam t ψ₀⟫_ℂ =
      ∑ k : Fin d, (‖ψ₀ k‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
  simp only [PiLp.inner_apply, eigenEvolveVec_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc
    ψ₀ k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) * star (ψ₀ k)
      = (ψ₀ k * star (ψ₀ k)) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by ring
    _ = (‖ψ₀ k‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
      rw [RCLike.star_def, Complex.mul_conj']

/-- Squared pure-state trace distance from the initial state `ψ₀` to `eigenEvolveVec lam t ψ₀` in
terms of the characteristic trigonometric sum `∑_k ‖ψ₀ k‖² e^{-i λ_k t}`. -/
theorem pureTraceDist_sq_eigenEvolveVec {lam : Fin d → ℝ} {ψ₀ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ₀) (t : ℝ) :
    pureTraceDist ψ₀ (eigenEvolveVec lam t ψ₀) ^ 2 =
      1 - ‖∑ k : Fin d, (‖ψ₀ k‖ ^ 2 : ℂ) *
        Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))‖ ^ 2 := by
  rw [sq_pureTraceDist hψ (isPureStateVec_eigenEvolveVec hψ), pureFidelity_def,
    inner_eigenEvolveVec]

/-- Eigenbasis Schrödinger evolution `t ↦ eigenEvolveVec lam t ψ₀` is continuous in the Euclidean
topology. -/
theorem continuous_eigenEvolveVec (lam : Fin d → ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    Continuous fun t ↦ eigenEvolveVec lam t ψ₀ := by
  unfold eigenEvolveVec
  fun_prop

/-- Eigenbasis Schrödinger time evolution on `PureState d`. -/
noncomputable def eigenEvolvePureState (lam : Fin d → ℝ) (t : ℝ) (ψ : PureState d) :
    PureState d :=
  ⟨eigenEvolveVec lam t ψ.1, isPureStateVec_eigenEvolveVec ψ.2⟩

@[simp, grind =]
theorem eigenEvolvePureState_coe (lam : Fin d → ℝ) (t : ℝ) (ψ : PureState d) :
    (eigenEvolvePureState lam t ψ).1 = eigenEvolveVec lam t ψ.1 :=
  rfl

/-- Eigenbasis Schrödinger time evolution `t ↦ eigenEvolvePureState lam t ψ` is continuous with
respect to the pure-state trace distance metric on `PureState d`. -/
theorem continuous_eigenEvolvePureState (lam : Fin d → ℝ) (ψ : PureState d) :
    Continuous fun t ↦ eigenEvolvePureState lam t ψ := by
  rw [Metric.continuous_iff]
  intro t ε hε
  rcases Metric.continuous_iff.mp (continuous_eigenEvolveVec lam ψ.1) t ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hlt : ‖eigenEvolveVec lam s ψ.1 - eigenEvolveVec lam t ψ.1‖ < ε := by
    simpa [dist_eq_norm] using hball s hs
  exact (PureState.dist_le_norm_sub _ _).trans_lt hlt

/-! #### General Hermitian Hamiltonian Evolution via Spectral Decomposition -/

/-- Unitary change of basis `U*` mapping a state vector `ψ` into the eigenbasis of a Hermitian
Hamiltonian `H`. -/
noncomputable def toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)).toEuclideanLin ψ

/-- Unitary change of basis `U` mapping an eigenbasis coordinate vector back to the computational
basis for a Hermitian Hamiltonian `H`. -/
noncomputable def fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ψ

@[simp]
theorem toEigenbasis_fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    toEigenbasis H hH (fromEigenbasis H hH ψ) = ψ := by
  rw [toEigenbasis, fromEigenbasis, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Unitary.coe_star_mul_self, Matrix.toLpLin_one, LinearMap.id_apply]

@[simp]
theorem fromEigenbasis_toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    fromEigenbasis H hH (toEigenbasis H hH ψ) = ψ := by
  rw [toEigenbasis, fromEigenbasis, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2, Matrix.toLpLin_one, LinearMap.id_apply]

@[simp]
theorem inner_toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪toEigenbasis H hH ψ, toEigenbasis H hH φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hadj : LinearMap.adjoint (star U).toEuclideanLin = U.toEuclideanLin := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (star U)).symm
  calc
    ⟪(star U).toEuclideanLin ψ, (star U).toEuclideanLin φ⟫_ℂ
      = ⟪ψ, (LinearMap.adjoint (star U).toEuclideanLin) ((star U).toEuclideanLin φ)⟫_ℂ := by
        rw [LinearMap.adjoint_inner_right]
    _ = ⟪ψ, fromEigenbasis H hH (toEigenbasis H hH φ)⟫_ℂ := by
        rw [hadj]
        rfl
    _ = ⟪ψ, φ⟫_ℂ := by rw [fromEigenbasis_toEigenbasis]

@[simp]
theorem inner_fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪fromEigenbasis H hH ψ, fromEigenbasis H hH φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [← inner_toEigenbasis H hH (fromEigenbasis H hH ψ) (fromEigenbasis H hH φ),
    toEigenbasis_fromEigenbasis, toEigenbasis_fromEigenbasis]

@[simp]
theorem norm_toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖toEigenbasis H hH ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (toEigenbasis H hH ψ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, inner_toEigenbasis]

@[simp]
theorem norm_fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    ‖fromEigenbasis H hH ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (fromEigenbasis H hH ψ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, inner_fromEigenbasis]

theorem isPureStateVec_toEigenbasis {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    IsPureStateVec (toEigenbasis H hH ψ) := by
  simpa [isPureStateVec_iff] using hψ.norm_eq_one

theorem isPureStateVec_fromEigenbasis {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ) :
    IsPureStateVec (fromEigenbasis H hH ψ) := by
  simpa [isPureStateVec_iff] using hψ.norm_eq_one

@[simp]
theorem pureFidelity_toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity (toEigenbasis H hH ψ) (toEigenbasis H hH φ) = pureFidelity ψ φ := by
  simp [pureFidelity_def]

@[simp]
theorem pureFidelity_fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureFidelity (fromEigenbasis H hH ψ) (fromEigenbasis H hH φ) = pureFidelity ψ φ := by
  simp [pureFidelity_def]

@[simp]
theorem pureTraceDist_toEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist (toEigenbasis H hH ψ) (toEigenbasis H hH φ) = pureTraceDist ψ φ := by
  simp [pureTraceDist_def]

@[simp]
theorem pureTraceDist_fromEigenbasis (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist (fromEigenbasis H hH ψ) (fromEigenbasis H hH φ) = pureTraceDist ψ φ := by
  simp [pureTraceDist_def]

/-- By the spectral theorem for Hermitian matrices (`Matrix.IsHermitian.spectral_theorem`),
transforming `H ψ` to the eigenbasis of `H` coincides with applying the diagonal Hamiltonian of
eigenvalues of `H` to `toEigenbasis H hH ψ`. -/
theorem toEigenbasis_toEuclideanLin (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ (Fin d)) :
    toEigenbasis H hH (H.toEuclideanLin ψ) =
      (diagonalHamiltonian hH.eigenvalues).toEuclideanLin (toEigenbasis H hH ψ) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  have hspec : H = U * diagonalHamiltonian hH.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, diagonalHamiltonian, Function.comp_def] using
      hH.spectral_theorem
  have hmul : star U * H = diagonalHamiltonian hH.eigenvalues * star U := by
    calc
      star U * H = star U * (U * diagonalHamiltonian hH.eigenvalues * star U) :=
        congrArg (star U * ·) hspec
      _ = (star U * U) * diagonalHamiltonian hH.eigenvalues * star U := by
        simp only [mul_assoc]
      _ = diagonalHamiltonian hH.eigenvalues * star U := by
        rw [Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2, one_mul]
  simp only [toEigenbasis, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  change ((star U * H).toEuclideanLin) ψ =
    ((diagonalHamiltonian hH.eigenvalues * star U).toEuclideanLin) ψ
  rw [hmul]

/-- Schrödinger time evolution `|ψ_t⟩ = e^{-iHt} |ψ₀⟩` under a general Hermitian Hamiltonian `H`
via spectral diagonalization (`PRL_main.tex:262`). -/
noncomputable def evolveVec (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  fromEigenbasis H hH (eigenEvolveVec hH.eigenvalues t (toEigenbasis H hH ψ₀))

@[simp]
theorem toEigenbasis_evolveVec (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    toEigenbasis H hH (evolveVec H hH t ψ₀) =
      eigenEvolveVec hH.eigenvalues t (toEigenbasis H hH ψ₀) := by
  simp [evolveVec]

@[simp]
theorem evolveVec_zero (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    evolveVec H hH 0 ψ₀ = ψ₀ := by
  simp [evolveVec]

theorem evolveVec_add (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (s t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    evolveVec H hH (s + t) ψ₀ = evolveVec H hH s (evolveVec H hH t ψ₀) := by
  simp [evolveVec, eigenEvolveVec_add]

@[simp]
theorem inner_evolveVec_left_right (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    ⟪evolveVec H hH t ψ, evolveVec H hH t φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp [evolveVec]

@[simp]
theorem norm_evolveVec (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    ‖evolveVec H hH t ψ₀‖ = ‖ψ₀‖ := by
  simp [evolveVec]

theorem isPureStateVec_evolveVec {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {t : ℝ} {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) :
    IsPureStateVec (evolveVec H hH t ψ₀) := by
  simpa [isPureStateVec_iff] using hψ.norm_eq_one

@[simp]
theorem pureTraceDist_evolveVec (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist (evolveVec H hH t ψ) (evolveVec H hH t φ) = pureTraceDist ψ φ := by
  simp [evolveVec]

theorem pureTraceDist_evolveVec_eq_eigenEvolveVec (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (t : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    pureTraceDist ψ₀ (evolveVec H hH t ψ₀) =
      pureTraceDist (toEigenbasis H hH ψ₀)
        (eigenEvolveVec hH.eigenvalues t (toEigenbasis H hH ψ₀)) := by
  rw [← pureTraceDist_toEigenbasis H hH ψ₀ (evolveVec H hH t ψ₀), toEigenbasis_evolveVec]

/-- Schrödinger time evolution on `PureState d` under a general Hermitian Hamiltonian `H`. -/
noncomputable def evolvePureState (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ₀ : PureState d) : PureState d :=
  ⟨evolveVec H hH t ψ₀.1, isPureStateVec_evolveVec hH ψ₀.2⟩

@[simp, grind =]
theorem evolvePureState_coe (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (t : ℝ) (ψ₀ : PureState d) :
    (evolvePureState H hH t ψ₀).1 = evolveVec H hH t ψ₀.1 :=
  rfl

theorem continuous_evolveVec (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    Continuous fun t ↦ evolveVec H hH t ψ₀ := by
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  exact U.toEuclideanLin.continuous_of_finiteDimensional.comp
    (continuous_eigenEvolveVec hH.eigenvalues (toEigenbasis H hH ψ₀))

theorem continuous_evolvePureState (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) :
    Continuous fun t ↦ evolvePureState H hH t ψ₀ := by
  rw [Metric.continuous_iff]
  intro t ε hε
  rcases Metric.continuous_iff.mp (continuous_evolveVec H hH ψ₀.1) t ε hε with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hlt : ‖evolveVec H hH s ψ₀.1 - evolveVec H hH t ψ₀.1‖ < ε := by
    simpa [dist_eq_norm] using hball s hs
  exact (PureState.dist_le_norm_sub _ _).trans_lt hlt

/-! #### Expectation Values and Central Moments of the Hamiltonian -/

/-- The quantum expectation value `⟨A⟩ = Re ⟨ψ₀ | A | ψ₀⟩ = Re Tr(|ψ₀⟩⟨ψ₀| A)` of an operator
`A : Matrix (Fin d) (Fin d) ℂ` in state `ψ₀` (`PRL_main.tex:262`). -/
noncomputable def expectation (ψ₀ : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ).re

theorem expectation_def (ψ₀ : EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    expectation ψ₀ A = (⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ).re :=
  rfl

/-- The expectation value `expectation ψ₀ A` agrees with the real part of the matrix trace
`Tr(|ψ₀⟩⟨ψ₀| A)`. -/
theorem expectation_eq_re_trace (ψ₀ : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    expectation ψ₀ A = ((pureStateMatrix ψ₀ * A).trace).re := by
  rw [expectation_def]
  congr 1
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateMatrix_apply,
    Finset.sum_mul, ← RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The mean-shifted Hamiltonian `ΔH = H - ⟨H⟩ I` (`PRL_main.tex:262`). -/
noncomputable def shiftedHamiltonian (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  H - (expectation ψ₀ H : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem shiftedHamiltonian_def (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) :
    shiftedHamiltonian ψ₀ H = H - (expectation ψ₀ H : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

/-- The Hamiltonian variance `⟨ΔH²⟩ = ⟨(H - ⟨H⟩ I)²⟩` (`\varsecond`, `PRL_main.tex:262`). -/
noncomputable def hamiltonianVariance (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  expectation ψ₀ (shiftedHamiltonian ψ₀ H ^ 2)

theorem hamiltonianVariance_def (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) :
    hamiltonianVariance ψ₀ H = expectation ψ₀ (shiftedHamiltonian ψ₀ H ^ 2) :=
  rfl

/-- The fourth central moment `⟨ΔH⁴⟩ = ⟨(H - ⟨H⟩ I)⁴⟩` (`\varfourth`, `PRL_main.tex:262`). -/
noncomputable def hamiltonianFourthMoment (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  expectation ψ₀ (shiftedHamiltonian ψ₀ H ^ 4)

theorem hamiltonianFourthMoment_def (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) :
    hamiltonianFourthMoment ψ₀ H = expectation ψ₀ (shiftedHamiltonian ψ₀ H ^ 4) :=
  rfl

/-- For a Hermitian matrix `H`, the mean-shifted Hamiltonian `H - ⟨H⟩ I` is Hermitian. -/
theorem isHermitian_shiftedHamiltonian {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    (shiftedHamiltonian ψ₀ H).IsHermitian := by
  rw [Matrix.IsHermitian, shiftedHamiltonian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    hH.eq, Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

/-- For a Hermitian matrix `A`, `expectation ψ₀ (A ^ 2) = ‖A.toEuclideanLin ψ₀‖ ^ 2`. -/
theorem expectation_sq_eq_norm_sq {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    expectation ψ₀ (A ^ 2) = ‖A.toEuclideanLin ψ₀‖ ^ 2 := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  rw [expectation_def, sq, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← hsymm ψ₀ (A.toEuclideanLin ψ₀)]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (A.toEuclideanLin ψ₀)

/-- The Hamiltonian variance equals `‖ΔH |ψ₀⟩‖²`. -/
theorem hamiltonianVariance_eq_norm_sq {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    hamiltonianVariance ψ₀ H = ‖(shiftedHamiltonian ψ₀ H).toEuclideanLin ψ₀‖ ^ 2 :=
  expectation_sq_eq_norm_sq (isHermitian_shiftedHamiltonian hH)

/-- The fourth central moment of a Hermitian Hamiltonian equals `‖ΔH² |ψ₀⟩‖²`. -/
theorem hamiltonianFourthMoment_eq_norm_sq {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    hamiltonianFourthMoment ψ₀ H = ‖((shiftedHamiltonian ψ₀ H) ^ 2).toEuclideanLin ψ₀‖ ^ 2 := by
  have hΔH2 : (shiftedHamiltonian ψ₀ H ^ 2).IsHermitian :=
    (isHermitian_shiftedHamiltonian hH).pow 2
  have h4 : shiftedHamiltonian ψ₀ H ^ 4 = (shiftedHamiltonian ψ₀ H ^ 2) ^ 2 :=
    pow_mul (shiftedHamiltonian ψ₀ H) 2 2
  rw [hamiltonianFourthMoment_def, h4, expectation_sq_eq_norm_sq hΔH2]

theorem hamiltonianVariance_nonneg {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    0 ≤ hamiltonianVariance ψ₀ H := by
  rw [hamiltonianVariance_eq_norm_sq hH]
  exact sq_nonneg _

theorem hamiltonianFourthMoment_nonneg {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    0 ≤ hamiltonianFourthMoment ψ₀ H := by
  rw [hamiltonianFourthMoment_eq_norm_sq hH]
  exact sq_nonneg _

/-- By Cauchy-Schwarz, `⟨ΔH²⟩² ≤ ⟨ΔH⁴⟩` for any Hermitian Hamiltonian `H` and pure state `ψ₀`. -/
theorem sq_hamiltonianVariance_le_hamiltonianFourthMoment {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hψ : IsPureStateVec ψ₀) :
    hamiltonianVariance ψ₀ H ^ 2 ≤ hamiltonianFourthMoment ψ₀ H := by
  have hle : hamiltonianVariance ψ₀ H ≤ ‖(shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀‖ := by
    calc
      hamiltonianVariance ψ₀ H
        = (⟪ψ₀, (shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀⟫_ℂ).re := rfl
      _ ≤ ‖⟪ψ₀, (shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ψ₀‖ * ‖(shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀‖ := norm_inner_le_norm _ _
      _ = ‖(shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀‖ := by
        rw [hψ.norm_eq_one, one_mul]
  rw [hamiltonianFourthMoment_eq_norm_sq hH]
  nlinarith [hamiltonianVariance_nonneg (ψ₀ := ψ₀) hH]

/-- The expectation value of the `m`-th power of a diagonal Hamiltonian `diag(λ₁, …, λ_d)` in
state `ψ₀` equals `∑_k ‖ψ₀ k‖² λ_k^m`. -/
theorem expectation_diagonalHamiltonian_pow (lam : Fin d → ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (m : ℕ) :
    expectation ψ₀ (diagonalHamiltonian lam ^ m) = ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (lam k) ^ m := by
  have hpow : diagonalHamiltonian lam ^ m = Matrix.diagonal (fun k ↦ ((lam k : ℂ) ^ m)) := by
    simp [diagonalHamiltonian, Matrix.diagonal_pow]
  rw [expectation_def, hpow]
  have hinner : ⟪ψ₀, (Matrix.diagonal fun k ↦ (lam k : ℂ) ^ m).toEuclideanLin ψ₀⟫_ℂ =
      ∑ k : Fin d, ((‖ψ₀ k‖ ^ 2 * (lam k) ^ m : ℝ) : ℂ) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (lam k : ℂ) ^ m * ψ₀ k * star (ψ₀ k)
        = (ψ₀ k * star (ψ₀ k)) * (lam k : ℂ) ^ m := by ring
      _ = ((‖ψ₀ k‖ ^ 2 * (lam k) ^ m : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj']
        push_cast
        ring
  rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Transforming `shiftedHamiltonian ψ₀ H` to the eigenbasis of `H` yields the shifted diagonal
Hamiltonian in the eigenbasis state `toEigenbasis H hH ψ₀`. -/
theorem toEigenbasis_shiftedHamiltonian_pow (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (m : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    toEigenbasis H hH ((shiftedHamiltonian ψ₀ H ^ m).toEuclideanLin ψ) =
      (shiftedHamiltonian (toEigenbasis H hH ψ₀)
        (diagonalHamiltonian hH.eigenvalues) ^ m).toEuclideanLin (toEigenbasis H hH ψ) := by
  have hexp : expectation (toEigenbasis H hH ψ₀) (diagonalHamiltonian hH.eigenvalues) =
      expectation ψ₀ H := by
    rw [expectation_def, expectation_def, ← toEigenbasis_toEuclideanLin H hH ψ₀,
      inner_toEigenbasis]
  have hstep : ∀ φ : EuclideanSpace ℂ (Fin d),
      toEigenbasis H hH ((shiftedHamiltonian ψ₀ H).toEuclideanLin φ) =
        (shiftedHamiltonian (toEigenbasis H hH ψ₀)
          (diagonalHamiltonian hH.eigenvalues)).toEuclideanLin (toEigenbasis H hH φ) := by
    intro φ
    have hlin : toEigenbasis H hH
        (H.toEuclideanLin φ - (expectation ψ₀ H : ℂ) • φ) =
        toEigenbasis H hH (H.toEuclideanLin φ) -
          (expectation ψ₀ H : ℂ) • toEigenbasis H hH φ := by
      simp [toEigenbasis]
    simp only [shiftedHamiltonian, hexp, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, hlin,
      toEigenbasis_toEuclideanLin]
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, hstep, ih,
      pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- The Hamiltonian variance `⟨ΔH²⟩` is invariant under unitary transformation to the eigenbasis
of `H`. -/
theorem hamiltonianVariance_eq_eigenbasis {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hψ : IsPureStateVec ψ₀) :
    hamiltonianVariance ψ₀ H =
      hamiltonianVariance (toEigenbasis H hH ψ₀) (diagonalHamiltonian hH.eigenvalues) := by
  have h1 := (isPureStateVec_toEigenbasis hH hψ).norm_eq_one
  rw [hamiltonianVariance_def, hamiltonianVariance_def, expectation_def, expectation_def,
    ← toEigenbasis_shiftedHamiltonian_pow H hH ψ₀ 2 ψ₀, inner_toEigenbasis, ← mul_one
    (⟪ψ₀, (shiftedHamiltonian ψ₀ H ^ 2).toEuclideanLin ψ₀⟫_ℂ).re, ← h1, norm_toEigenbasis,
    hψ.norm_eq_one, mul_one]

/-- The fourth central moment `⟨ΔH⁴⟩` is invariant under unitary transformation to the eigenbasis
of `H`. -/
theorem hamiltonianFourthMoment_eq_eigenbasis {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hψ : IsPureStateVec ψ₀) :
    hamiltonianFourthMoment ψ₀ H =
      hamiltonianFourthMoment (toEigenbasis H hH ψ₀) (diagonalHamiltonian hH.eigenvalues) := by
  have h1 := (isPureStateVec_toEigenbasis hH hψ).norm_eq_one
  rw [hamiltonianFourthMoment_def, hamiltonianFourthMoment_def, expectation_def, expectation_def,
    ← toEigenbasis_shiftedHamiltonian_pow H hH ψ₀ 4 ψ₀, inner_toEigenbasis, ← mul_one
    (⟪ψ₀, (shiftedHamiltonian ψ₀ H ^ 4).toEuclideanLin ψ₀⟫_ℂ).re, ← h1, norm_toEigenbasis,
    hψ.norm_eq_one, mul_one]

end EvolutionAndMoments

/-! ### 4. Schatten-1 Trace Norm Equivalence for Pure States -/

section SchattenTraceNorm

variable {d : ℕ}

private def ketBra (u v : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

private lemma ketBra_mul_ketBra (u v w z : EuclideanSpace ℂ (Fin d)) :
    ketBra u v * ketBra w z = ⟪v, w⟫_ℂ • ketBra u z := by
  ext i j
  simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma pureStateMatrix_sub_cube {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    (pureStateMatrix ψ - pureStateMatrix φ) ^ 3 =
      ((pureTraceDist ψ φ ^ 2 : ℝ) : ℂ) • (pureStateMatrix ψ - pureStateMatrix φ) := by
  let P := ketBra ψ ψ
  let Q := ketBra φ φ
  let c : ℂ := ⟪ψ, φ⟫_ℂ
  have hP : pureStateMatrix ψ = P := rfl
  have hQ : pureStateMatrix φ = Q := rfl
  have hPP : P * P = P := by rw [ketBra_mul_ketBra, hψ.inner_self, one_smul]
  have hQQ : Q * Q = Q := by rw [ketBra_mul_ketBra, hφ.inner_self, one_smul]
  have hPQ : P * Q = c • ketBra ψ φ := ketBra_mul_ketBra ψ ψ φ φ
  have hQP : Q * P = star c • ketBra φ ψ := by
    rw [ketBra_mul_ketBra, ← inner_conj_symm φ ψ, RCLike.star_def]
  have hPKφψ : P * ketBra φ ψ = c • P := ketBra_mul_ketBra ψ ψ φ ψ
  have hQKψφ : Q * ketBra ψ φ = star c • Q := by
    rw [ketBra_mul_ketBra, ← inner_conj_symm φ ψ, RCLike.star_def]
  have hPKψφ : P * ketBra ψ φ = ketBra ψ φ := by
    rw [ketBra_mul_ketBra, hψ.inner_self, one_smul]
  have hQKφψ : Q * ketBra φ ψ = ketBra φ ψ := by
    rw [ketBra_mul_ketBra, hφ.inner_self, one_smul]
  have hs_sq : ((pureTraceDist ψ φ ^ 2 : ℝ) : ℂ) = 1 - c * star c := by
    rw [sq_pureTraceDist hψ hφ, pureFidelity_def, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
  have hsq_mat : (P - Q) * (P - Q) = P + Q - c • ketBra ψ φ - star c • ketBra φ ψ := by
    simp only [sub_mul, mul_sub, hPP, hQQ, hPQ, hQP]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  rw [hP, hQ, pow_three, hsq_mat, hs_sq]
  simp only [sub_mul, mul_sub, mul_add, hPP, hQQ, hPQ, hQP, Matrix.mul_smul, hPKφψ, hQKψφ,
    hPKψφ, hQKφψ, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma trace_hermitian_sq_eq_sum_eigenvalues_sq {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ((A ^ 2).trace).re = ∑ k : Fin d, (hA.eigenvalues k) ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℂ := diagonalHamiltonian hA.eigenvalues
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, diagonalHamiltonian, Function.comp_def] using
      hA.spectral_theorem
  have hA2 : A ^ 2 = U * (D ^ 2) * star U := by
    calc
      A ^ 2 = (U * D * star U) * (U * D * star U) := by rw [sq, hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [mul_assoc]
      _ = U * (D ^ 2) * star U := by
        rw [Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, mul_one, sq]
        simp only [mul_assoc]
  have htr : (A ^ 2).trace = (D ^ 2).trace := by
    rw [hA2, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul]
  rw [htr]
  simp only [D, diagonalHamiltonian, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_apply_eq, Pi.pow_apply, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- For unit pure state vectors `ψ` and `φ`, half the Schatten-1 trace norm
`(1 / 2) * ‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁` equals `pureTraceDist ψ φ = √(1 - |⟨ψ | φ⟩|²)`
(`PRL_main.tex:276, 426`). -/
theorem pureTraceDist_eq_half_traceNorm {ψ φ : EuclideanSpace ℂ (Fin d)}
    (hψ : IsPureStateVec ψ) (hφ : IsPureStateVec φ) :
    pureTraceDist ψ φ =
      (1 / 2 : ℝ) * (pureStateMatrix ψ - pureStateMatrix φ).traceNorm := by
  let M := pureStateMatrix ψ - pureStateMatrix φ
  have hM : M.IsHermitian := (isHermitian_pureStateMatrix ψ).sub (isHermitian_pureStateMatrix φ)
  let s := pureTraceDist ψ φ
  have hs_nn : 0 ≤ s := pureTraceDist_nonneg ψ φ
  have hcube : M ^ 3 = ((s ^ 2 : ℝ) : ℂ) • M := pureStateMatrix_sub_cube hψ hφ
  have heig_cube : ∀ k : Fin d, (hM.eigenvalues k) ^ 3 = s ^ 2 * hM.eigenvalues k := by
    intro k
    let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single k 1
    let v : EuclideanSpace ℂ (Fin d) := fromEigenbasis M hM e
    have hD_apply : ∀ m : ℕ, toEigenbasis M hM ((M ^ m).toEuclideanLin v) =
        ((diagonalHamiltonian hM.eigenvalues) ^ m).toEuclideanLin e := by
      intro m
      induction m with
      | zero => simp [v]
      | succ m ih =>
        rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          toEigenbasis_toEuclideanLin M hM, ih, pow_succ', Matrix.toLpLin_mul_same,
          LinearMap.comp_apply]
    have h1 : toEigenbasis M hM (M.toEuclideanLin v) =
        (diagonalHamiltonian hM.eigenvalues).toEuclideanLin e := by
      simpa using hD_apply 1
    have h3 := congrArg (fun x : EuclideanSpace ℂ (Fin d) ↦ x k) (hD_apply 3)
    have hsmul_lin : (((s ^ 2 : ℝ) : ℂ) • M).toEuclideanLin v =
        ((s ^ 2 : ℝ) : ℂ) • (M.toEuclideanLin v) := by
      ext j; simp [Matrix.toLpLin_apply]
    rw [hcube, hsmul_lin, show toEigenbasis M hM (((s ^ 2 : ℝ) : ℂ) • M.toEuclideanLin v) =
        ((s ^ 2 : ℝ) : ℂ) • toEigenbasis M hM (M.toEuclideanLin v) by simp [toEigenbasis],
      h1] at h3
    simp only [diagonalHamiltonian, Matrix.diagonal_pow, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Pi.pow_apply, e, PiLp.single_apply, ↓reduceIte, mul_one,
      PiLp.smul_apply, smul_eq_mul] at h3
    exact_mod_cast h3.symm
  have habs_mul : ∀ k : Fin d, |hM.eigenvalues k| * s = (hM.eigenvalues k) ^ 2 := by
    intro k
    by_cases hk0 : hM.eigenvalues k = 0
    · simp [hk0]
    · have hsq_eq : (hM.eigenvalues k) ^ 2 = s ^ 2 := by
        apply mul_right_cancel₀ hk0
        linarith [heig_cube k]
      have habs : |hM.eigenvalues k| = s := by
        rw [← Real.sqrt_sq_eq_abs, hsq_eq, Real.sqrt_sq hs_nn]
      rw [habs, hsq_eq]
      ring
  have hsum_sq : ∑ k : Fin d, (hM.eigenvalues k) ^ 2 = 2 * s ^ 2 := by
    rw [← trace_hermitian_sq_eq_sum_eigenvalues_sq hM]
    have hM2 : M ^ 2 = pureStateMatrix ψ * pureStateMatrix ψ -
        pureStateMatrix ψ * pureStateMatrix φ -
        pureStateMatrix φ * pureStateMatrix ψ +
        pureStateMatrix φ * pureStateMatrix φ := by
      dsimp only [M]; rw [sq]; noncomm_ring
    rw [hM2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      trace_pureStateMatrix_mul_pureStateMatrix, trace_pureStateMatrix_mul_pureStateMatrix,
      trace_pureStateMatrix_mul_pureStateMatrix, trace_pureStateMatrix_mul_pureStateMatrix,
      hψ.inner_self, hφ.inner_self, norm_one, Complex.ofReal_one, one_pow, norm_inner_symm φ ψ]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    have hfid : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = 1 - s ^ 2 := by
      dsimp only [s]; rw [sq_pureTraceDist hψ hφ, pureFidelity_def]; ring
    linarith
  have hsum_mul : M.traceNorm * s = 2 * s ^ 2 := by
    rw [hM.traceNorm_eq_sum_abs_eigenvalues, Finset.sum_mul,
      Finset.sum_congr rfl fun k _ ↦ habs_mul k, hsum_sq]
  by_cases hs0 : s = 0
  · have hsum_sq0 : ∑ k : Fin d, (hM.eigenvalues k) ^ 2 = 0 := by rw [hsum_sq, hs0]; ring
    have heig0 : ∀ k : Fin d, hM.eigenvalues k = 0 := by
      intro k
      have hk0 : (hM.eigenvalues k) ^ 2 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (hM.eigenvalues j))
            (Finset.mem_univ k)).trans_eq hsum_sq0)
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hk0
    simp [M, hM.traceNorm_eq_sum_abs_eigenvalues, heig0, s, hs0]
  · have htr_eq : M.traceNorm = 2 * s :=
      mul_right_cancel₀ hs0 (by linarith [hsum_mul])
    change s = (1 / 2 : ℝ) * M.traceNorm
    linarith

end SchattenTraceNorm

end Papers.arxiv_2601_10409
