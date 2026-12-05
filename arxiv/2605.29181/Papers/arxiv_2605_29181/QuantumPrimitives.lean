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

public import Papers.arxiv_2605_29181.QuantumDefs

import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.Shape
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum Vector Encoding, QNPU Primitives, and LCU Block Encodings

Quantum amplitude encoding of real finite element vectors, variational state-preparation scaling
optimality, Quantum Nonlinear Processing Unit (QNPU) Hadamard-ancilla circuit readouts (inner
product, multi-port bitwise-Toffoli diagonal Hadamard product, and cyclic-shift adder), sparse
`Matrix.circulant` bridges, constructive linear-combination-of-unitaries (LCU) exact `(α, a)`
block encodings, complexity bounds, block-encoding post-selection probability scaling, and
pure-state trace error under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.norm_ketBasis`, `inner_ketBasis`, `isNormalizedState_normalizeReg`,
  `norm_normalizeReg`, `norm_smul_normalizeReg`, `norm_ansatzPrepare`, `statePrepCost_sq`,
  `statePrepCost_optimal_scale_le`, `statePrepCost_eq_zero_iff`.
- `Papers.arxiv_2605_29181.hadamardTestState`, `hadamardAncillaProb`,
  `hadamardAncillaProb_sum_eq_one`, `hadamardAncillaProb_sub`, `inner_ansatzPrepare`,
  `diagOp_apply_eq_hadamardReg`, `diagOp_selfAdjoint`, `inner_hadamardReg_eq_diagOp`,
  `multiHadamardReg`, `multiDiagOp`, `multiDiagOp_cons`,
  `inner_hadamardReg_multiHadamardReg_eq_multiDiagOp`, `hadamardAncillaProb_sub_diagQnpu`,
  `cyclicShiftOp_apply`, `cyclicShiftMat_mem_orthogonalGroup`, `cyclicShiftMat_pow_eq_one`,
  `transpose_cyclicShiftMat_toEuclideanLin_apply`, `inner_cyclicShiftOp_eq`.
- `Papers.arxiv_2605_29181.circulantBand2_eq_circulant_transpose`,
  `circulantBand3_eq_circulant_transpose`,
  `embedAncillaZero`, `norm_embedAncillaZero`, `isExactBlockEncoding_exists_orthog_decomp`,
  `isExactBlockEncoding_postselect_prob`, `isExactBlockEncoding_norm_le`,
  `exists_isExactBlockEncoding_lcu`, `inner_circulant_hadamard_eq`.
- `Papers.arxiv_2605_29181.circuitDepth_le_mul_nd`, `totalAlgorithmComplexity_le_quad`,
  `totalAlgorithmComplexity_le_quad_fixed_shots`, `postSelectionSuccessProb`,
  `postSelectionSuccessProb_nonneg`, `postSelectionSuccessProb_le_one`,
  `postSelectionSuccessProb_antitone`, `quantumTraceError_nonneg`, `quantumTraceError_le_one`,
  `quantumTraceError_sq`, `quantumTraceError_eq_zero_iff`.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:quantum_rep}`,
  `\ref{sec:building_blocks}`, `\ref{sec:state_prep}`, `\ref{sec:complexity}`,
  `\ref{sec:examples}`, and `\ref{sec:challenges}` (Figures `\ref{fig:VQA_outline}` and
  `\ref{fig:building_blocks_all}`).

## Formalization notes

- None.
-/

public section

namespace Papers.arxiv_2605_29181

open scoped BigOperators InnerProductSpace Matrix

private theorem toEuclideanLin_ofLp_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {𝕜 : Type*} [RCLike 𝕜] (M : Matrix ι κ 𝕜) (x : EuclideanSpace 𝕜 κ) (i : ι) :
    (M.toEuclideanLin x).ofLp i = ∑ j : κ, M i j * x.ofLp j := by rfl

/-! ### 1. Quantum Amplitude Encoding and State-Preparation Optimality -/

/-- Every computational basis ket `|k⟩` in `RealReg N` has unit Euclidean norm. -/
@[simp] theorem norm_ketBasis (N : ℕ) (k : Fin N) : ‖ketBasis N k‖ = 1 := by
  rw [ketBasis_def, PiLp.norm_single, norm_one]

/-- Computational basis kets in `RealReg N` are orthonormal under the Euclidean inner product. -/
theorem inner_ketBasis (N : ℕ) (j k : Fin N) :
    ⟪ketBasis N j, ketBasis N k⟫_ℝ = if j = k then 1 else 0 := by
  rw [ketBasis_def, EuclideanSpace.inner_single_left, ketBasis_apply]; simp

/-- Normalizing a nonzero real register vector `p` produces a vector of unit Euclidean norm. -/
theorem norm_normalizeReg {N : ℕ} {p : RealReg N} (hp : p ≠ 0) : ‖normalizeReg p‖ = 1 := by
  rw [normalizeReg_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

/-- Normalizing a nonzero real register vector `p` yields a normalized quantum state. -/
theorem isNormalizedState_normalizeReg {N : ℕ} {p : RealReg N} (hp : p ≠ 0) :
    QuantumInformation.IsNormalizedState (normalizeReg p) :=
  (QuantumInformation.isNormalizedState_iff _).mpr (norm_normalizeReg hp)

/-- Every `p : RealReg N` equals its Euclidean norm multiplying `normalizeReg p`. -/
@[simp] theorem norm_smul_normalizeReg {N : ℕ} (p : RealReg N) : ‖p‖ • normalizeReg p = p := by
  by_cases hp : p = 0
  · simp [hp, normalizeReg_def]
  · rw [normalizeReg_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]

/-- The Euclidean norm of `ansatzPrepare V lam0 lam` equals `|lam0|`. -/
@[simp] theorem norm_ansatzPrepare {N m : ℕ} [NeZero N]
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    ‖ansatzPrepare V lam0 lam‖ = |lam0| := by
  rw [ansatzPrepare_def, norm_smul, LinearIsometryEquiv.norm_map, norm_ketBasis, mul_one,
    Real.norm_eq_abs]

/-- Quadratic expansion of `statePrepCost f V lam0 lam ^ 2` in the scaling parameter `lam0`. -/
theorem statePrepCost_sq {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    (statePrepCost f V lam0 lam) ^ 2 =
      ‖f‖ ^ 2 - 2 * lam0 * ⟪f, V lam (ketBasis N 0)⟫_ℝ + lam0 ^ 2 := by
  rw [statePrepCost_apply, ansatzPrepare_def, norm_sub_sq_real, inner_smul_right, norm_smul,
    LinearIsometryEquiv.norm_map, norm_ketBasis, mul_one, Real.norm_eq_abs, sq_abs]; ring

/-- Setting `lam0 = ⟪f, V lam (ketBasis N 0)⟫_ℝ` globally minimizes `statePrepCost f V · lam`. -/
theorem statePrepCost_optimal_scale_le {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    statePrepCost f V ⟪f, V lam (ketBasis N 0)⟫_ℝ lam ≤ statePrepCost f V lam0 lam := by
  have hnn : 0 ≤ statePrepCost f V lam0 lam := by rw [statePrepCost_apply]; exact norm_nonneg _
  have hd : (statePrepCost f V lam0 lam) ^ 2 -
      (statePrepCost f V ⟪f, V lam (ketBasis N 0)⟫_ℝ lam) ^ 2 =
      (lam0 - ⟪f, V lam (ketBasis N 0)⟫_ℝ) ^ 2 := by
    rw [statePrepCost_sq, statePrepCost_sq]; ring
  exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (lam0 - ⟪f, V lam (ketBasis N 0)⟫_ℝ)]) hnn).2

/-- Zero state-preparation residual characterizes `ansatzPrepare V lam0 lam = f`. -/
theorem statePrepCost_eq_zero_iff {N m : ℕ} [NeZero N] (f : RealReg N)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N)) (lam0 : ℝ) (lam : Fin m → ℝ) :
    statePrepCost f V lam0 lam = 0 ↔ ansatzPrepare V lam0 lam = f := by
  rw [statePrepCost_apply, norm_sub_eq_zero_iff, eq_comm]

/-! ### 2. QNPU Hadamard-Test Readout, Inner Product, Diagonal, and Adder Primitives -/

/-- Final joint ancilla-system state `(1/2)(|0⟩ ⊗ (ψ₀ + ψ₁) + |1⟩ ⊗ (ψ₀ - ψ₁))` after applying
the readout Hadamard gate to `(|0⟩ ⊗ ψ₀ + |1⟩ ⊗ ψ₁) / √2`. -/
noncomputable def hadamardTestState {ι : Type*} (ψ₀ ψ₁ : ComplexReg ι) : ComplexReg (Fin 2 × ι) :=
  WithLp.toLp 2 fun p ↦
    if p.1 = 0 then (ψ₀.ofLp p.2 + ψ₁.ofLp p.2) / 2 else (ψ₀.ofLp p.2 - ψ₁.ofLp p.2) / 2
theorem hadamardTestState_def {ι : Type*} (ψ₀ ψ₁ : ComplexReg ι) : hadamardTestState ψ₀ ψ₁ =
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then (ψ₀.ofLp p.2 + ψ₁.ofLp p.2) / 2
      else (ψ₀.ofLp p.2 - ψ₁.ofLp p.2) / 2 := by rfl
@[simp, grind =] theorem hadamardTestState_apply {ι : Type*} (ψ₀ ψ₁ : ComplexReg ι)
    (p : Fin 2 × ι) : (hadamardTestState ψ₀ ψ₁).ofLp p =
      if p.1 = 0 then (ψ₀.ofLp p.2 + ψ₁.ofLp p.2) / 2
      else (ψ₀.ofLp p.2 - ψ₁.ofLp p.2) / 2 := by rfl

/-- Born-rule marginal probability of measuring `b : Fin 2` on the Hadamard ancilla. -/
noncomputable def hadamardAncillaProb {ι : Type*} [Fintype ι] (ψ₀ ψ₁ : ComplexReg ι)
    (b : Fin 2) : ℝ := ∑ i : ι, ‖(hadamardTestState ψ₀ ψ₁).ofLp (b, i)‖ ^ 2
theorem hadamardAncillaProb_def {ι : Type*} [Fintype ι] (ψ₀ ψ₁ : ComplexReg ι) (b : Fin 2) :
    hadamardAncillaProb ψ₀ ψ₁ b = ∑ i : ι, ‖(hadamardTestState ψ₀ ψ₁).ofLp (b, i)‖ ^ 2 := by rfl
@[simp, grind =] theorem hadamardAncillaProb_apply {ι : Type*} [Fintype ι]
    (ψ₀ ψ₁ : ComplexReg ι) (b : Fin 2) : hadamardAncillaProb ψ₀ ψ₁ b =
      ∑ i : ι, ‖if b = 0 then (ψ₀.ofLp i + ψ₁.ofLp i) / 2
        else (ψ₀.ofLp i - ψ₁.ofLp i) / 2‖ ^ 2 := by rfl

private theorem complex_half_add_sq_add_sub_sq (z₀ z₁ : ℂ) :
    ‖(z₀ + z₁) / 2‖ ^ 2 + ‖(z₀ - z₁) / 2‖ ^ 2 = (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat]; ring

private theorem complex_half_add_sq_sub_sub_sq (z₀ z₁ : ℂ) :
    ‖(z₀ + z₁) / 2‖ ^ 2 - ‖(z₀ - z₁) / 2‖ ^ 2 = (starRingEnd ℂ z₀ * z₁).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- For unit branch states `ψ₀` and `ψ₁`, the Hadamard ancilla Born probabilities sum to `1`. -/
theorem hadamardAncillaProb_sum_eq_one {ι : Type*} [Fintype ι] {ψ₀ ψ₁ : ComplexReg ι}
    (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) :
    hadamardAncillaProb ψ₀ ψ₁ 0 + hadamardAncillaProb ψ₀ ψ₁ 1 = 1 := by
  rw [hadamardAncillaProb_apply, hadamardAncillaProb_apply]
  simp only [↓reduceIte, one_ne_zero, ← Finset.sum_add_distrib]
  simp_rw [complex_half_add_sq_add_sub_sq, ← Finset.sum_div, Finset.sum_add_distrib,
    ← EuclideanSpace.norm_sq_eq, h₀, h₁]; norm_num

/-- For unit branch states `ψ₀` and `ψ₁`, `hadamardTestState ψ₀ ψ₁` has unit norm. -/
theorem norm_hadamardTestState {ι : Type*} [Fintype ι] {ψ₀ ψ₁ : ComplexReg ι}
    (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1) : ‖hadamardTestState ψ₀ ψ₁‖ = 1 := by
  have hsq : ‖hadamardTestState ψ₀ ψ₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← hadamardAncillaProb_def, ← hadamardAncillaProb_def]
    exact hadamardAncillaProb_sum_eq_one h₀ h₁
  nlinarith [norm_nonneg (hadamardTestState ψ₀ ψ₁)]

/-- Hadamard-test readout: `hadamardAncillaProb ψ₀ ψ₁ 0 - hadamardAncillaProb ψ₀ ψ₁ 1` equals
`(⟪ψ₀, ψ₁⟫_ℂ).re`. -/
theorem hadamardAncillaProb_sub {ι : Type*} [Fintype ι] (ψ₀ ψ₁ : ComplexReg ι) :
    hadamardAncillaProb ψ₀ ψ₁ 0 - hadamardAncillaProb ψ₀ ψ₁ 1 = (⟪ψ₀, ψ₁⟫_ℂ).re := by
  rw [hadamardAncillaProb_apply, hadamardAncillaProb_apply]
  simp only [↓reduceIte, one_ne_zero, ← Finset.sum_sub_distrib, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complex_half_add_sq_sub_sub_sq]; simp [mul_comm]

/-- QNPU inner-product identity expressing `⟪ansatzPrepare V lamP0 lamP, ansatzPrepare V thetaQ0
thetaQ⟫_ℝ` in terms of `⟨0| V(lamP)⁻¹ V(thetaQ) |0⟩`. -/
theorem inner_ansatzPrepare {N m : ℕ} [NeZero N]
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N))
    (lamP0 thetaQ0 : ℝ) (lamP thetaQ : Fin m → ℝ) :
    ⟪ansatzPrepare V lamP0 lamP, ansatzPrepare V thetaQ0 thetaQ⟫_ℝ =
      lamP0 * thetaQ0 * ⟪ketBasis N 0, (V lamP).symm (V thetaQ (ketBasis N 0))⟫_ℝ := by
  rw [ansatzPrepare_def, ansatzPrepare_def, inner_smul_left, inner_smul_right]
  have hmap : ⟪V lamP (ketBasis N 0), V thetaQ (ketBasis N 0)⟫_ℝ =
      ⟪ketBasis N 0, (V lamP).symm (V thetaQ (ketBasis N 0))⟫_ℝ := by
    simpa using (V lamP).inner_map_map (ketBasis N 0) ((V lamP).symm (V thetaQ (ketBasis N 0)))
  rw [hmap]; simp [mul_assoc]

/-- Coordinatewise action of the diagonal linear operator `diagOp q` on `RealReg N`. -/
@[simp, grind =] theorem diagOp_apply {N : ℕ} (q p : RealReg N) (i : Fin N) :
    (diagOp q p).ofLp i = q.ofLp i * p.ofLp i := by
  rw [diagOp_def, diagMat_def]; simp [Matrix.mulVec_diagonal]

/-- The diagonal operator `diagOp q` acts on `p : RealReg N` as `hadamardReg q p`. -/
theorem diagOp_apply_eq_hadamardReg {N : ℕ} (q p : RealReg N) :
    diagOp q p = hadamardReg q p := by ext i; rw [diagOp_apply, hadamardReg_apply]

/-- For every `q : RealReg N`, `diagOp q` is symmetric under the real Euclidean inner product. -/
theorem diagOp_selfAdjoint {N : ℕ} (q x y : RealReg N) :
    ⟪x, diagOp q y⟫_ℝ = ⟪diagOp q x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagOp_apply]; ring

/-- QNPU diagonal reduction of `⟪p, hadamardReg q p⟫_ℝ` via `normalizeReg p` and
`normalizeReg q`. -/
theorem inner_hadamardReg_eq_diagOp {N : ℕ} {p q : RealReg N} (hp : p ≠ 0) (hq : q ≠ 0) :
    ⟪p, hadamardReg q p⟫_ℝ =
      ‖p‖ ^ 2 * ‖q‖ * ⟪normalizeReg p, diagOp (normalizeReg q) (normalizeReg p)⟫_ℝ := by
  have hp_n : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hq_n : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hadamardReg_apply, diagOp_apply,
    normalizeReg_apply]; field_simp [hp_n, hq_n]

/-- Iterated entrywise (Hadamard) product `⊙_{r=0}^{Nt-1} qs r` of `Nt` real register vectors. -/
def multiHadamardReg {N Nt : ℕ} (qs : Fin Nt → RealReg N) : RealReg N :=
  WithLp.toLp 2 fun i ↦ ∏ r : Fin Nt, (qs r).ofLp i
theorem multiHadamardReg_def {N Nt : ℕ} (qs : Fin Nt → RealReg N) :
    multiHadamardReg qs = WithLp.toLp 2 fun i ↦ ∏ r : Fin Nt, (qs r).ofLp i := by rfl
@[simp, grind =] theorem multiHadamardReg_apply {N Nt : ℕ} (qs : Fin Nt → RealReg N) (i : Fin N) :
    (multiHadamardReg qs).ofLp i = ∏ r : Fin Nt, (qs r).ofLp i := by rfl

/-- Multi-port diagonal QNPU operator `diagOp (multiHadamardReg qs)`. -/
noncomputable def multiDiagOp {N Nt : ℕ} (qs : Fin Nt → RealReg N) :
    RealReg N →ₗ[ℝ] RealReg N := diagOp (multiHadamardReg qs)
theorem multiDiagOp_def {N Nt : ℕ} (qs : Fin Nt → RealReg N) :
    multiDiagOp qs = diagOp (multiHadamardReg qs) := by rfl
@[simp, grind =] theorem multiDiagOp_apply {N Nt : ℕ} (qs : Fin Nt → RealReg N)
    (p : RealReg N) (i : Fin N) :
    (multiDiagOp qs p).ofLp i = (∏ r : Fin Nt, (qs r).ofLp i) * p.ofLp i := by
  rw [multiDiagOp_def, diagOp_apply, multiHadamardReg_apply]

/-- Prepending a port vector `q` to `qs` composes `diagOp q` with `multiDiagOp qs`. -/
theorem multiDiagOp_cons {N Nt : ℕ} (q : RealReg N) (qs : Fin Nt → RealReg N) :
    multiDiagOp (Fin.cons q qs) = diagOp q ∘ₗ multiDiagOp qs := by
  ext p i; simp [Fin.prod_univ_succ, mul_assoc]

/-- Multi-port QNPU diagonal reduction expressing `⟪p, hadamardReg (multiHadamardReg qs) p⟫_ℝ` in
terms of normalized port states and the product of port norms. -/
theorem inner_hadamardReg_multiHadamardReg_eq_multiDiagOp {N Nt : ℕ} {p : RealReg N}
    {qs : Fin Nt → RealReg N} (hp : p ≠ 0) (hqs : ∀ r : Fin Nt, qs r ≠ 0) :
    ⟪p, hadamardReg (multiHadamardReg qs) p⟫_ℝ = ‖p‖ ^ 2 * (∏ r : Fin Nt, ‖qs r‖) *
      ⟪normalizeReg p, multiDiagOp (fun r ↦ normalizeReg (qs r)) (normalizeReg p)⟫_ℝ := by
  have hp_n : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hqs_n : (∏ r : Fin Nt, ‖qs r‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ norm_ne_zero_iff.mpr (hqs r)
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, hadamardReg_apply, multiHadamardReg_apply,
    multiDiagOp_apply, normalizeReg_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  field_simp [hp_n, hqs_n]

/-- Ancilla-`|0⟩` conditioned two-port register state `|pHat⟩ ⊗ |0⟩` in the diagonal QNPU. -/
noncomputable def diagQnpuBranch0 {n : ℕ} (pHat : RealReg (2 ^ n)) :
    ComplexReg (Fin (2 ^ n) × Fin (2 ^ n)) :=
  WithLp.toLp 2 fun ij ↦ if ij.2 = 0 then (pHat.ofLp ij.1 : ℂ) else 0
theorem diagQnpuBranch0_def {n : ℕ} (pHat : RealReg (2 ^ n)) : diagQnpuBranch0 pHat =
    WithLp.toLp 2 fun ij ↦ if ij.2 = 0 then (pHat.ofLp ij.1 : ℂ) else 0 := by rfl
@[simp, grind =] theorem diagQnpuBranch0_apply {n : ℕ} (pHat : RealReg (2 ^ n))
    (ij : Fin (2 ^ n) × Fin (2 ^ n)) :
    (diagQnpuBranch0 pHat).ofLp ij = if ij.2 = 0 then (pHat.ofLp ij.1 : ℂ) else 0 := by rfl

/-- Ancilla-`|1⟩` conditioned two-port register state `CNOT(|pHat⟩ ⊗ |qHat⟩)` after controlled
port-2 preparation and transversal bitwise Toffoli gates. -/
noncomputable def diagQnpuBranch1 {n : ℕ} (pHat qHat : RealReg (2 ^ n)) :
    ComplexReg (Fin (2 ^ n) × Fin (2 ^ n)) :=
  WithLp.toLp 2 fun ij ↦ (pHat.ofLp ij.1 : ℂ) *
    (qHat.ofLp ⟨ij.1.val ^^^ ij.2.val, Nat.xor_lt_two_pow ij.1.isLt ij.2.isLt⟩ : ℂ)
theorem diagQnpuBranch1_def {n : ℕ} (pHat qHat : RealReg (2 ^ n)) :
    diagQnpuBranch1 pHat qHat = WithLp.toLp 2 fun ij ↦ (pHat.ofLp ij.1 : ℂ) *
      (qHat.ofLp ⟨ij.1.val ^^^ ij.2.val, Nat.xor_lt_two_pow ij.1.isLt ij.2.isLt⟩ : ℂ) := by rfl
@[simp, grind =] theorem diagQnpuBranch1_apply {n : ℕ} (pHat qHat : RealReg (2 ^ n))
    (ij : Fin (2 ^ n) × Fin (2 ^ n)) :
    (diagQnpuBranch1 pHat qHat).ofLp ij = (pHat.ofLp ij.1 : ℂ) *
      (qHat.ofLp ⟨ij.1.val ^^^ ij.2.val, Nat.xor_lt_two_pow ij.1.isLt ij.2.isLt⟩ : ℂ) := by rfl

/-- For unit states `pHat` and `qHat`, the diagonal-QNPU ancilla probabilities sum to `1`. -/
theorem hadamardAncillaProb_sum_diagQnpu {n : ℕ} {pHat qHat : RealReg (2 ^ n)}
    (hp : ‖pHat‖ = 1) (hq : ‖qHat‖ = 1) :
    hadamardAncillaProb (diagQnpuBranch0 pHat) (diagQnpuBranch1 pHat qHat) 0 +
      hadamardAncillaProb (diagQnpuBranch0 pHat) (diagQnpuBranch1 pHat qHat) 1 = 1 := by
  have hb0 : ‖diagQnpuBranch0 pHat‖ = 1 := by
    have hsq : ‖diagQnpuBranch0 pHat‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hi : ∀ i, (∑ j, ‖(diagQnpuBranch0 pHat).ofLp (i, j)‖ ^ 2) = ‖pHat.ofLp i‖ ^ 2 :=
        fun i ↦ by
          rw [Fintype.sum_eq_single (0 : Fin (2 ^ n)) fun j hj ↦ by simp [hj]]
          simp [Complex.norm_real]
      simp_rw [hi, ← EuclideanSpace.norm_sq_eq, hp, one_pow]
    nlinarith [norm_nonneg (diagQnpuBranch0 pHat)]
  have hb1 : ‖diagQnpuBranch1 pHat qHat‖ = 1 := by
    have hsq : ‖diagQnpuBranch1 pHat qHat‖ ^ 2 = 1 := by
      let cnot : Fin (2 ^ n) × Fin (2 ^ n) → Fin (2 ^ n) × Fin (2 ^ n) :=
        fun ij ↦ (ij.1, ⟨ij.1.val ^^^ ij.2.val, Nat.xor_lt_two_pow ij.1.isLt ij.2.isLt⟩)
      have hinv : Function.Involutive cnot := fun ⟨i, j⟩ ↦ by
        ext; · rfl
        simp [cnot, ← Nat.xor_assoc]
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (hinv.toPerm _)]
      have he : (∑ ij, ‖(diagQnpuBranch1 pHat qHat).ofLp ((hinv.toPerm _) ij)‖ ^ 2) =
          ∑ ij : Fin (2 ^ n) × Fin (2 ^ n), ‖pHat.ofLp ij.1‖ ^ 2 * ‖qHat.ofLp ij.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        let pij := (hinv.toPerm _) ij
        have h1 : pij.1 = ij.1 := (Prod.ext_iff.mp (hinv ij)).1
        have h2 : (⟨pij.1.val ^^^ pij.2.val,
            Nat.xor_lt_two_pow pij.1.isLt pij.2.isLt⟩ : Fin (2 ^ n)) = ij.2 :=
          (Prod.ext_iff.mp (hinv ij)).2
        rw [show (hinv.toPerm _) ij = pij from rfl, diagQnpuBranch1_apply, h2, h1]
        simp only [norm_mul, mul_pow, Complex.norm_real]
      rw [he, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hp, hq]; norm_num
    nlinarith [norm_nonneg (diagQnpuBranch1 pHat qHat)]
  exact hadamardAncillaProb_sum_eq_one hb0 hb1

/-- Circuit-level diagonal QNPU readout after transversal bitwise Toffoli gates yields
`⟪pHat, diagOp qHat pHat⟫_ℝ`. -/
theorem hadamardAncillaProb_sub_diagQnpu {n : ℕ} (pHat qHat : RealReg (2 ^ n)) :
    hadamardAncillaProb (diagQnpuBranch0 pHat) (diagQnpuBranch1 pHat qHat) 0 -
      hadamardAncillaProb (diagQnpuBranch0 pHat) (diagQnpuBranch1 pHat qHat) 1 =
        ⟪pHat, diagOp qHat pHat⟫_ℝ := by
  rw [hadamardAncillaProb_sub, PiLp.inner_apply, Fintype.sum_prod_type, Complex.re_sum,
    PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum, Fintype.sum_eq_single (0 : Fin (2 ^ n)) fun j hj ↦ by simp [hj]]
  have hxor : (⟨i.val ^^^ (0 : Fin (2 ^ n)).val,
      Nat.xor_lt_two_pow i.isLt (0 : Fin (2 ^ n)).isLt⟩ : Fin (2 ^ n)) = i := by ext; simp
  simp only [diagQnpuBranch0_apply, ↓reduceIte, diagQnpuBranch1_apply, hxor, RCLike.inner_apply,
    Complex.conj_ofReal, diagOp_apply, conj_trivial]; norm_cast; ring

private theorem cyclicShiftIndex_injective (N : ℕ) :
    Function.Injective (cyclicShiftIndex (N := N)) := by
  have hite : ∀ k : Fin N, (cyclicShiftIndex k).val = if k.val + 1 < N then k.val + 1 else 0 :=
    fun k ↦ by
      rw [cyclicShiftIndex_val]; split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show k.val + 1 = N by omega, Nat.mod_self]
  intro i j hij; have hv := congrArg Fin.val hij; rw [hite, hite] at hv
  ext; split_ifs at hv <;> omega

/-- Coordinatewise action of the quantum cyclic-shift adder `cyclicShiftOp N` on `RealReg N`. -/
@[simp, grind =] theorem cyclicShiftOp_apply {N : ℕ} (p : RealReg N) (k : Fin N) :
    (cyclicShiftOp N p).ofLp k = p.ofLp (cyclicShiftIndex k) := by
  rw [cyclicShiftOp_def, toEuclideanLin_ofLp_apply,
    Fintype.sum_eq_single (cyclicShiftIndex k) fun j hj ↦ by simp [hj]]; simp

/-- The cyclic-shift adder matrix `cyclicShiftMat N` is in `Matrix.orthogonalGroup (Fin N) ℝ`. -/
theorem cyclicShiftMat_mem_orthogonalGroup (N : ℕ) :
    cyclicShiftMat N ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicShiftMat_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single (cyclicShiftIndex i) fun j hj ↦ by simp [hj]]
  simp [(cyclicShiftIndex_injective N).eq_iff]

private theorem cyclicShiftMat_pow_apply (N m : ℕ) (i j : Fin N) :
    (cyclicShiftMat N ^ m) i j = if j.val = (i.val + m) % N then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff,
      eq_comm]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k₀ : Fin N := ⟨(i.val + m) % N, Nat.mod_lt _ (Fin.pos i)⟩
    rw [Fintype.sum_eq_single k₀ fun k hk ↦ by
      simp [ih, show k.val ≠ (i.val + m) % N from fun hv ↦ hk (Fin.ext hv)]]
    have hmod : (cyclicShiftIndex k₀).val = (i.val + (m + 1)) % N := by
      rw [cyclicShiftIndex_val, show k₀.val = (i.val + m) % N from rfl, Nat.mod_add_mod,
        add_assoc]
    simp only [ih, show k₀.val = (i.val + m) % N from rfl, ↓reduceIte, one_mul,
      cyclicShiftMat_apply, Fin.ext_iff, hmod]

/-- Raising `cyclicShiftMat N` to the register dimension `N` yields the identity matrix. -/
@[simp] theorem cyclicShiftMat_pow_eq_one (N : ℕ) : cyclicShiftMat N ^ N = 1 := by
  ext i j; simp [cyclicShiftMat_pow_apply, Matrix.one_apply, Nat.mod_eq_of_lt i.isLt,
    Fin.ext_iff, eq_comm]

/-- `(cyclicShiftMat N)ᵀ` acts on `RealReg N` as the modular predecessor shift `(k - 1) mod N`. -/
theorem transpose_cyclicShiftMat_toEuclideanLin_apply {N : ℕ} (p : RealReg N) (k : Fin N) :
    ((cyclicShiftMat N)ᵀ.toEuclideanLin p).ofLp k =
      p.ofLp ⟨(k.val + N - 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos k).ne')⟩ := by
  let j₀ : Fin N := ⟨(k.val + N - 1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos k).ne')⟩
  have hj₀ : cyclicShiftIndex j₀ = k := by
    ext; rw [cyclicShiftIndex_val]; change ((k.val + N - 1) % N + 1) % N = k.val
    by_cases hk0 : k.val = 0
    · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
        show N - 1 + 1 = N by omega, Nat.mod_self]
    · rw [show k.val + N - 1 = (k.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < N), show k.val - 1 + 1 = k.val by omega,
        Nat.mod_eq_of_lt k.isLt]
  rw [toEuclideanLin_ofLp_apply, Fintype.sum_eq_single j₀ fun j hj ↦ by
    simp [Matrix.transpose_apply, show k ≠ cyclicShiftIndex j from fun heq ↦
      hj (cyclicShiftIndex_injective N (hj₀.trans heq)).symm]]
  simp only [Matrix.transpose_apply, cyclicShiftMat_apply, hj₀, ↓reduceIte, one_mul]; rfl

/-- QNPU cyclic-shift reduction expressing `⟪p, cyclicShiftOp N p⟫_ℝ` via `normalizeReg p`. -/
theorem inner_cyclicShiftOp_eq {N : ℕ} {p : RealReg N} (hp : p ≠ 0) :
    ⟪p, cyclicShiftOp N p⟫_ℝ =
      ‖p‖ ^ 2 * ⟪normalizeReg p, cyclicShiftOp N (normalizeReg p)⟫_ℝ := by
  have hp_n : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [normalizeReg_def, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  field_simp [hp_n]

/-! ### 3. Sparse Row-Circulant Bridge and Constructive LCU Block Encodings -/

private theorem fin_sub_val_eq_iff {N : ℕ} (i j : Fin N) {r : ℕ} (hr : r < N) :
    (j - i).val = r ↔ j.val = (i.val + r) % N := by
  let _ : NeZero N := ⟨by omega⟩
  rw [show ((j - i).val = r ↔ j - i = ⟨r, hr⟩) from ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩,
    sub_eq_iff_eq_add']
  exact ⟨fun h ↦ by rw [h, Fin.val_add], fun h ↦ Fin.ext (by rw [Fin.val_add]; exact h)⟩

/-- For `2 ≤ N`, `circulantBand2 N a0 a1` equals `(Matrix.circulant (a0, a1, 0, …, 0))ᵀ`. -/
theorem circulantBand2_eq_circulant_transpose {N : ℕ} (hN : 2 ≤ N) (a0 a1 : ℝ) :
    circulantBand2 N a0 a1 = (Matrix.circulant
      (fun k : Fin N ↦ if k.val = 0 then a0 else if k.val = 1 then a1 else 0))ᵀ := by
  ext i j; rw [circulantBand2_def, Matrix.transpose_apply, Matrix.circulant_apply]
  have h0 : i = j ↔ (j - i).val = 0 := by
    rw [fin_sub_val_eq_iff i j (by omega), add_zero, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff,
      eq_comm]
  have h1 : j = cyclicShiftIndex i ↔ (j - i).val = 1 := by
    rw [fin_sub_val_eq_iff i j (by omega), ← cyclicShiftIndex_val, Fin.ext_iff]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, cyclicShiftMat_apply,
    smul_eq_mul, h0, h1]; split_ifs <;> try omega
  all_goals ring

/-- For `3 ≤ N`, `circulantBand3 N b0 b1 b2` equals `(Matrix.circulant (b0, b1, b2, 0, …, 0))ᵀ`. -/
theorem circulantBand3_eq_circulant_transpose {N : ℕ} (hN : 3 ≤ N) (b0 b1 b2 : ℝ) :
    circulantBand3 N b0 b1 b2 = (Matrix.circulant (fun k : Fin N ↦
      if k.val = 0 then b0 else if k.val = 1 then b1 else if k.val = 2 then b2 else 0))ᵀ := by
  ext i j; rw [circulantBand3_def, Matrix.transpose_apply, Matrix.circulant_apply]
  have h0 : i = j ↔ (j - i).val = 0 := by
    rw [fin_sub_val_eq_iff i j (by omega), add_zero, Nat.mod_eq_of_lt i.isLt, Fin.ext_iff,
      eq_comm]
  have h1 : j = cyclicShiftIndex i ↔ (j - i).val = 1 := by
    rw [fin_sub_val_eq_iff i j (by omega), ← cyclicShiftIndex_val, Fin.ext_iff]
  have h2 : j.val = (i.val + 2) % N ↔ (j - i).val = 2 :=
    (fin_sub_val_eq_iff i j (by omega)).symm
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, cyclicShiftMat_apply,
    cyclicShiftMat_pow_apply, smul_eq_mul, h0, h1, h2]; split_ifs <;> try omega
  all_goals ring

/-- Embedding `|0^a⟩ ⊗ ψ` of `ψ : ComplexReg (Fin N)` into `ComplexReg (Fin (2 ^ a) × Fin N)`. -/
def embedAncillaZero {N : ℕ} (a : ℕ) (ψ : ComplexReg (Fin N)) :
    ComplexReg (Fin (2 ^ a) × Fin N) :=
  WithLp.toLp 2 (QuantumInformation.ancillaLiftVec (0 : Fin (2 ^ a)) ψ.ofLp)
theorem embedAncillaZero_def {N : ℕ} (a : ℕ) (ψ : ComplexReg (Fin N)) :
    embedAncillaZero a ψ =
      WithLp.toLp 2 (QuantumInformation.ancillaLiftVec (0 : Fin (2 ^ a)) ψ.ofLp) := by rfl
@[simp, grind =] theorem embedAncillaZero_apply {N : ℕ} (a : ℕ) (ψ : ComplexReg (Fin N))
    (p : Fin (2 ^ a) × Fin N) :
    (embedAncillaZero a ψ).ofLp p = if p.1 = 0 then ψ.ofLp p.2 else 0 := by rfl

/-- Tensoring a system vector `ψ` with ancilla `|0^a⟩` preserves its Euclidean norm. -/
@[simp] theorem norm_embedAncillaZero {N : ℕ} (a : ℕ) (ψ : ComplexReg (Fin N)) :
    ‖embedAncillaZero a ψ‖ = ‖ψ‖ :=
  QuantumInformation.norm_toLp_ancillaLiftVec (0 : Fin (2 ^ a)) ψ

/-- An exact `(α, a)`-block encoding `U` maps `embedAncillaZero a ψ` on ancilla `|0^a⟩` to
`(A.toEuclideanLin ψ) / α`. -/
theorem isExactBlockEncoding_apply_zero {N a : ℕ} {α : ℝ} {A : Matrix (Fin N) (Fin N) ℂ}
    {U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ}
    (hBE : IsExactBlockEncoding a α A U) (ψ : ComplexReg (Fin N)) (i : Fin N) :
    (U.toEuclideanLin (embedAncillaZero a ψ)).ofLp (⟨0, Nat.two_pow_pos a⟩, i) =
      (A.toEuclideanLin ψ).ofLp i / (α : ℂ) := by
  rcases (isExactBlockEncoding_iff a α A U).mp hBE with ⟨_, _, hblk⟩
  rw [toEuclideanLin_ofLp_apply, toEuclideanLin_ofLp_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single (0 : Fin (2 ^ a)) fun m hm ↦ by simp [hm], Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : U (⟨0, Nat.two_pow_pos a⟩, i) (0, j) = A i j / (α : ℂ) := hblk i j
  simp only [embedAncillaZero_apply, ↓reduceIte, hij, div_mul_eq_mul_div]

/-- Orthogonal postselection decomposition of `U (|0^a⟩ ⊗ ψ)` into `(1 / α) • (|0^a⟩ ⊗ A ψ)`
plus an orthogonal remainder vanishing on ancilla `|0^a⟩`. -/
theorem isExactBlockEncoding_exists_orthog_decomp {N a : ℕ} {α : ℝ}
    {A : Matrix (Fin N) (Fin N) ℂ} {U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ}
    (hBE : IsExactBlockEncoding a α A U) (ψ : ComplexReg (Fin N)) :
    ∃ phiPerp : ComplexReg (Fin (2 ^ a) × Fin N),
      U.toEuclideanLin (embedAncillaZero a ψ) =
        (1 / (α : ℂ)) • embedAncillaZero a (A.toEuclideanLin ψ) + phiPerp ∧
      (∀ i : Fin N, phiPerp.ofLp (⟨0, Nat.two_pow_pos a⟩, i) = 0) ∧
      ⟪embedAncillaZero a (A.toEuclideanLin ψ), phiPerp⟫_ℂ = 0 := by
  let phiPerp := U.toEuclideanLin (embedAncillaZero a ψ) -
    (1 / (α : ℂ)) • embedAncillaZero a (A.toEuclideanLin ψ)
  have hzero : ∀ i : Fin N, phiPerp.ofLp (⟨0, Nat.two_pow_pos a⟩, i) = 0 := fun i ↦ by
    change (U.toEuclideanLin (embedAncillaZero a ψ)).ofLp (⟨0, Nat.two_pow_pos a⟩, i) -
      (1 / (α : ℂ)) * (embedAncillaZero a (A.toEuclideanLin ψ)).ofLp
        (⟨0, Nat.two_pow_pos a⟩, i) = 0
    rw [isExactBlockEncoding_apply_zero hBE ψ i, embedAncillaZero_apply]; simp [div_eq_inv_mul]
  refine ⟨phiPerp, by dsimp [phiPerp]; abel, hzero, ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single (0 : Fin (2 ^ a)) fun m hm ↦ by simp [hm]]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : phiPerp.ofLp (0, i) = 0 := hzero i; rw [hi, embedAncillaZero_apply]; simp

/-- Ancilla-`|0^a⟩` postselection probability of `U (|0^a⟩ ⊗ ψ)` equals
`‖A.toEuclideanLin ψ‖ ^ 2 / α ^ 2`. -/
theorem isExactBlockEncoding_postselect_prob {N a : ℕ} {α : ℝ} {A : Matrix (Fin N) (Fin N) ℂ}
    {U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ}
    (hBE : IsExactBlockEncoding a α A U) (ψ : ComplexReg (Fin N)) :
    (∑ i : Fin N,
        ‖(U.toEuclideanLin (embedAncillaZero a ψ)).ofLp (⟨0, Nat.two_pow_pos a⟩, i)‖ ^ 2) =
      ‖A.toEuclideanLin ψ‖ ^ 2 / α ^ 2 := by
  have hps := QuantumInformation.IsUnitaryBlockEncoding.postSelectProb_eq_div_sq hBE ψ
  rw [QuantumInformation.postSelectProb_apply, EuclideanSpace.norm_sq_eq] at hps
  rw [← hps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [toEuclideanLin_ofLp_apply, toEuclideanLin_ofLp_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single (0 : Fin (2 ^ a)) fun m hm ↦ by simp [hm]]
  simp [embedAncillaZero_apply, QuantumInformation.topLeftBlock_apply]

section
open scoped Matrix.Norms.L2Operator

/-- Any `(α, a)`-block-encoded matrix `A` satisfies `‖A.toEuclideanLin ψ‖ ≤ α * ‖ψ‖`. -/
theorem isExactBlockEncoding_norm_le {N a : ℕ} {α : ℝ} {A : Matrix (Fin N) (Fin N) ℂ}
    {U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ}
    (hBE : IsExactBlockEncoding a α A U) (ψ : ComplexReg (Fin N)) :
    ‖A.toEuclideanLin ψ‖ ≤ α * ‖ψ‖ := by
  have hle : ‖A.toEuclideanLin ψ‖ ≤ ‖A‖ * ‖ψ‖ := by
    rw [Matrix.l2_opNorm_def A]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) ψ
  exact hle.trans (mul_le_mul_of_nonneg_right
    (QuantumInformation.IsUnitaryBlockEncoding.l2_opNorm_le hBE) (norm_nonneg ψ))

end

private def lcuPrepMat (N : ℕ) {a : ℕ} (H : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) :
    Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then H p.1 q.1 else 0
@[simp] private theorem lcuPrepMat_apply (N : ℕ) {a : ℕ}
    (H : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) (p q : Fin (2 ^ a) × Fin N) :
    lcuPrepMat N H p q = if p.2 = q.2 then H p.1 q.1 else 0 := by rfl

private def lcuSelMat {N a : ℕ} (sgn : Fin (2 ^ a) → ℂ)
    (U_m : Fin (2 ^ a) → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then sgn p.1 * U_m p.1 p.2 q.2 else 0
@[simp] private theorem lcuSelMat_apply {N a : ℕ} (sgn : Fin (2 ^ a) → ℂ)
    (U_m : Fin (2 ^ a) → Matrix (Fin N) (Fin N) ℂ) (p q : Fin (2 ^ a) × Fin N) :
    lcuSelMat sgn U_m p q = if p.1 = q.1 then sgn p.1 * U_m p.1 p.2 q.2 else 0 := by rfl

/-- Constructive LCU exact block-encoding theorem: for `2^a` unitary matrices `U_m` and real
weights `c` with `0 < ∑ m, |c m|`, the Prepare–Select–Unprepare Householder unitary provides an
exact `(∑ m, |c m|, a)`-block encoding of `∑ m, (c m : ℂ) • U_m m`. -/
theorem exists_isExactBlockEncoding_lcu {N a : ℕ}
    (U_m : Fin (2 ^ a) → Matrix (Fin N) (Fin N) ℂ)
    (hU : ∀ m : Fin (2 ^ a), U_m m ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (c : Fin (2 ^ a) → ℝ) (hc : 0 < ∑ m : Fin (2 ^ a), |c m|) :
    ∃ U, IsExactBlockEncoding a (∑ m, |c m|) (∑ m, (c m : ℂ) • U_m m) U := by
  set α : ℝ := ∑ m : Fin (2 ^ a), |c m|
  let k₀ : Fin (2 ^ a) := 0
  let v : ComplexReg (Fin (2 ^ a)) := WithLp.toLp 2 fun m ↦ (Real.sqrt (|c m| / α) : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have ht : ∀ m, ‖v.ofLp m‖ ^ 2 = |c m| / α := fun m ↦ by
        simp only [v, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (abs_nonneg _) hc.le)]
      simp_rw [ht, ← Finset.sum_div]; exact div_self hc.ne'
    nlinarith [norm_nonneg v]
  have htarget : Matrix.householderTarget k₀ v = -1 := by
    have hp : Matrix.householderPhase (v.ofLp k₀) = 1 := by
      rw [Matrix.householderPhase_def]; split_ifs with hz; · rfl
      simp only [v, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hz ⊢
      exact div_self hz
    rw [Matrix.householderTarget_def, hp, hv_norm]; norm_num
  let H : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
    -Matrix.householder (Matrix.householderElimVec k₀ v)
  have hH_herm : Hᴴ = H := by simp [H, Matrix.conjTranspose_householder]
  have hH_sq : H * H = 1 := by simp [H, Matrix.householder_mul_self]
  have hH_col : ∀ m : Fin (2 ^ a), H m k₀ = v.ofLp m := by
    have hv_img : H.toEuclideanLin v = EuclideanSpace.single k₀ 1 := by
      have hw := Matrix.householder_householderElimVec_toEuclideanLin k₀ v
      rw [htarget, neg_one_smul] at hw; simp [H, map_neg, hw]
    have he_img : H.toEuclideanLin (EuclideanSpace.single k₀ 1) = v := by
      rw [← hv_img]; ext m; have hmul : (H * H).toEuclideanLin v = v := by rw [hH_sq]; simp
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrArg (fun x : ComplexReg (Fin (2 ^ a)) ↦ x.ofLp m) hmul
    intro m; simpa [Matrix.toLpLin_apply, Matrix.mulVec_single] using
      congrArg (fun x : ComplexReg (Fin (2 ^ a)) ↦ x.ofLp m) he_img
  have hH_row : ∀ m : Fin (2 ^ a), H k₀ m = v.ofLp m := fun m ↦ by
    rw [show H k₀ m = star (H m k₀) by rw [← Matrix.conjTranspose_apply, hH_herm], hH_col m]
    simp [v]
  let sgn : Fin (2 ^ a) → ℂ := fun m ↦ if 0 ≤ c m then 1 else -1
  have hsgn_u : ∀ m, sgn m * star (sgn m) = 1 := fun m ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_c : ∀ m, ((|c m| : ℝ) : ℂ) * sgn m = (c m : ℂ) := fun m ↦ by
    dsimp [sgn]; split_ifs with hm
    · rw [abs_of_nonneg hm, mul_one]
    · rw [abs_of_neg (not_le.mp hm)]; push_cast; ring
  have hPrep_u : lcuPrepMat N H ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      lcuPrepMat_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂
    · subst hi
      have hc1 : ∀ m, (∑ k : Fin N, (if i₁ = k then H m₁ m else 0) *
          star (if i₁ = k then H m₂ m else 0)) = H m₁ m * (Hᴴ) m m₂ := fun m ↦ by
        rw [Fintype.sum_eq_single i₁ fun k hk ↦ by simp [Ne.symm hk]]; simp
      simp_rw [hc1, hH_herm]
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hH_sq m₁) m₂
    · simp only [hi, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : i₁ = k; · subst hk; simp [Ne.symm hi]
      · simp [hk]
  have hSel_u : lcuSelMat sgn U_m ∈ Matrix.unitaryGroup (Fin (2 ^ a) × Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      lcuSelMat_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hm : m₁ = m₂
    · subst hm; rw [Fintype.sum_eq_single m₁ fun m hne ↦ by simp [Ne.symm hne]]
      simp only [↓reduceIte, true_and]
      have hf : (∑ k, sgn m₁ * U_m m₁ i₁ k * star (sgn m₁ * U_m m₁ i₂ k)) =
          (sgn m₁ * star (sgn m₁)) * ∑ k, U_m m₁ i₁ k * star (U_m m₁ i₂ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [star_mul']; ring
      rw [hf, hsgn_u m₁, one_mul]
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun ((Matrix.mem_unitaryGroup_iff (A := U_m m₁)).mp (hU m₁)) i₁) i₂
    · simp only [hm, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : m₁ = m; · subst h1; simp [Ne.symm hm]
      · simp [h1]
  refine ⟨lcuPrepMat N H * lcuSelMat sgn U_m * lcuPrepMat N H,
    (isExactBlockEncoding_iff _ _ _ _).mpr
      ⟨hc, Submonoid.mul_mem _ (Submonoid.mul_mem _ hPrep_u hSel_u) hPrep_u, fun i j ↦ ?_⟩⟩
  have hPS : ∀ m : Fin (2 ^ a), ∀ k : Fin N,
      (lcuPrepMat N H * lcuSelMat sgn U_m) (k₀, i) (m, k) = H k₀ m * (sgn m * U_m m i k) :=
    fun m k ↦ by
      simp only [Matrix.mul_apply, lcuPrepMat_apply, lcuSelMat_apply, Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single m fun m' hm' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm'],
        Fintype.sum_eq_single i fun k' hk' ↦ by simp [Ne.symm hk']]; simp
  change (lcuPrepMat N H * lcuSelMat sgn U_m * lcuPrepMat N H) (k₀, i) (k₀, j) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hstep : ∀ m : Fin (2 ^ a), (∑ x, (lcuPrepMat N H * lcuSelMat sgn U_m) (k₀, i) (m, x) *
      lcuPrepMat N H (m, x) (k₀, j)) = ((c m : ℂ) * U_m m i j) / (α : ℂ) := fun m ↦ by
    rw [Fintype.sum_eq_single j fun x hx ↦ by rw [lcuPrepMat_apply]; simp [hx],
      hPS m j, lcuPrepMat_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hH_row m, hH_col m]
    have hv2 : v.ofLp m * v.ofLp m = ((|c m| : ℝ) : ℂ) / (α : ℂ) := by
      change (Real.sqrt (|c m| / α) : ℂ) * (Real.sqrt (|c m| / α) : ℂ) = _
      norm_cast; rw [← sq, Real.sq_sqrt (div_nonneg (abs_nonneg _) hc.le)]
    calc v.ofLp m * (sgn m * U_m m i j) * v.ofLp m
        = ((((|c m| : ℝ) : ℂ) * sgn m) * U_m m i j) / (α : ℂ) := by
            rw [show v.ofLp m * (sgn m * U_m m i j) * v.ofLp m =
              (v.ofLp m * v.ofLp m) * sgn m * U_m m i j by ring, hv2]; ring
      _ = ((c m : ℂ) * U_m m i j) / (α : ℂ) := by rw [hsgn_c m]
  simp_rw [hstep, ← Finset.sum_div, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem map_ofReal_cyclicShiftMat_mem_unitaryGroup (N : ℕ) :
    (cyclicShiftMat N).map Complex.ofReal ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have horth : cyclicShiftMat N * (cyclicShiftMat N)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (A := cyclicShiftMat N)).mp
      (cyclicShiftMat_mem_orthogonalGroup N)
  ext i j; have hijC := congrArg Complex.ofReal (congrFun (congrFun horth i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hijC
  push_cast at hijC
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  rw [hijC]; split_ifs <;> simp

private theorem map_ofReal_circulantBand2 (N : ℕ) (a0 a1 : ℝ) :
    (circulantBand2 N a0 a1).map Complex.ofReal =
      (a0 : ℂ) • 1 + (a1 : ℂ) • (cyclicShiftMat N).map Complex.ofReal := by
  ext i j; rw [circulantBand2_def]
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private theorem map_ofReal_circulantBand3 (N : ℕ) (b0 b1 b2 : ℝ) :
    (circulantBand3 N b0 b1 b2).map Complex.ofReal =
      (b0 : ℂ) • 1 + (b1 : ℂ) • (cyclicShiftMat N).map Complex.ofReal +
        (b2 : ℂ) • ((cyclicShiftMat N).map Complex.ofReal) ^ 2 := by
  ext i j; rw [circulantBand3_def]
  have hm : ((cyclicShiftMat N) ^ 2).map Complex.ofReal =
      ((cyclicShiftMat N).map Complex.ofReal) ^ 2 :=
    Matrix.map_pow (cyclicShiftMat N) Complex.ofRealHom 2
  have hsq := congrFun (congrFun hm i) j; simp only [Matrix.map_apply] at hsq
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> rw [hsq]

private def band3Unit (N a : ℕ) (m : Fin (2 ^ a)) : Matrix (Fin N) (Fin N) ℂ :=
  if m.val = 1 then (cyclicShiftMat N).map Complex.ofReal
  else if m.val = 2 then ((cyclicShiftMat N).map Complex.ofReal) ^ 2 else 1

private theorem band3Unit_mem (N a : ℕ) (m : Fin (2 ^ a)) :
    band3Unit N a m ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  have hS := map_ofReal_cyclicShiftMat_mem_unitaryGroup N; dsimp [band3Unit]; split_ifs
  · exact hS
  · exact Submonoid.pow_mem _ hS 2
  · exact Submonoid.one_mem _

/-- Single-ancilla (`a = 1`) exact LCU block encoding of `(circulantBand2 N a0 a1).map
Complex.ofReal`. -/
theorem exists_isExactBlockEncoding_circulantBand2_one (N : ℕ) {a0 a1 : ℝ}
    (ha : 0 < |a0| + |a1|) : ∃ U, IsExactBlockEncoding 1 (|a0| + |a1|)
      ((circulantBand2 N a0 a1).map Complex.ofReal) U := by
  rw [map_ofReal_circulantBand2]
  let c : Fin (2 ^ 1) → ℝ := fun m ↦ if m.val = 0 then a0 else a1
  have hsc : (∑ m : Fin (2 ^ 1), |c m|) = |a0| + |a1| := by simp [Fin.sum_univ_two, c]
  have hsA : (∑ m : Fin (2 ^ 1), (c m : ℂ) • band3Unit N 1 m) =
      (a0 : ℂ) • 1 + (a1 : ℂ) • (cyclicShiftMat N).map Complex.ofReal := by
    change (∑ m : Fin 2, (c m : ℂ) • band3Unit N 1 m) = _; simp [Fin.sum_univ_two, c, band3Unit]
  obtain ⟨U, hBE⟩ := exists_isExactBlockEncoding_lcu (band3Unit N 1) (band3Unit_mem N 1) c
    (hsc.symm ▸ ha)
  exact ⟨U, hsc ▸ hsA ▸ hBE⟩

/-- Two-ancilla (`a = 2`) exact LCU block encoding of `(circulantBand3 N b0 b1 b2).map
Complex.ofReal`. -/
theorem exists_isExactBlockEncoding_circulantBand3_two (N : ℕ) {b0 b1 b2 : ℝ}
    (hb : 0 < |b0| + |b1| + |b2|) : ∃ U, IsExactBlockEncoding 2 (|b0| + |b1| + |b2|)
      ((circulantBand3 N b0 b1 b2).map Complex.ofReal) U := by
  rw [map_ofReal_circulantBand3]
  let c : Fin (2 ^ 2) → ℝ :=
    fun m ↦ if m.val = 0 then b0 else if m.val = 1 then b1 else if m.val = 2 then b2 else 0
  have hsc : (∑ m : Fin (2 ^ 2), |c m|) = |b0| + |b1| + |b2| := by
    simp [Fin.sum_univ_four, c, add_assoc]
  have hsA : (∑ m : Fin (2 ^ 2), (c m : ℂ) • band3Unit N 2 m) =
      (b0 : ℂ) • 1 + (b1 : ℂ) • (cyclicShiftMat N).map Complex.ofReal +
        (b2 : ℂ) • ((cyclicShiftMat N).map Complex.ofReal) ^ 2 := by
    change (∑ m : Fin 4, (c m : ℂ) • band3Unit N 2 m) = _
    simp [Fin.sum_univ_four, c, band3Unit, add_assoc]
  obtain ⟨U, hBE⟩ := exists_isExactBlockEncoding_lcu (band3Unit N 2) (band3Unit_mem N 2) c
    (hsc.symm ▸ hb)
  exact ⟨U, hsc ▸ hsA ▸ hBE⟩

/-- Two-ancilla (`a = 2`) exact LCU block encoding of `(circulantBand2 N a0 a1).map
Complex.ofReal`. -/
theorem exists_isExactBlockEncoding_circulantBand2_two (N : ℕ) {a0 a1 : ℝ}
    (ha : 0 < |a0| + |a1|) : ∃ U, IsExactBlockEncoding 2 (|a0| + |a1|)
      ((circulantBand2 N a0 a1).map Complex.ofReal) U := by
  have h23 : circulantBand2 N a0 a1 = circulantBand3 N a0 a1 0 := by
    rw [circulantBand2_def, circulantBand3_def, zero_smul, add_zero]
  simpa [h23] using exists_isExactBlockEncoding_circulantBand3_two N (b0 := a0) (b1 := a1)
    (b2 := 0) (by simpa using ha)

/-- Three-ancilla (`a = 3`) exact LCU block encoding of `(circulantBand3 N b0 b1 b2).map
Complex.ofReal`. -/
theorem exists_isExactBlockEncoding_circulantBand3_three (N : ℕ) {b0 b1 b2 : ℝ}
    (hb : 0 < |b0| + |b1| + |b2|) : ∃ U, IsExactBlockEncoding 3 (|b0| + |b1| + |b2|)
      ((circulantBand3 N b0 b1 b2).map Complex.ofReal) U := by
  rw [map_ofReal_circulantBand3]
  let c : Fin (2 ^ 3) → ℝ :=
    fun m ↦ if m.val = 0 then b0 else if m.val = 1 then b1 else if m.val = 2 then b2 else 0
  have hsc : (∑ m : Fin (2 ^ 3), |c m|) = |b0| + |b1| + |b2| := by
    simp [Fin.sum_univ_eight, c, add_assoc]
  have hsA : (∑ m : Fin (2 ^ 3), (c m : ℂ) • band3Unit N 3 m) =
      (b0 : ℂ) • 1 + (b1 : ℂ) • (cyclicShiftMat N).map Complex.ofReal +
        (b2 : ℂ) • ((cyclicShiftMat N).map Complex.ofReal) ^ 2 := by
    change (∑ m : Fin 8, (c m : ℂ) • band3Unit N 3 m) = _
    simp [Fin.sum_univ_eight, c, band3Unit, add_assoc]
  obtain ⟨U, hBE⟩ := exists_isExactBlockEncoding_lcu (band3Unit N 3) (band3Unit_mem N 3) c
    (hsc.symm ▸ hb)
  exact ⟨U, hsc ▸ hsA ▸ hBE⟩

/-- Unconditional two-ancilla exact block encoding for `alphaI`. -/
theorem exists_isExactBlockEncoding_alphaI (N : ℕ) (g : Fin 2) :
    ∃ U, IsExactBlockEncoding 2 (|alphaI 0 g| + |alphaI 1 g|)
      ((circulantBand2 N (alphaI 0 g) (alphaI 1 g)).map Complex.ofReal) U := by
  apply exists_isExactBlockEncoding_circulantBand2_two
  have hs : alphaI 0 g + alphaI 1 g = 1 := by
    rw [alphaI_apply, alphaI_apply, refLinearShape_apply, refLinearShape_apply]
    exact FiniteElement.linearLagrangeShape_zero_add_one (by norm_num) (refGaussPoint g)
  have h1 := abs_add_le (alphaI 0 g) (alphaI 1 g); rw [hs, abs_one] at h1; linarith

/-- Unconditional two-ancilla exact block encoding for `alphaII`. -/
theorem exists_isExactBlockEncoding_alphaII (N : ℕ) :
    ∃ U, IsExactBlockEncoding 2 (|alphaII 0| + |alphaII 1|)
      ((circulantBand2 N (alphaII 0) (alphaII 1)).map Complex.ofReal) U := by
  apply exists_isExactBlockEncoding_circulantBand2_two
  rw [alphaII_apply, alphaII_apply, refLinearShapeDeriv_apply, refLinearShapeDeriv_apply,
    FiniteElement.linearLagrangeShapeDeriv_zero, FiniteElement.linearLagrangeShapeDeriv_one]
  norm_num

/-- Unconditional three-ancilla exact block encoding for `betaI`. -/
theorem exists_isExactBlockEncoding_betaI (N : ℕ) (g : Fin 2) :
    ∃ U, IsExactBlockEncoding 3 (|betaI 0 g| + |betaI 1 g| + |betaI 2 g|)
      ((circulantBand3 N (betaI 0 g) (betaI 1 g) (betaI 2 g)).map Complex.ofReal) U := by
  apply exists_isExactBlockEncoding_circulantBand3_three
  have hs : betaI 0 g + betaI 1 g + betaI 2 g = 1 := by
    simpa [Fin.sum_univ_three, betaI_apply, refQuadShape_apply, add_assoc] using
      FiniteElement.sum_quadLagrangeShape (a := -1) (c := 0) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (refGaussPoint g)
  have h1 := abs_add_le (betaI 0 g + betaI 1 g) (betaI 2 g)
  rw [hs, abs_one] at h1; linarith [abs_add_le (betaI 0 g) (betaI 1 g)]

/-- Unconditional three-ancilla exact block encoding for `betaII`. -/
theorem exists_isExactBlockEncoding_betaII (N : ℕ) (g : Fin 2) :
    ∃ U, IsExactBlockEncoding 3 (|betaII 0 g| + |betaII 1 g| + |betaII 2 g|)
      ((circulantBand3 N (betaII 0 g) (betaII 1 g) (betaII 2 g)).map Complex.ofReal) U := by
  apply exists_isExactBlockEncoding_circulantBand3_three
  have hne : betaII 1 g ≠ 0 := by
    rw [betaII_apply, refQuadShapeDeriv_apply, FiniteElement.quadLagrangeShapeDeriv_one]
    have hgp : refGaussPoint g ≠ 0 := by
      have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      fin_cases g <;> simp [refGaussPoint_zero, refGaussPoint_one, hs3.ne']
    intro h0; norm_num at h0; exact hgp (by linarith)
  linarith [abs_pos.mpr hne, abs_nonneg (betaII 0 g), abs_nonneg (betaII 2 g)]

/-! ### 4. Block-Encoded Cubic QNPU Identity -/

private theorem inner_toEuclideanLin_left_real {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (x y : RealReg N) : ⟪B.toEuclideanLin x, y⟫_ℝ = ⟪x, Bᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_ofLp_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Block-encoded cubic QNPU identity carrying the transpose `Bᵀ` on the left. -/
theorem inner_circulant_hadamard_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {p q : RealReg N} (hp : p ≠ 0) (hq : q ≠ 0) :
    ⟪B.toEuclideanLin p, hadamardReg (B.toEuclideanLin q) (B.toEuclideanLin p)⟫_ℝ =
      ‖p‖ ^ 2 * ‖q‖ * ⟪normalizeReg p, Bᵀ.toEuclideanLin
        (diagOp (B.toEuclideanLin (normalizeReg q)) (B.toEuclideanLin (normalizeReg p)))⟫_ℝ := by
  have hp_n : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hq_n : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [inner_toEuclideanLin_left_real, normalizeReg_def, normalizeReg_def, map_smul, map_smul]
  have hd : diagOp (‖q‖⁻¹ • B.toEuclideanLin q) (‖p‖⁻¹ • B.toEuclideanLin p) =
      (‖q‖⁻¹ * ‖p‖⁻¹) • hadamardReg (B.toEuclideanLin q) (B.toEuclideanLin p) := by
    ext i
    simp only [diagOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hadamardReg_apply]
    ring
  rw [hd, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; field_simp [hp_n, hq_n]

/-! ### 5. Circuit Complexity Scaling and Quantum Trace Error Characterizations -/

/-- Linear `n * d` upper bound on `circuitDepth dInput dQnpu dBe`. -/
theorem circuitDepth_le_mul_nd {dInput dQnpu dBe c1 c2 n d : ℕ}
    (hd : 1 ≤ d) (hIn : dInput ≤ c1 * (n * d)) (hQ : dQnpu + dBe ≤ c2 * n) :
    circuitDepth dInput dQnpu dBe ≤ (c1 + c2) * (n * d) := by
  rw [circuitDepth_apply, add_assoc]
  have hQ' : dQnpu + dBe ≤ c2 * (n * d) := calc
    dQnpu + dBe ≤ (c2 * n) * 1 := by omega
    _ ≤ (c2 * n) * d := Nat.mul_le_mul_left (c2 * n) hd
    _ = c2 * (n * d) := by ring
  calc dInput + (dQnpu + dBe) ≤ c1 * (n * d) + c2 * (n * d) := Nat.add_le_add hIn hQ'
    _ = (c1 + c2) * (n * d) := by ring

/-- Quadratic `n ^ 2 * d ^ 2` gate-shot scaling bound on `totalAlgorithmComplexity`. -/
theorem totalAlgorithmComplexity_le_quad
    {tIt nEval nCirc shots dInput dQnpu dBe c1 c2 c3 c4 n d : ℕ}
    (hd : 1 ≤ d) (hIn : dInput ≤ c1 * (n * d)) (hQ : dQnpu + dBe ≤ c2 * n)
    (hEv : nEval ≤ c3 * (n * d)) (hCi : nCirc ≤ c4) :
    totalAlgorithmComplexity tIt nEval nCirc shots (circuitDepth dInput dQnpu dBe) ≤
      (c3 * c4 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2 * shots) := by
  have hD := circuitDepth_le_mul_nd hd hIn hQ; rw [totalAlgorithmComplexity_apply]
  calc tIt * nEval * nCirc * shots * circuitDepth dInput dQnpu dBe
      ≤ tIt * (c3 * (n * d)) * c4 * shots * ((c1 + c2) * (n * d)) := by gcongr
    _ = (c3 * c4 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2 * shots) := by ring

/-- Noise-free quadratic `tIt * n ^ 2 * d ^ 2` bound on `totalAlgorithmComplexity` when the shot
count `shots ≤ c5` is independent of `n` and `d`. -/
theorem totalAlgorithmComplexity_le_quad_fixed_shots
    {tIt nEval nCirc shots dInput dQnpu dBe c1 c2 c3 c4 c5 n d : ℕ}
    (hd : 1 ≤ d) (hIn : dInput ≤ c1 * (n * d)) (hQ : dQnpu + dBe ≤ c2 * n)
    (hEv : nEval ≤ c3 * (n * d)) (hCi : nCirc ≤ c4) (hSh : shots ≤ c5) :
    totalAlgorithmComplexity tIt nEval nCirc shots (circuitDepth dInput dQnpu dBe) ≤
      (c3 * c4 * c5 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2) := by
  have hq := totalAlgorithmComplexity_le_quad (tIt := tIt) (shots := shots) hd hIn hQ hEv hCi
  calc totalAlgorithmComplexity tIt nEval nCirc shots (circuitDepth dInput dQnpu dBe)
      ≤ (c3 * c4 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2 * shots) := hq
    _ ≤ (c3 * c4 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2 * c5) := by gcongr
    _ = (c3 * c4 * c5 * (c1 + c2)) * (tIt * n ^ 2 * d ^ 2) := by ring

/-- Post-selection success probability `ps ^ (k - 1)` for a `k`-th order (`1 ≤ k`) nonlinear
block-encoded circuit constructed with single block-encoding success probability `ps`. -/
def postSelectionSuccessProb (ps : ℝ) (k : ℕ) : ℝ := ps ^ (k - 1)

/-- Definitional expansion of `postSelectionSuccessProb`. -/
theorem postSelectionSuccessProb_def (ps : ℝ) (k : ℕ) :
    postSelectionSuccessProb ps k = ps ^ (k - 1) := by rfl

/-- Pointwise evaluation of `postSelectionSuccessProb`. -/
@[simp, grind =] theorem postSelectionSuccessProb_apply (ps : ℝ) (k : ℕ) :
    postSelectionSuccessProb ps k = ps ^ (k - 1) := by rfl

/-- At order `k = 1`, `postSelectionSuccessProb ps 1` equals `1`. -/
theorem postSelectionSuccessProb_one (ps : ℝ) :
    postSelectionSuccessProb ps 1 = 1 := by simp

/-- For `ps ∈ Set.Icc (0 : ℝ) 1`, `postSelectionSuccessProb ps k` is non-negative. -/
theorem postSelectionSuccessProb_nonneg {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ postSelectionSuccessProb ps k := by
  rw [postSelectionSuccessProb_apply]
  exact pow_nonneg hps.1 _

/-- For `ps ∈ Set.Icc (0 : ℝ) 1`, `postSelectionSuccessProb ps k` is at most `1`. -/
theorem postSelectionSuccessProb_le_one {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    postSelectionSuccessProb ps k ≤ 1 := by
  rw [postSelectionSuccessProb_apply]
  exact pow_le_one₀ hps.1 hps.2

/-- For `ps ∈ Set.Icc (0 : ℝ) 1`, `postSelectionSuccessProb ps` is antitone in the order `k` (in
particular, non-increasing for `1 ≤ k₁ ≤ k₂`). -/
theorem postSelectionSuccessProb_antitone {ps : ℝ} (hps : ps ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (postSelectionSuccessProb ps) := fun _ _ hab ↦ by
  rw [postSelectionSuccessProb_apply, postSelectionSuccessProb_apply]
  exact pow_le_pow_of_le_one hps.1 hps.2 (Nat.sub_le_sub_right hab 1)

private theorem four_mul_one_sub_inner_sq {N : ℕ} {u v : RealReg N}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    4 * (1 - (⟪u, v⟫_ℝ) ^ 2) = ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 := by
  have hsub : ‖u - v‖ ^ 2 = 2 - 2 * ⟪u, v⟫_ℝ := by rw [norm_sub_sq_real, hu, hv]; ring
  have hadd : ‖u + v‖ ^ 2 = 2 + 2 * ⟪u, v⟫_ℝ := by rw [norm_add_sq_real, hu, hv]; ring
  rw [hsub, hadd]; ring

/-- `quantumTraceError` is non-negative for all `uVqHat uClHat : RealReg N`. -/
theorem quantumTraceError_nonneg {N : ℕ} (uVqHat uClHat : RealReg N) :
    0 ≤ quantumTraceError uVqHat uClHat := by
  rw [quantumTraceError_apply]; exact Real.sqrt_nonneg _

/-- `quantumTraceError` is bounded above by `1` for all `uVqHat uClHat : RealReg N`. -/
theorem quantumTraceError_le_one {N : ℕ} (uVqHat uClHat : RealReg N) :
    quantumTraceError uVqHat uClHat ≤ 1 := by
  rw [quantumTraceError_apply, Real.sqrt_le_one]; linarith [sq_nonneg ⟪uVqHat, uClHat⟫_ℝ]

/-- For unit states `uVqHat` and `uClHat`, `quantumTraceError uVqHat uClHat ^ 2` equals
`1 - ⟪uVqHat, uClHat⟫_ℝ ^ 2`. -/
theorem quantumTraceError_sq {N : ℕ} {uVqHat uClHat : RealReg N}
    (hu : ‖uVqHat‖ = 1) (hc : ‖uClHat‖ = 1) :
    (quantumTraceError uVqHat uClHat) ^ 2 = 1 - (⟪uVqHat, uClHat⟫_ℝ) ^ 2 := by
  have hi := four_mul_one_sub_inner_sq hu hc
  rw [quantumTraceError_apply, Real.sq_sqrt
    (by nlinarith [mul_nonneg (sq_nonneg ‖uVqHat - uClHat‖) (sq_nonneg ‖uVqHat + uClHat‖)])]

/-- For unit real state vectors `uVqHat` and `uClHat`, `quantumTraceError uVqHat uClHat = 0` holds
if and only if `uVqHat = uClHat` or `uVqHat = -uClHat`. -/
theorem quantumTraceError_eq_zero_iff {N : ℕ} {uVqHat uClHat : RealReg N}
    (hu : ‖uVqHat‖ = 1) (hc : ‖uClHat‖ = 1) :
    quantumTraceError uVqHat uClHat = 0 ↔ uVqHat = uClHat ∨ uVqHat = -uClHat := by
  have hi := four_mul_one_sub_inner_sq hu hc
  rw [quantumTraceError_apply, Real.sqrt_eq_zero
    (by nlinarith [mul_nonneg (sq_nonneg ‖uVqHat - uClHat‖) (sq_nonneg ‖uVqHat + uClHat‖)])]
  constructor
  · intro h0
    rcases mul_eq_zero.mp (by linarith : ‖uVqHat - uClHat‖ ^ 2 * ‖uVqHat + uClHat‖ ^ 2 = 0) with
      hsub | hadd
    · exact Or.inl (norm_sub_eq_zero_iff.mp (sq_eq_zero_iff.mp hsub))
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd)))
  · rintro (rfl | rfl)
    · rw [real_inner_self_eq_norm_sq, hu]; norm_num
    · rw [inner_neg_left, real_inner_self_eq_norm_sq, hc]; norm_num

end Papers.arxiv_2605_29181
