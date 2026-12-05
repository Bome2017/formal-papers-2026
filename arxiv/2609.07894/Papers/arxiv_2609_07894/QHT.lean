module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitin Jha, Abhishek Parakh, "A Novel
   Steganography Scheme Using Quantum Hilbert Transform", arXiv:2609.07894 (v1),
   https://arxiv.org/abs/2609.07894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Quantum Hilbert Transform and Fractional QHT Generator

Formalizes Sections 1.1, 1.2, 2, 2.1, and Appendix A of Nitin Jha and Abhishek Parakh,
*A Novel Steganography Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`).

## Main declarations

- `Papers.arxiv_2609_07894.dhtPhaseMask`, `analyticSignalMask`, `classicalDFT`, `classicalIDFT`,
  `discreteHilbertTransform`, `analyticSignal`, `analyticSignalMatrix`,
  `not_analyticSignalMatrix_mem_unitaryGroup`: discrete Hilbert transform, analytic-signal
  operator, and failure of unitarity for even dimension `N ≥ 4`.
- `Papers.arxiv_2609_07894.qftMatrix`, `qftMatrix_toEuclideanLin`,
  `qftMatrix_mem_unitaryGroup`: `N`-dimensional quantum Fourier transform matrix `F_N`
  bridged to `QuantumQuery.qftUnitary`.
- `Papers.arxiv_2609_07894.qhtPhaseMask`, `qhtDiagMatrix`, `qhtMatrix`, `qhtUnitary`,
  `qhtMatrix_conjTranspose_mul_self`, `qhtMatrix_mul_conjTranspose_self`,
  `qhtMatrix_mem_unitaryGroup`: the Quantum Hilbert Transform `U_H = F_N† D_H F_N` and
  Appendix A's unitarity proposition.
- `Papers.arxiv_2609_07894.qhtGeneratorMask`, `qhtGeneratorDiag`, `qhtGenerator`,
  `qhtObservable`, `qhtDiagMatrix_eq_exp`, `qhtMatrix_eq_exp`, `qhtMatrix_sq_eq`,
  `qhtMatrix_pow_four`: skew-Hermitian generator `G_H`, Hermitian observable `K_H = i G_H`,
  exponential identities, and `U_H²` action on DC/Nyquist vs non-exceptional Fourier modes.
- `Papers.arxiv_2609_07894.stegoEmbedding`, `stegoState`,
  `stegoEmbedding_eq_exp_observable`, `stegoEmbedding_conjTranspose`,
  `stegoEmbedding_mem_unitaryGroup`, `qftMatrix_mul_stegoEmbedding`: fractional QHT-domain
  steganographic unitary `V_α(ε) = exp(α ε G_H) = exp(-i α ε K_H)` and its Fourier-basis
  action.

## Source correspondence

- `main.tex` (`arXiv:2609.07894v1`):
  - §1.1 (`\label{HT}`, `main.tex:107-170`):
    `dhtPhaseMask`, `analyticSignalMask`, `classicalDFT`, `classicalIDFT`,
    `discreteHilbertTransform`, `analyticSignal`, `not_analyticSignalMatrix_mem_unitaryGroup`.
  - §1.2 (`main.tex:172-222`): `qftMatrix`, `qftMatrix_toEuclideanLin`.
  - §2 (`\label{QHT}`, `main.tex:224-359`, Definition of Quantum Hilbert Transform):
    `qhtPhaseMask`, `qhtDiagMatrix`, `qhtMatrix`, `qhtUnitary`, `qftMatrix_mul_qhtMatrix`.
  - §2.1 (`\label{sec:fractional-qht}`, `main.tex:361-445`): `qhtGeneratorMask`, `qhtGeneratorDiag`,
    `qhtGenerator`, `qhtObservable`, `qhtDiagMatrix_eq_exp`, `qhtMatrix_eq_exp`,
    `qhtMatrix_sq_eq`, `stegoEmbedding`.
  - Appendix A (`\label{appendixA}`, `main.tex:923-982`, Proposition):
    `qhtMatrix_conjTranspose_mul_self`, `qhtMatrix_mem_unitaryGroup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_07894

/-! ### Section 1.1: Discrete Hilbert Transform and Non-Unitary Analytic Signal -/

section DiscreteHilbertTransform

/-- Discrete Hilbert-transform Fourier phase multiplier `m_H[k]` (`0` at DC and Nyquist,
`-i` on positive frequencies `1 ≤ k < N / 2`, `+i` on negative frequencies `N / 2 < k < N`). -/
def dhtPhaseMask (N k : ℕ) : ℂ :=
  if k = 0 then 0
  else if 1 ≤ k ∧ k < N / 2 then -Complex.I
  else if k = N / 2 then 0
  else if N / 2 < k ∧ k < N then Complex.I
  else 0

theorem dhtPhaseMask_def (N k : ℕ) :
    dhtPhaseMask N k =
      if k = 0 then 0
      else if 1 ≤ k ∧ k < N / 2 then -Complex.I
      else if k = N / 2 then 0
      else if N / 2 < k ∧ k < N then Complex.I
      else 0 := by
  rfl

@[simp]
theorem dhtPhaseMask_zero (N : ℕ) : dhtPhaseMask N 0 = 0 := by
  simp [dhtPhaseMask_def]

@[simp]
theorem dhtPhaseMask_half {N : ℕ} (hN : 2 ≤ N) : dhtPhaseMask N (N / 2) = 0 := by
  have h1 : N / 2 ≠ 0 := by omega
  simp [dhtPhaseMask_def, h1]

@[simp]
theorem dhtPhaseMask_pos {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N / 2) :
    dhtPhaseMask N k = -Complex.I := by
  have hk0 : k ≠ 0 := by omega
  simp [dhtPhaseMask_def, hk0, hk1, hk2]

@[simp]
theorem dhtPhaseMask_neg {N k : ℕ} (hk1 : N / 2 < k) (hk2 : k < N) :
    dhtPhaseMask N k = Complex.I := by
  have hk0 : k ≠ 0 := by omega
  have h1 : ¬ (1 ≤ k ∧ k < N / 2) := by omega
  have h2 : k ≠ N / 2 := by omega
  simp [dhtPhaseMask_def, hk0, h1, h2, hk1, hk2]

/-- Analytic-signal Fourier multiplier `H_an[k]` (`1` at DC and Nyquist, `2` on positive
frequencies, `0` on negative frequencies). -/
def analyticSignalMask (N k : ℕ) : ℂ :=
  if k = 0 then 1
  else if 1 ≤ k ∧ k < N / 2 then 2
  else if k = N / 2 then 1
  else if N / 2 < k ∧ k < N then 0
  else 0

theorem analyticSignalMask_def (N k : ℕ) :
    analyticSignalMask N k =
      if k = 0 then 1
      else if 1 ≤ k ∧ k < N / 2 then 2
      else if k = N / 2 then 1
      else if N / 2 < k ∧ k < N then 0
      else 0 := by
  rfl

@[simp]
theorem analyticSignalMask_zero (N : ℕ) : analyticSignalMask N 0 = 1 := by
  simp [analyticSignalMask_def]

@[simp]
theorem analyticSignalMask_half {N : ℕ} (hN : 2 ≤ N) : analyticSignalMask N (N / 2) = 1 := by
  have h1 : N / 2 ≠ 0 := by omega
  simp [analyticSignalMask_def, h1]

@[simp]
theorem analyticSignalMask_pos {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N / 2) :
    analyticSignalMask N k = 2 := by
  have hk0 : k ≠ 0 := by omega
  simp [analyticSignalMask_def, hk0, hk1, hk2]

@[simp]
theorem analyticSignalMask_neg {N k : ℕ} (hk1 : N / 2 < k) (hk2 : k < N) :
    analyticSignalMask N k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have h1 : ¬ (1 ≤ k ∧ k < N / 2) := by omega
  have h2 : k ≠ N / 2 := by omega
  simp [analyticSignalMask_def, hk0, h1, h2, hk1, hk2]

/-- On `0 ≤ k < N`, the analytic-signal multiplier equals `1 + i * m_H[k]`. -/
theorem analyticSignalMask_eq_one_add_I_mul {N k : ℕ} (hk : k < N) :
    analyticSignalMask N k = 1 + Complex.I * dhtPhaseMask N k := by
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hpos : k < N / 2
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero h0
      rw [analyticSignalMask_pos hk1 hpos, dhtPhaseMask_pos hk1 hpos]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    · by_cases hhalf : k = N / 2
      · subst hhalf
        have hN : 2 ≤ N := by omega
        rw [analyticSignalMask_half hN, dhtPhaseMask_half hN]
        ring
      · have hneg : N / 2 < k := by omega
        rw [analyticSignalMask_neg hneg hk, dhtPhaseMask_neg hneg hk]
        ring_nf
        rw [Complex.I_sq]
        norm_num

/-- Unnormalized `N`-point discrete Fourier transform `X[k] = ∑ n, x[n] exp(-2π i k n / N)`. -/
def classicalDFT (N : ℕ) (x : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ n : Fin N, x n * star (QuantumQuery.qftPhase N k.val n.val)

/-- Inverse `N`-point discrete Fourier transform `x[n] = N⁻¹ ∑ k, X[k] exp(2π i k n / N)`. -/
def classicalIDFT (N : ℕ) (X : Fin N → ℂ) (n : Fin N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ k : Fin N, X k * QuantumQuery.qftPhase N k.val n.val

theorem classicalDFT_apply (N : ℕ) (x : Fin N → ℂ) (k : Fin N) :
    classicalDFT N x k = ∑ n : Fin N, x n * star (QuantumQuery.qftPhase N k.val n.val) := by
  rfl

theorem classicalIDFT_apply (N : ℕ) (X : Fin N → ℂ) (n : Fin N) :
    classicalIDFT N X n =
      (N : ℂ)⁻¹ * ∑ k : Fin N, X k * QuantumQuery.qftPhase N k.val n.val := by
  rfl

/-- Discrete Hilbert transform of a finite sequence `x : Fin N → ℂ`. -/
def discreteHilbertTransform (N : ℕ) (x : Fin N → ℂ) : Fin N → ℂ :=
  classicalIDFT N (fun k ↦ dhtPhaseMask N k.val * classicalDFT N x k)

theorem discreteHilbertTransform_def (N : ℕ) (x : Fin N → ℂ) :
    discreteHilbertTransform N x =
      classicalIDFT N (fun k ↦ dhtPhaseMask N k.val * classicalDFT N x k) := by
  rfl

/-- Discrete analytic signal `x_an[n] = x[n] + i * x̂[n]`. -/
def analyticSignal (N : ℕ) (x : Fin N → ℂ) (n : Fin N) : ℂ :=
  x n + Complex.I * discreteHilbertTransform N x n

theorem analyticSignal_apply (N : ℕ) (x : Fin N → ℂ) (n : Fin N) :
    analyticSignal N x n = x n + Complex.I * discreteHilbertTransform N x n := by
  rfl

private lemma qftPhase_comm (N : ℕ) (a b : ℤ) :
    QuantumQuery.qftPhase N a b = QuantumQuery.qftPhase N b a := by
  simp only [QuantumQuery.qftPhase_def, mul_comm a b]

private lemma sum_star_qftPhase_mul_qftPhase {N : ℕ} (hN : 1 ≤ N) (n m : Fin N) :
    ∑ k : Fin N, star (QuantumQuery.qftPhase N k.val n.val) *
      QuantumQuery.qftPhase N k.val m.val = if n = m then (N : ℂ) else 0 := by
  have h := QuantumQuery.sum_qftPhase_delta hN n m
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [qftPhase_comm N k.val n.val, qftPhase_comm N k.val m.val]

/-- Fourier inversion for `classicalIDFT` and `classicalDFT` (`N ≥ 1`). -/
theorem classicalIDFT_classicalDFT {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) :
    classicalIDFT N (classicalDFT N x) = x := by
  ext m
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [classicalIDFT_apply, classicalDFT_apply]
  have hswap : (∑ k : Fin N, (∑ n : Fin N, x n * star (QuantumQuery.qftPhase N k.val n.val)) *
      QuantumQuery.qftPhase N k.val m.val) =
      ∑ n : Fin N, x n * (∑ k : Fin N, star (QuantumQuery.qftPhase N k.val n.val) *
        QuantumQuery.qftPhase N k.val m.val) := by
    calc (∑ k : Fin N, (∑ n : Fin N, x n * star (QuantumQuery.qftPhase N k.val n.val)) *
            QuantumQuery.qftPhase N k.val m.val)
        = ∑ k : Fin N, ∑ n : Fin N,
            x n * (star (QuantumQuery.qftPhase N k.val n.val) *
              QuantumQuery.qftPhase N k.val m.val) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ∑ n : Fin N, ∑ k : Fin N,
            x n * (star (QuantumQuery.qftPhase N k.val n.val) *
              QuantumQuery.qftPhase N k.val m.val) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [sum_star_qftPhase_mul_qftPhase hN]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ hN0, mul_one]

/-- Forward-inverse Fourier identity `classicalDFT (classicalIDFT X) = X` (`N ≥ 1`). -/
theorem classicalDFT_classicalIDFT {N : ℕ} (hN : 1 ≤ N) (X : Fin N → ℂ) :
    classicalDFT N (classicalIDFT N X) = X := by
  ext k
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [classicalDFT_apply, classicalIDFT_apply]
  have hswap : (∑ n : Fin N, ((N : ℂ)⁻¹ *
      ∑ j : Fin N, X j * QuantumQuery.qftPhase N j.val n.val) *
        star (QuantumQuery.qftPhase N k.val n.val)) =
      (N : ℂ)⁻¹ * ∑ j : Fin N, X j *
        (∑ n : Fin N, star (QuantumQuery.qftPhase N k.val n.val) *
          QuantumQuery.qftPhase N j.val n.val) := by
    calc _ = (N : ℂ)⁻¹ * ∑ n : Fin N, ∑ j : Fin N,
              X j * (star (QuantumQuery.qftPhase N k.val n.val) *
                QuantumQuery.qftPhase N j.val n.val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (N : ℂ)⁻¹ * ∑ j : Fin N, ∑ n : Fin N,
              X j * (star (QuantumQuery.qftPhase N k.val n.val) *
                QuantumQuery.qftPhase N j.val n.val) := by
            rw [Finset.sum_comm]
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [QuantumQuery.sum_qftPhase_delta hN k]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ hN0, mul_one]

/-- In the DFT domain, the discrete analytic signal multiplies each frequency bin `k` by
`analyticSignalMask N k`. -/
theorem classicalDFT_analyticSignal {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℂ) (k : Fin N) :
    classicalDFT N (analyticSignal N x) k =
      analyticSignalMask N k.val * classicalDFT N x k := by
  have hlin : ∀ (a : ℂ) (u v : Fin N → ℂ),
      classicalDFT N (fun n ↦ u n + a * v n) k =
        classicalDFT N u k + a * classicalDFT N v k := by
    intro a u v
    simp only [classicalDFT_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  change classicalDFT N (fun n ↦ x n + Complex.I * discreteHilbertTransform N x n) k = _
  rw [hlin, discreteHilbertTransform_def, classicalDFT_classicalIDFT hN,
    analyticSignalMask_eq_one_add_I_mul k.isLt]
  ring

end DiscreteHilbertTransform

/-! ### Section 1.2 & Section 2: Quantum Fourier Transform and Quantum Hilbert Transform -/

section QFTAndQHT

/-- The `N`-dimensional Quantum Fourier Transform matrix
`(F_N)_{k, j} = N^{-1/2} exp(2π i j k / N)` on `Fin N`. -/
def qftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * QuantumQuery.qftPhase N j.val k.val

theorem qftMatrix_def (N : ℕ) :
    qftMatrix N = Matrix.of fun k j ↦
      (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * QuantumQuery.qftPhase N j.val k.val := by
  rfl

@[simp, grind =]
theorem qftMatrix_apply (N : ℕ) (k j : Fin N) :
    qftMatrix N k j = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * QuantumQuery.qftPhase N j.val k.val := by
  rfl

/-- The QFT matrix `F_N` is symmetric: `F_Nᵀ = F_N`. -/
theorem qftMatrix_transpose (N : ℕ) : (qftMatrix N)ᵀ = qftMatrix N := by
  ext k j
  simp only [transpose_apply, qftMatrix_apply, qftPhase_comm]

/-- `qftMatrix N` acts on `EuclideanSpace ℂ (Fin N)` identically to
`QuantumQuery.qftUnitary`. -/
theorem qftMatrix_toEuclideanLin {N : ℕ} (hN : 1 ≤ N) :
    (qftMatrix N).toEuclideanLin =
      (QuantumQuery.qftUnitary hN).toLinearEquiv.toLinearMap := by
  ext v k
  change ((Matrix.toLpLin 2 2 (qftMatrix N) v).ofLp k) =
    ((QuantumQuery.qftUnitary hN v).ofLp k)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, QuantumQuery.qftUnitary_apply, dotProduct,
    qftMatrix_apply, WithLp.ofLp_toLp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]

/-- `F_N† F_N = I` for `N ≥ 1`. -/
theorem qftMatrix_conjTranspose_mul_self {N : ℕ} (hN : 1 ≤ N) :
    (qftMatrix N)ᴴ * qftMatrix N = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) * (N : ℂ) = 1 := by
    have hr : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * (N : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hN_pos.le, inv_mul_cancel₀ hN_pos.ne']
    exact_mod_cast hr
  ext j₁ j₂
  simp only [Matrix.mul_apply, conjTranspose_apply, qftMatrix_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
  have hsum :
      (∑ k : Fin N, (starRingEnd ℂ) (QuantumQuery.qftPhase N j₁.val k.val) *
          (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * QuantumQuery.qftPhase N j₂.val k.val)) =
        ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
          ∑ k : Fin N, star (QuantumQuery.qftPhase N j₁.val k.val) *
            QuantumQuery.qftPhase N j₂.val k.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.star_def]
    ring
  rw [hsum, QuantumQuery.sum_qftPhase_delta hN j₁ j₂]
  split_ifs with h
  · exact hscale
  · simp

/-- `F_N F_N† = I` for `N ≥ 1`. -/
theorem qftMatrix_mul_conjTranspose_self {N : ℕ} (hN : 1 ≤ N) :
    qftMatrix N * (qftMatrix N)ᴴ = 1 := by
  have h := qftMatrix_conjTranspose_mul_self hN
  have hT := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, qftMatrix_transpose, transpose_one] at hT
  have hHT : (qftMatrix N)ᴴᵀ = (qftMatrix N)ᴴ := by
    ext i j
    simp [qftMatrix_apply, qftPhase_comm]
  rwa [hHT] at hT

/-- The `N`-dimensional QFT matrix `F_N` belongs to `Matrix.unitaryGroup (Fin N) ℂ` for `N ≥ 1`. -/
theorem qftMatrix_mem_unitaryGroup {N : ℕ} (hN : 1 ≤ N) :
    qftMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact qftMatrix_mul_conjTranspose_self hN

/-- Diagonal analytic-signal operator in the Fourier basis, `diag(H_an)`. -/
def analyticSignalDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ analyticSignalMask N k.val

theorem analyticSignalDiag_def (N : ℕ) :
    analyticSignalDiag N = Matrix.diagonal fun k : Fin N ↦ analyticSignalMask N k.val := by
  rfl

/-- Analytic-signal matrix operator `F_N† diag(H_an) F_N` on `ℂ^N`. -/
def analyticSignalMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ * analyticSignalDiag N * qftMatrix N

theorem analyticSignalMatrix_def (N : ℕ) :
    analyticSignalMatrix N = (qftMatrix N)ᴴ * analyticSignalDiag N * qftMatrix N := by
  rfl

/-- For even `N ≥ 4`, the analytic-signal operator is not unitary because positive Fourier
frequencies are scaled by `2` (and negative frequencies by `0`). -/
theorem not_analyticSignalMatrix_mem_unitaryGroup {N : ℕ} (hNeven : Even N) (hN4 : 4 ≤ N) :
    analyticSignalMatrix N ∉ Matrix.unitaryGroup (Fin N) ℂ := by
  intro hmem
  have hN1 : 1 ≤ N := by omega
  have hU := Matrix.mem_unitaryGroup_iff.mp hmem
  rw [star_eq_conjTranspose] at hU
  have hF2 : qftMatrix N * (qftMatrix N)ᴴ = 1 := qftMatrix_mul_conjTranspose_self hN1
  have hdiag_unit : analyticSignalDiag N * (analyticSignalDiag N)ᴴ = 1 := by
    have hconj : (analyticSignalMatrix N)ᴴ =
        (qftMatrix N)ᴴ * (analyticSignalDiag N)ᴴ * qftMatrix N := by
      simp [analyticSignalMatrix_def, Matrix.mul_assoc]
    have hmul : analyticSignalMatrix N * (analyticSignalMatrix N)ᴴ =
        (qftMatrix N)ᴴ * (analyticSignalDiag N * (analyticSignalDiag N)ᴴ) * qftMatrix N := by
      rw [hconj, analyticSignalMatrix_def]
      calc (qftMatrix N)ᴴ * analyticSignalDiag N * qftMatrix N *
            ((qftMatrix N)ᴴ * (analyticSignalDiag N)ᴴ * qftMatrix N)
          = (qftMatrix N)ᴴ * analyticSignalDiag N * (qftMatrix N * (qftMatrix N)ᴴ) *
              (analyticSignalDiag N)ᴴ * qftMatrix N := by simp only [Matrix.mul_assoc]
        _ = (qftMatrix N)ᴴ * (analyticSignalDiag N * (analyticSignalDiag N)ᴴ) * qftMatrix N := by
              rw [hF2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hU] at hmul
    have hmid := congrArg (fun M ↦ qftMatrix N * M * (qftMatrix N)ᴴ) hmul
    calc analyticSignalDiag N * (analyticSignalDiag N)ᴴ
        = (qftMatrix N * (qftMatrix N)ᴴ) * (analyticSignalDiag N * (analyticSignalDiag N)ᴴ) *
            (qftMatrix N * (qftMatrix N)ᴴ) := by rw [hF2, Matrix.one_mul, Matrix.mul_one]
      _ = qftMatrix N *
            ((qftMatrix N)ᴴ * (analyticSignalDiag N * (analyticSignalDiag N)ᴴ) * qftMatrix N) *
            (qftMatrix N)ᴴ := by simp only [Matrix.mul_assoc]
      _ = qftMatrix N * 1 * (qftMatrix N)ᴴ := hmid.symm
      _ = 1 := by rw [Matrix.mul_one, hF2]
  let k1 : Fin N := ⟨1, by omega⟩
  have hk1_lt : (1 : ℕ) < N / 2 := by
    rcases hNeven with ⟨m, rfl⟩
    omega
  have h11 := congr_fun₂ hdiag_unit k1 k1
  simp only [analyticSignalDiag_def, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq] at h11
  change analyticSignalMask N 1 * star (analyticSignalMask N 1) = 1 at h11
  rw [analyticSignalMask_pos le_rfl hk1_lt] at h11
  norm_num at h11

/-- Diagonal Hilbert phase multiplier `h_k` (`1` at DC and Nyquist, `-i` on `1 ≤ k < N/2`,
`+i` on `N/2 < k < N`). -/
def qhtPhaseMask (N k : ℕ) : ℂ :=
  if k = 0 then 1
  else if 1 ≤ k ∧ k < N / 2 then -Complex.I
  else if k = N / 2 then 1
  else if N / 2 < k ∧ k < N then Complex.I
  else 1

theorem qhtPhaseMask_def (N k : ℕ) :
    qhtPhaseMask N k =
      if k = 0 then 1
      else if 1 ≤ k ∧ k < N / 2 then -Complex.I
      else if k = N / 2 then 1
      else if N / 2 < k ∧ k < N then Complex.I
      else 1 := by
  rfl

@[simp]
theorem qhtPhaseMask_zero (N : ℕ) : qhtPhaseMask N 0 = 1 := by
  simp [qhtPhaseMask_def]

@[simp]
theorem qhtPhaseMask_half {N : ℕ} (hN : 2 ≤ N) : qhtPhaseMask N (N / 2) = 1 := by
  have h1 : N / 2 ≠ 0 := by omega
  simp [qhtPhaseMask_def, h1]

@[simp]
theorem qhtPhaseMask_pos {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N / 2) :
    qhtPhaseMask N k = -Complex.I := by
  have hk0 : k ≠ 0 := by omega
  simp [qhtPhaseMask_def, hk0, hk1, hk2]

@[simp]
theorem qhtPhaseMask_neg {N k : ℕ} (hk1 : N / 2 < k) (hk2 : k < N) :
    qhtPhaseMask N k = Complex.I := by
  have hk0 : k ≠ 0 := by omega
  have h1 : ¬ (1 ≤ k ∧ k < N / 2) := by omega
  have h2 : k ≠ N / 2 := by omega
  simp [qhtPhaseMask_def, hk0, h1, h2, hk1, hk2]

/-- Every entry `h_k` of the QHT diagonal phase operator has unit modulus: `‖h_k‖ = 1`. -/
theorem norm_qhtPhaseMask (N k : ℕ) : ‖qhtPhaseMask N k‖ = 1 := by
  rw [qhtPhaseMask_def]
  split_ifs <;> simp

/-- `star h_k * h_k = 1` for every `k`. -/
theorem star_qhtPhaseMask_mul_self (N k : ℕ) :
    star (qhtPhaseMask N k) * qhtPhaseMask N k = 1 := by
  rw [qhtPhaseMask_def]
  split_ifs <;> simp

/-- Diagonal Hilbert phase operator `D_H` in the Fourier basis (`D_H |k⟩ = h_k |k⟩`). -/
def qhtDiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ qhtPhaseMask N k.val

theorem qhtDiagMatrix_def (N : ℕ) :
    qhtDiagMatrix N = Matrix.diagonal fun k : Fin N ↦ qhtPhaseMask N k.val := by
  rfl

@[simp, grind =]
theorem qhtDiagMatrix_apply (N : ℕ) (k j : Fin N) :
    qhtDiagMatrix N k j = if k = j then qhtPhaseMask N k.val else 0 := by
  simp [qhtDiagMatrix_def, Matrix.diagonal_apply]

/-- `D_H† D_H = I`. -/
theorem qhtDiagMatrix_conjTranspose_mul_self (N : ℕ) :
    (qhtDiagMatrix N)ᴴ * qhtDiagMatrix N = 1 := by
  simp only [qhtDiagMatrix_def, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext k j
  by_cases hkj : k = j
  · subst hkj
    rw [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    exact star_qhtPhaseMask_mul_self N k.val
  · simp [hkj]

/-- `D_H D_H† = I`. -/
theorem qhtDiagMatrix_mul_conjTranspose_self (N : ℕ) :
    qhtDiagMatrix N * (qhtDiagMatrix N)ᴴ = 1 := by
  simp only [qhtDiagMatrix_def, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext k j
  by_cases hkj : k = j
  · subst hkj
    rw [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, mul_comm]
    exact star_qhtPhaseMask_mul_self N k.val
  · simp [hkj]

/-- `D_H` is unitary (`D_H ∈ U(N)`). -/
theorem qhtDiagMatrix_mem_unitaryGroup (N : ℕ) :
    qhtDiagMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact qhtDiagMatrix_mul_conjTranspose_self N

/-- **Quantum Hilbert Transform (`U_H = F_N† D_H F_N`)** on `ℂ^N`. -/
def qhtMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N

theorem qhtMatrix_def (N : ℕ) :
    qhtMatrix N = (qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N := by
  rfl

/-- `F_N U_H = D_H F_N` for `N ≥ 1`. -/
theorem qftMatrix_mul_qhtMatrix {N : ℕ} (hN : 1 ≤ N) :
    qftMatrix N * qhtMatrix N = qhtDiagMatrix N * qftMatrix N := by
  rw [qhtMatrix_def]
  calc qftMatrix N * ((qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N)
      = (qftMatrix N * (qftMatrix N)ᴴ) * qhtDiagMatrix N * qftMatrix N := by
          simp only [Matrix.mul_assoc]
    _ = qhtDiagMatrix N * qftMatrix N := by
          rw [qftMatrix_mul_conjTranspose_self hN, Matrix.one_mul]

/-- Fourier-basis action of the QHT: `U_H |ψ⟩ = F_N† (D_H (F_N |ψ⟩))`. -/
theorem qhtMatrix_mulVec_eq (N : ℕ) (ψ : Fin N → ℂ) :
    qhtMatrix N *ᵥ ψ = (qftMatrix N)ᴴ *ᵥ (qhtDiagMatrix N *ᵥ (qftMatrix N *ᵥ ψ)) := by
  rw [qhtMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Left unitary identity `U_H† U_H = I` for the Quantum Hilbert Transform for every `N ≥ 1`. -/
theorem qhtMatrix_conjTranspose_mul_self {N : ℕ} (hN : 1 ≤ N) :
    (qhtMatrix N)ᴴ * qhtMatrix N = 1 := by
  rw [qhtMatrix_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (qftMatrix N)ᴴ * ((qhtDiagMatrix N)ᴴ * qftMatrix N) *
        ((qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N)
      = (qftMatrix N)ᴴ * (qhtDiagMatrix N)ᴴ * (qftMatrix N * (qftMatrix N)ᴴ) *
          qhtDiagMatrix N * qftMatrix N := by simp only [Matrix.mul_assoc]
    _ = (qftMatrix N)ᴴ * ((qhtDiagMatrix N)ᴴ * qhtDiagMatrix N) * qftMatrix N := by
          rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (qftMatrix N)ᴴ * qftMatrix N := by
          rw [qhtDiagMatrix_conjTranspose_mul_self, Matrix.mul_one]
    _ = 1 := qftMatrix_conjTranspose_mul_self hN

/-- `U_H U_H† = I` for every dimension `N ≥ 1`. -/
theorem qhtMatrix_mul_conjTranspose_self {N : ℕ} (hN : 1 ≤ N) :
    qhtMatrix N * (qhtMatrix N)ᴴ = 1 := by
  rw [qhtMatrix_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N *
        ((qftMatrix N)ᴴ * ((qhtDiagMatrix N)ᴴ * qftMatrix N))
      = (qftMatrix N)ᴴ * qhtDiagMatrix N * (qftMatrix N * (qftMatrix N)ᴴ) *
          (qhtDiagMatrix N)ᴴ * qftMatrix N := by simp only [Matrix.mul_assoc]
    _ = (qftMatrix N)ᴴ * (qhtDiagMatrix N * (qhtDiagMatrix N)ᴴ) * qftMatrix N := by
          rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (qftMatrix N)ᴴ * qftMatrix N := by
          rw [qhtDiagMatrix_mul_conjTranspose_self, Matrix.mul_one]
    _ = 1 := qftMatrix_conjTranspose_mul_self hN

/-- The Quantum Hilbert Transform `U_H` is unitary (`U_H ∈ Matrix.unitaryGroup (Fin N) ℂ`). -/
theorem qhtMatrix_mem_unitaryGroup {N : ℕ} (hN : 1 ≤ N) :
    qhtMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  exact qhtMatrix_mul_conjTranspose_self hN

/-- The Quantum Hilbert Transform as a linear isometry equivalence on `EuclideanSpace ℂ (Fin N)`
for `N ≥ 1`. -/
def qhtUnitary (N : ℕ) (hN : 1 ≤ N) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨qhtMatrix N, qhtMatrix_mem_unitaryGroup hN⟩

@[simp]
theorem qhtUnitary_apply (N : ℕ) (hN : 1 ≤ N) (ψ : EuclideanSpace ℂ (Fin N)) :
    qhtUnitary N hN ψ = (qhtMatrix N).toEuclideanLin ψ := by
  rw [qhtUnitary, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply]

end QFTAndQHT

/-! ### Section 2.1: Fractional QHT Generator, Hermitian Observable, and Embedding Unitary -/

section FractionalGenerator

/-- Skew-Hermitian generator multiplier `a_k` in the Fourier basis (`0` at DC and Nyquist,
`-i` on `1 ≤ k < N / 2`, `+i` on `N / 2 < k < N`). -/
def qhtGeneratorMask (N k : ℕ) : ℂ :=
  dhtPhaseMask N k

theorem qhtGeneratorMask_def (N k : ℕ) : qhtGeneratorMask N k = dhtPhaseMask N k := by
  rfl

@[simp]
theorem qhtGeneratorMask_zero (N : ℕ) : qhtGeneratorMask N 0 = 0 :=
  dhtPhaseMask_zero N

@[simp]
theorem qhtGeneratorMask_half {N : ℕ} (hN : 2 ≤ N) : qhtGeneratorMask N (N / 2) = 0 :=
  dhtPhaseMask_half hN

@[simp]
theorem qhtGeneratorMask_pos {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N / 2) :
    qhtGeneratorMask N k = -Complex.I :=
  dhtPhaseMask_pos hk1 hk2

@[simp]
theorem qhtGeneratorMask_neg {N k : ℕ} (hk1 : N / 2 < k) (hk2 : k < N) :
    qhtGeneratorMask N k = Complex.I :=
  dhtPhaseMask_neg hk1 hk2

@[simp]
theorem star_qhtGeneratorMask (N k : ℕ) :
    star (qhtGeneratorMask N k) = -qhtGeneratorMask N k := by
  rw [qhtGeneratorMask_def, dhtPhaseMask_def]
  split_ifs <;> simp

/-- Diagonal skew-Hermitian generator `A_H` in the Fourier basis (`A_H |k⟩ = a_k |k⟩`). -/
def qhtGeneratorDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ qhtGeneratorMask N k.val

theorem qhtGeneratorDiag_def (N : ℕ) :
    qhtGeneratorDiag N = Matrix.diagonal fun k : Fin N ↦ qhtGeneratorMask N k.val := by
  rfl

@[simp, grind =]
theorem qhtGeneratorDiag_apply (N : ℕ) (k j : Fin N) :
    qhtGeneratorDiag N k j = if k = j then qhtGeneratorMask N k.val else 0 := by
  simp [qhtGeneratorDiag_def, Matrix.diagonal_apply]

/-- `A_H† = -A_H` (`A_H` is skew-Hermitian). -/
theorem qhtGeneratorDiag_conjTranspose (N : ℕ) :
    (qhtGeneratorDiag N)ᴴ = -qhtGeneratorDiag N := by
  rw [qhtGeneratorDiag_def, diagonal_conjTranspose]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [star_qhtGeneratorMask]
  · simp [hij]

/-- Skew-Hermitian QHT generator `G_H = F_N† A_H F_N` in the computational basis. -/
def qhtGenerator (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ * qhtGeneratorDiag N * qftMatrix N

theorem qhtGenerator_def (N : ℕ) :
    qhtGenerator N = (qftMatrix N)ᴴ * qhtGeneratorDiag N * qftMatrix N := by
  rfl

/-- `G_H† = -G_H` (`G_H` is skew-Hermitian). -/
theorem qhtGenerator_conjTranspose (N : ℕ) :
    (qhtGenerator N)ᴴ = -qhtGenerator N := by
  rw [qhtGenerator_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    qhtGeneratorDiag_conjTranspose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- `qhtDiagMatrix` as the matrix exponential of `(π / 2) • A_H`:
`D_H = exp((π / 2) A_H)` (for `N ≥ 1` and `Even N`). -/
theorem qhtDiagMatrix_eq_exp {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N) :
    qhtDiagMatrix N = NormedSpace.exp ((Real.pi / 2 : ℝ) • qhtGeneratorDiag N) := by
  have hsmul : (Real.pi / 2 : ℝ) • qhtGeneratorDiag N =
      Matrix.diagonal (fun k : Fin N ↦ ((Real.pi / 2 : ℝ) : ℂ) * qhtGeneratorMask N k.val) := by
    rw [qhtGeneratorDiag_def, ← diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_diagonal]
  ext k j
  by_cases hkj : k = j
  · subst hkj
    simp only [qhtDiagMatrix_apply, ↓reduceIte, diagonal_apply_eq, Pi.exp_def,
      ← Complex.exp_eq_exp_ℂ]
    rcases hNeven with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · by_cases hkpos : k.val < (m + m) / 2
      · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
        rw [qhtPhaseMask_pos hk1 hkpos, qhtGeneratorMask_pos hk1 hkpos]
        have he : ((Real.pi / 2 : ℝ) : ℂ) * (-Complex.I) =
            -((Real.pi / 2 : ℂ) * Complex.I) := by
          push_cast; ring
        rw [he, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      · by_cases hkhalf : k.val = (m + m) / 2
        · rw [hkhalf, qhtPhaseMask_half (by omega), qhtGeneratorMask_half (by omega)]
          simp
        · have hkneg1 : (m + m) / 2 < k.val := by omega
          rw [qhtPhaseMask_neg hkneg1 k.isLt, qhtGeneratorMask_neg hkneg1 k.isLt]
          have he : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
            push_cast; rfl
          rw [he, Complex.exp_pi_div_two_mul_I]
  · simp [hkj]

private lemma qftMatrix_conj_exp {N : ℕ} (hN : 1 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ) :
    (qftMatrix N)ᴴ * NormedSpace.exp M * qftMatrix N =
      NormedSpace.exp ((qftMatrix N)ᴴ * M * qftMatrix N) := by
  let F : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨qftMatrix N, (qftMatrix N)ᴴ, qftMatrix_mul_conjTranspose_self hN,
      qftMatrix_conjTranspose_mul_self hN⟩
  have hconj := (Matrix.exp_units_conj' F M).symm
  have hF : (F : Matrix (Fin N) (Fin N) ℂ) = qftMatrix N := rfl
  have hFinv : ((F⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      (qftMatrix N)ᴴ := rfl
  simpa only [hF, hFinv] using hconj

/-- **Exponential representation of the QHT**: `U_H = exp((π / 2) G_H)` for even `N ≥ 2`. -/
theorem qhtMatrix_eq_exp {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N) :
    qhtMatrix N = NormedSpace.exp ((Real.pi / 2 : ℝ) • qhtGenerator N) := by
  rw [qhtMatrix_def, qhtDiagMatrix_eq_exp hN hNeven, qftMatrix_conj_exp hN,
    Matrix.mul_smul, Matrix.smul_mul, qhtGenerator_def]

/-- Hermitian observable `K_H = i G_H` associated with the QHT generator. -/
def qhtObservable (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • qhtGenerator N

theorem qhtObservable_def (N : ℕ) : qhtObservable N = Complex.I • qhtGenerator N := by
  rfl

/-- `K_H` is Hermitian (`K_H† = K_H`). -/
theorem isHermitian_qhtObservable (N : ℕ) : (qhtObservable N).IsHermitian := by
  rw [Matrix.IsHermitian, qhtObservable_def, conjTranspose_smul, Complex.star_def,
    Complex.conj_I, qhtGenerator_conjTranspose, smul_neg, neg_smul, neg_neg]

/-- Diagonal representation of `K_H` in the Fourier basis: eigenvalues `+1` on `1 ≤ k < N/2`,
`-1` on `N/2 < k < N`, and `0` on DC/Nyquist modes. -/
def qhtObservableMask (N k : ℕ) : ℝ :=
  if k = 0 then 0
  else if 1 ≤ k ∧ k < N / 2 then 1
  else if k = N / 2 then 0
  else if N / 2 < k ∧ k < N then -1
  else 0

theorem qhtObservableMask_def (N k : ℕ) :
    qhtObservableMask N k =
      if k = 0 then 0
      else if 1 ≤ k ∧ k < N / 2 then 1
      else if k = N / 2 then 0
      else if N / 2 < k ∧ k < N then -1
      else 0 := by
  rfl

theorem qhtObservableMask_eq_I_mul (N k : ℕ) :
    (qhtObservableMask N k : ℂ) = Complex.I * qhtGeneratorMask N k := by
  rw [qhtObservableMask_def, qhtGeneratorMask_def, dhtPhaseMask_def]
  split_ifs <;> simp

/-- Diagonal matrix `i A_H` in the Fourier basis. -/
def qhtObservableDiag (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun k : Fin N ↦ (qhtObservableMask N k.val : ℂ)

theorem qhtObservableDiag_def (N : ℕ) :
    qhtObservableDiag N =
      Matrix.diagonal fun k : Fin N ↦ (qhtObservableMask N k.val : ℂ) := by
  rfl

/-- `K_H = F_N† diag(qhtObservableMask) F_N`. -/
theorem qhtObservable_eq_conj (N : ℕ) :
    qhtObservable N = (qftMatrix N)ᴴ * qhtObservableDiag N * qftMatrix N := by
  rw [qhtObservable_def, qhtGenerator_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  rw [qhtGeneratorDiag_def, qhtObservableDiag_def, ← diagonal_smul]
  congr 1
  ext k
  exact (qhtObservableMask_eq_I_mul N k.val).symm

/-- For even `N ≥ 2`, `Tr(K_H) = 0`. -/
theorem trace_qhtObservable_eq_zero {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N) :
    (qhtObservable N).trace = 0 := by
  rw [qhtObservable_eq_conj, trace_mul_cycle, qftMatrix_mul_conjTranspose_self hN, Matrix.one_mul,
    qhtObservableDiag_def, trace_diagonal]
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hm0 : m ≠ 0 := by omega
  have hpair : ∀ k : Fin (m + m),
      (qhtObservableMask (m + m) k.val : ℂ) +
        (qhtObservableMask (m + m) (if k.val = 0 then 0 else m + m - k.val) : ℂ) = 0 := by
    intro k
    by_cases hk0 : k.val = 0
    · simp [hk0, qhtObservableMask_def]
    · by_cases hkm : k.val = m
      · have hhalf : (m + m) / 2 = m := by omega
        have hsub : m + m - m = m := by omega
        simp [hkm, hm0, qhtObservableMask_def, hhalf, hsub]
      · by_cases hklt : k.val < m
        · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          have hsub1 : (m + m) / 2 < m + m - k.val := by omega
          have hsub2 : m + m - k.val < m + m := by omega
          have hlt2 : k.val < (m + m) / 2 := by omega
          have h1 : qhtObservableMask (m + m) k.val = 1 := by
            simp [qhtObservableMask_def, hk0, hk1, hlt2]
          have h2 : qhtObservableMask (m + m) (m + m - k.val) = -1 := by
            have hn0 : m + m - k.val ≠ 0 := by omega
            have hnp : ¬ (1 ≤ m + m - k.val ∧ m + m - k.val < (m + m) / 2) := by omega
            have hnh : m + m - k.val ≠ (m + m) / 2 := by omega
            simp [qhtObservableMask_def, hn0, hnp, hnh, hsub1, hsub2]
          simp [hk0, h1, h2]
        · have hgt : (m + m) / 2 < k.val := by omega
          have hsub1 : 1 ≤ m + m - k.val := by omega
          have hsub2 : m + m - k.val < (m + m) / 2 := by omega
          have h1 : qhtObservableMask (m + m) k.val = -1 := by
            have hnp : ¬ (1 ≤ k.val ∧ k.val < (m + m) / 2) := by omega
            have hnh : k.val ≠ (m + m) / 2 := by omega
            simp [qhtObservableMask_def, hk0, hnp, hnh, hgt, k.isLt]
          have h2 : qhtObservableMask (m + m) (m + m - k.val) = 1 := by
            have hn0 : m + m - k.val ≠ 0 := by omega
            simp [qhtObservableMask_def, hn0, hsub1, hsub2]
          simp [hk0, h1, h2]
  let flip : Fin (m + m) ≃ Fin (m + m) :=
    { toFun := fun k ↦ ⟨if k.val = 0 then 0 else m + m - k.val, by split_ifs <;> omega⟩
      invFun := fun k ↦ ⟨if k.val = 0 then 0 else m + m - k.val, by split_ifs <;> omega⟩
      left_inv := fun k ↦ by ext; dsimp only; split_ifs <;> omega
      right_inv := fun k ↦ by ext; dsimp only; split_ifs <;> omega }
  have hsum_flip : (∑ k : Fin (m + m), (qhtObservableMask (m + m) (flip k).val : ℂ)) =
      ∑ k : Fin (m + m), (qhtObservableMask (m + m) k.val : ℂ) :=
    Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have h2 : (2 : ℂ) * ∑ k : Fin (m + m), (qhtObservableMask (m + m) k.val : ℂ) = 0 := by
    calc (2 : ℂ) * ∑ k : Fin (m + m), (qhtObservableMask (m + m) k.val : ℂ)
        = (∑ k : Fin (m + m), (qhtObservableMask (m + m) k.val : ℂ)) +
            ∑ k : Fin (m + m), (qhtObservableMask (m + m) (flip k).val : ℂ) := by
          rw [hsum_flip, two_mul]
      _ = ∑ k : Fin (m + m), ((qhtObservableMask (m + m) k.val : ℂ) +
            (qhtObservableMask (m + m) (flip k).val : ℂ)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ hpair k
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For even `N ≥ 2`, `Tr(K_H²) = N - 2`. -/
theorem trace_qhtObservable_sq_eq {N : ℕ} (hN : 1 ≤ N) (hNeven : Even N) :
    (qhtObservable N ^ 2).trace = ((N - 2 : ℕ) : ℂ) := by
  have hsq : qhtObservable N ^ 2 =
      (qftMatrix N)ᴴ * (qhtObservableDiag N ^ 2) * qftMatrix N := by
    rw [sq, sq, qhtObservable_eq_conj]
    calc (qftMatrix N)ᴴ * qhtObservableDiag N * qftMatrix N *
          ((qftMatrix N)ᴴ * qhtObservableDiag N * qftMatrix N)
        = (qftMatrix N)ᴴ * qhtObservableDiag N * (qftMatrix N * (qftMatrix N)ᴴ) *
            qhtObservableDiag N * qftMatrix N := by simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * (qhtObservableDiag N * qhtObservableDiag N) * qftMatrix N := by
            rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hsq, trace_mul_cycle, qftMatrix_mul_conjTranspose_self hN, Matrix.one_mul,
    sq, qhtObservableDiag_def, diagonal_mul_diagonal, trace_diagonal]
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hterm : ∀ k : Fin (m + m),
      (qhtObservableMask (m + m) k.val : ℂ) * (qhtObservableMask (m + m) k.val : ℂ) =
        if k.val = 0 ∨ k.val = m then 0 else 1 := by
    intro k
    have hhalf : (m + m) / 2 = m := by omega
    by_cases hk0 : k.val = 0
    · simp [hk0, qhtObservableMask_def]
    · by_cases hkm : k.val = m
      · simp [hkm, qhtObservableMask_def, hhalf]
      · by_cases hklt : k.val < m
        · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          have h1 : qhtObservableMask (m + m) k.val = 1 := by
            simp [qhtObservableMask_def, hk0, hk1, hhalf, hklt]
          simp [hk0, hkm, h1]
        · have hgt : m < k.val := by omega
          have h1 : qhtObservableMask (m + m) k.val = -1 := by
            have hnp : ¬ (1 ≤ k.val ∧ k.val < m) := by omega
            simp [qhtObservableMask_def, hk0, hkm, hhalf, hnp, hgt, k.isLt]
          simp [hk0, hkm, h1]
  simp_rw [hterm]
  let k0 : Fin (m + m) := ⟨0, by omega⟩
  let km : Fin (m + m) := ⟨m, by omega⟩
  have h0_ne_m : k0 ≠ km := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [k0, km] at hv
    omega
  have hsplit : (∑ k : Fin (m + m), (if k.val = 0 ∨ k.val = m then (0 : ℂ) else 1)) =
      ∑ k ∈ (Finset.univ.erase k0).erase km, (1 : ℂ) := by
    have hite : (∑ k : Fin (m + m), (if k.val = 0 ∨ k.val = m then (0 : ℂ) else 1)) =
        ∑ k : Fin (m + m), (if ¬ (k.val = 0 ∨ k.val = m) then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
    rw [hite, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun k : Fin (m + m) ↦ ¬ (k.val = 0 ∨ k.val = m)) =
        (Finset.univ.erase k0).erase km := by
      ext k
      simp [k0, km, Fin.ext_iff, and_comm]
    rw [hfilt]
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
    Finset.card_fin, nsmul_eq_mul, mul_one]
  · rfl
  · exact Finset.mem_univ _
  · exact Finset.mem_erase.mpr ⟨h0_ne_m.symm, Finset.mem_univ _⟩

/-! #### Orthogonal Fourier-Subspace Projections and Action of `U_H²` -/

/-- Orthogonal projection onto the exceptional DC (`k = 0`) and Nyquist (`k = N / 2`) Fourier
subspace in the computational basis. -/
def dcNyquistProj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ *
    (Matrix.diagonal fun k : Fin N ↦ if k.val = 0 ∨ k.val = N / 2 then 1 else 0) *
    qftMatrix N

theorem dcNyquistProj_def (N : ℕ) :
    dcNyquistProj N = (qftMatrix N)ᴴ *
      (Matrix.diagonal fun k : Fin N ↦ if k.val = 0 ∨ k.val = N / 2 then 1 else 0) *
      qftMatrix N := by
  rfl

/-- Orthogonal projection onto the positive Fourier modes (`1 ≤ k < N / 2`). -/
def posFourierProj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ *
    (Matrix.diagonal fun k : Fin N ↦ if 1 ≤ k.val ∧ k.val < N / 2 then 1 else 0) *
    qftMatrix N

theorem posFourierProj_def (N : ℕ) :
    posFourierProj N = (qftMatrix N)ᴴ *
      (Matrix.diagonal fun k : Fin N ↦ if 1 ≤ k.val ∧ k.val < N / 2 then 1 else 0) *
      qftMatrix N := by
  rfl

/-- Orthogonal projection onto the negative Fourier modes (`N / 2 < k < N`). -/
def negFourierProj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (qftMatrix N)ᴴ *
    (Matrix.diagonal fun k : Fin N ↦ if N / 2 < k.val ∧ k.val < N then 1 else 0) *
    qftMatrix N

theorem negFourierProj_def (N : ℕ) :
    negFourierProj N = (qftMatrix N)ᴴ *
      (Matrix.diagonal fun k : Fin N ↦ if N / 2 < k.val ∧ k.val < N then 1 else 0) *
      qftMatrix N := by
  rfl

/-- Orthogonal projection onto the nonzero non-Nyquist Fourier subspace. -/
def nonExceptionalProj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  posFourierProj N + negFourierProj N

theorem nonExceptionalProj_def (N : ℕ) :
    nonExceptionalProj N = posFourierProj N + negFourierProj N := by
  rfl

/-- On the full space, `U_H²` acts as `+I` on the DC and Nyquist subspace and as `-I` on the
nonzero non-Nyquist Fourier subspace. -/
theorem qhtMatrix_sq_eq {N : ℕ} (hN : 1 ≤ N) :
    qhtMatrix N ^ 2 = dcNyquistProj N - nonExceptionalProj N := by
  have hsq : qhtMatrix N ^ 2 =
      (qftMatrix N)ᴴ * (qhtDiagMatrix N * qhtDiagMatrix N) * qftMatrix N := by
    rw [sq, qhtMatrix_def]
    calc (qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N *
          ((qftMatrix N)ᴴ * qhtDiagMatrix N * qftMatrix N)
        = (qftMatrix N)ᴴ * qhtDiagMatrix N * (qftMatrix N * (qftMatrix N)ᴴ) *
            qhtDiagMatrix N * qftMatrix N := by simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * (qhtDiagMatrix N * qhtDiagMatrix N) * qftMatrix N := by
            rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hsq, nonExceptionalProj_def, dcNyquistProj_def, posFourierProj_def, negFourierProj_def]
  have hdiag : qhtDiagMatrix N * qhtDiagMatrix N =
      (Matrix.diagonal fun k : Fin N ↦ if k.val = 0 ∨ k.val = N / 2 then (1 : ℂ) else 0) -
        ((Matrix.diagonal fun k : Fin N ↦ if 1 ≤ k.val ∧ k.val < N / 2 then (1 : ℂ) else 0) +
          (Matrix.diagonal fun k : Fin N ↦ if N / 2 < k.val ∧ k.val < N then (1 : ℂ) else 0)) := by
    rw [qhtDiagMatrix_def, diagonal_mul_diagonal]
    ext k j
    by_cases hkj : k = j
    · subst hkj
      simp only [diagonal_apply_eq, Matrix.sub_apply, Matrix.add_apply]
      have hklt : k.val < N := k.isLt
      by_cases hk0 : k.val = 0
      · have hp : qhtPhaseMask N k.val = 1 := hk0 ▸ qhtPhaseMask_zero N
        rw [hp]
        split_ifs <;> first | omega | norm_num
      · by_cases hkpos : k.val < N / 2
        · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
          rw [qhtPhaseMask_pos hk1 hkpos]
          split_ifs <;> first | omega | (ring_nf; simp [Complex.I_sq])
        · by_cases hkhalf : k.val = N / 2
          · have hN2 : 2 ≤ N := by omega
            have hp : qhtPhaseMask N k.val = 1 := hkhalf ▸ qhtPhaseMask_half hN2
            rw [hp]
            split_ifs <;> first | omega | norm_num
          · have hkneg : N / 2 < k.val := by omega
            rw [qhtPhaseMask_neg hkneg hklt]
            split_ifs <;> first | omega | (ring_nf; simp [Complex.I_sq])
    · simp [hkj]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]

/-- The projections `dcNyquistProj`, `posFourierProj`, `negFourierProj` sum to `1`. -/
theorem dcNyquistProj_add_nonExceptionalProj {N : ℕ} (hN : 1 ≤ N) :
    dcNyquistProj N + nonExceptionalProj N = 1 := by
  rw [nonExceptionalProj_def, dcNyquistProj_def, posFourierProj_def, negFourierProj_def,
    ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
  have hdiag :
      (Matrix.diagonal fun k : Fin N ↦ if k.val = 0 ∨ k.val = N / 2 then (1 : ℂ) else 0) +
        ((Matrix.diagonal fun k : Fin N ↦ if 1 ≤ k.val ∧ k.val < N / 2 then (1 : ℂ) else 0) +
          (Matrix.diagonal fun k : Fin N ↦ if N / 2 < k.val ∧ k.val < N then (1 : ℂ) else 0)) =
        1 := by
    ext k j
    by_cases hkj : k = j
    · subst hkj
      simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq]
      have hklt : k.val < N := k.isLt
      split_ifs <;> first | omega | norm_num
    · simp [hkj]
  rw [hdiag, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]

/-- Orthogonality of `dcNyquistProj` and `nonExceptionalProj`. -/
theorem dcNyquistProj_mul_nonExceptionalProj {N : ℕ} (hN : 1 ≤ N) :
    dcNyquistProj N * nonExceptionalProj N = 0 := by
  rw [nonExceptionalProj_def, dcNyquistProj_def, posFourierProj_def, negFourierProj_def,
    Matrix.mul_add]
  have hzero (P Q : Fin N → ℂ) (hPQ : ∀ k, P k * Q k = 0) :
      ((qftMatrix N)ᴴ * Matrix.diagonal P * qftMatrix N) *
        ((qftMatrix N)ᴴ * Matrix.diagonal Q * qftMatrix N) = 0 := by
    calc _ = (qftMatrix N)ᴴ * Matrix.diagonal P * (qftMatrix N * (qftMatrix N)ᴴ) *
              Matrix.diagonal Q * qftMatrix N := by simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * (Matrix.diagonal P * Matrix.diagonal Q) * qftMatrix N := by
            rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            have hd : Matrix.diagonal P * Matrix.diagonal Q = 0 := by
              rw [diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij; simp [hPQ i]
              · simp [hij]
            rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  rw [hzero, hzero, add_zero]
  · intro k; split_ifs <;> simp_all; omega
  · intro k; split_ifs <;> simp_all; omega

/-- If `v` lies in the DC/Nyquist Fourier subspace (`dcNyquistProj N *ᵥ v = v`), then
`U_H² v = v`. -/
theorem qhtMatrix_sq_mulVec_of_dcNyquist {N : ℕ} (hN : 1 ≤ N) {v : Fin N → ℂ}
    (hv : dcNyquistProj N *ᵥ v = v) :
    (qhtMatrix N ^ 2) *ᵥ v = v := by
  have hsum : dcNyquistProj N *ᵥ v + nonExceptionalProj N *ᵥ v = v := by
    rw [← Matrix.add_mulVec, dcNyquistProj_add_nonExceptionalProj hN, Matrix.one_mulVec]
  have hne0 : nonExceptionalProj N *ᵥ v = 0 := by
    calc nonExceptionalProj N *ᵥ v = v - dcNyquistProj N *ᵥ v := eq_sub_of_add_eq' hsum
      _ = 0 := by rw [hv, sub_self]
  rw [qhtMatrix_sq_eq hN, Matrix.sub_mulVec, hv, hne0, sub_zero]

/-- If `v` lies in the nonzero non-Nyquist Fourier subspace (`nonExceptionalProj N *ᵥ v = v`),
then `U_H² v = -v`. -/
theorem qhtMatrix_sq_mulVec_of_nonExceptional {N : ℕ} (hN : 1 ≤ N) {v : Fin N → ℂ}
    (hv : nonExceptionalProj N *ᵥ v = v) :
    (qhtMatrix N ^ 2) *ᵥ v = -v := by
  have hsum : dcNyquistProj N *ᵥ v + nonExceptionalProj N *ᵥ v = v := by
    rw [← Matrix.add_mulVec, dcNyquistProj_add_nonExceptionalProj hN, Matrix.one_mulVec]
  have hdc0 : dcNyquistProj N *ᵥ v = 0 := by
    calc dcNyquistProj N *ᵥ v = v - nonExceptionalProj N *ᵥ v := eq_sub_of_add_eq hsum
      _ = 0 := by rw [hv, sub_self]
  rw [qhtMatrix_sq_eq hN, Matrix.sub_mulVec, hdc0, hv, zero_sub]

/-- For every `N ≥ 1`, `U_H² ≠ -I` because the DC mode (`k = 0`) is fixed by `U_H²`. -/
theorem qhtMatrix_sq_ne_neg_one {N : ℕ} (hN : 1 ≤ N) :
    qhtMatrix N ^ 2 ≠ -1 := by
  intro hneg
  let k0 : Fin N := ⟨0, hN⟩
  let e0 : Fin N → ℂ := Pi.single k0 1
  let v : Fin N → ℂ := (qftMatrix N)ᴴ *ᵥ e0
  have hFv : qftMatrix N *ᵥ v = e0 := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, qftMatrix_mul_conjTranspose_self hN, Matrix.one_mulVec]
  have hdc : dcNyquistProj N *ᵥ v = v := by
    rw [dcNyquistProj_def, ← Matrix.mulVec_mulVec, hFv, ← Matrix.mulVec_mulVec]
    have hdiag : (Matrix.diagonal fun k : Fin N ↦
        if k.val = 0 ∨ k.val = N / 2 then (1 : ℂ) else 0) *ᵥ e0 = e0 := by
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = k0
      · subst hj; simp [k0, e0]
      · simp [e0, hj]
    rw [hdiag]
  have hsqv := qhtMatrix_sq_mulVec_of_dcNyquist hN hdc
  rw [hneg, Matrix.neg_mulVec, Matrix.one_mulVec] at hsqv
  have hv0 : v = 0 := by
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      nth_rw 2 [← hsqv]
      exact add_neg_cancel v
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have he0 : e0 = 0 := by
    rw [← hFv, hv0, Matrix.mulVec_zero]
  have h1 : e0 k0 = 0 := congrFun he0 k0
  simp [e0] at h1

/-- `U_H⁴ = I` for all `N ≥ 1`. -/
theorem qhtMatrix_pow_four {N : ℕ} (hN : 1 ≤ N) :
    qhtMatrix N ^ 4 = 1 := by
  have h4 : qhtMatrix N ^ 4 = (qhtMatrix N ^ 2) * (qhtMatrix N ^ 2) := by
    rw [← pow_add]
  rw [h4, qhtMatrix_sq_eq hN]
  have h1 : dcNyquistProj N * dcNyquistProj N = dcNyquistProj N := by
    let D : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal fun k : Fin N ↦ if k.val = 0 ∨ k.val = N / 2 then 1 else 0
    have hDdef : dcNyquistProj N = (qftMatrix N)ᴴ * D * qftMatrix N := dcNyquistProj_def N
    rw [hDdef]
    calc (qftMatrix N)ᴴ * D * qftMatrix N * ((qftMatrix N)ᴴ * D * qftMatrix N)
        = (qftMatrix N)ᴴ * D * (qftMatrix N * (qftMatrix N)ᴴ) * D * qftMatrix N := by
            simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * (D * D) * qftMatrix N := by
            rw [qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (qftMatrix N)ᴴ * D * qftMatrix N := by
            have hDD : D * D = D := by
              dsimp only [D]
              rw [diagonal_mul_diagonal]
              ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
            rw [hDD]
  have h2 : nonExceptionalProj N * nonExceptionalProj N = nonExceptionalProj N := by
    have hsum := dcNyquistProj_add_nonExceptionalProj hN
    have hmul : (dcNyquistProj N + nonExceptionalProj N) * nonExceptionalProj N =
        nonExceptionalProj N := by
      rw [hsum, Matrix.one_mul]
    rw [Matrix.add_mul, dcNyquistProj_mul_nonExceptionalProj hN, zero_add] at hmul
    exact hmul
  have h3 : nonExceptionalProj N * dcNyquistProj N = 0 := by
    have hsum := dcNyquistProj_add_nonExceptionalProj hN
    have hmul : (dcNyquistProj N + nonExceptionalProj N) * dcNyquistProj N =
        dcNyquistProj N := by
      rw [hsum, Matrix.one_mul]
    rw [Matrix.add_mul, h1, add_eq_left] at hmul
    exact hmul
  calc (dcNyquistProj N - nonExceptionalProj N) * (dcNyquistProj N - nonExceptionalProj N)
      = dcNyquistProj N * dcNyquistProj N - dcNyquistProj N * nonExceptionalProj N -
          nonExceptionalProj N * dcNyquistProj N +
          nonExceptionalProj N * nonExceptionalProj N := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        abel
    _ = dcNyquistProj N + nonExceptionalProj N := by
        rw [h1, h2, h3, dcNyquistProj_mul_nonExceptionalProj hN, sub_zero, sub_zero]
    _ = 1 := dcNyquistProj_add_nonExceptionalProj hN

/-- Steganographic embedding unitary `V_α(ε) = exp(α ε G_H)`. -/
def stegoEmbedding (N : ℕ) (α ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ((α * ε : ℝ) • qhtGenerator N)

theorem stegoEmbedding_def (N : ℕ) (α ε : ℝ) :
    stegoEmbedding N α ε = NormedSpace.exp ((α * ε : ℝ) • qhtGenerator N) := by
  rfl

/-- `V_α(ε) = exp(-i α ε K_H)` where `K_H = i G_H` is the Hermitian QHT observable. -/
theorem stegoEmbedding_eq_exp_observable (N : ℕ) (α ε : ℝ) :
    stegoEmbedding N α ε =
      NormedSpace.exp ((-Complex.I * ((α * ε : ℝ) : ℂ)) • qhtObservable N) := by
  rw [stegoEmbedding_def, qhtObservable_def, smul_smul]
  congr 1
  have hcoe : ((α * ε : ℝ) : ℂ) • qhtGenerator N = (α * ε : ℝ) • qhtGenerator N := rfl
  calc ((α * ε : ℝ) • qhtGenerator N)
      = ((α * ε : ℝ) : ℂ) • qhtGenerator N := hcoe.symm
    _ = ((-Complex.I * ((α * ε : ℝ) : ℂ)) * Complex.I) • qhtGenerator N := by
          congr 1
          ring_nf
          rw [Complex.I_sq]
          ring

/-- `V_α(ε)† = V_{-α}(ε)`. -/
theorem stegoEmbedding_conjTranspose (N : ℕ) (α ε : ℝ) :
    (stegoEmbedding N α ε)ᴴ = stegoEmbedding N (-α) ε := by
  rw [stegoEmbedding_def, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial,
    qhtGenerator_conjTranspose, smul_neg, ← neg_smul, ← neg_mul, ← stegoEmbedding_def]

/-- `V_α(ε₁) * V_α(ε₂) = V_α(ε₁ + ε₂)`. -/
theorem stegoEmbedding_mul_stegoEmbedding (N : ℕ) (α ε₁ ε₂ : ℝ) :
    stegoEmbedding N α ε₁ * stegoEmbedding N α ε₂ = stegoEmbedding N α (ε₁ + ε₂) := by
  rw [stegoEmbedding_def, stegoEmbedding_def, stegoEmbedding_def]
  have hcomm : Commute ((α * ε₁ : ℝ) • qhtGenerator N) ((α * ε₂ : ℝ) • qhtGenerator N) :=
    (Commute.refl (qhtGenerator N)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, ← mul_add]

@[simp]
theorem stegoEmbedding_zero_strength (N : ℕ) (α : ℝ) :
    stegoEmbedding N α 0 = 1 := by
  simp [stegoEmbedding_def]

/-- For every real `α` and `ε`, `V_α(ε)` is unitary (`V_α(ε) ∈ Matrix.unitaryGroup (Fin N) ℂ`). -/
theorem stegoEmbedding_mem_unitaryGroup (N : ℕ) (α ε : ℝ) :
    stegoEmbedding N α ε ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, stegoEmbedding_conjTranspose,
    stegoEmbedding_def, stegoEmbedding_def]
  have hcomm : Commute ((α * ε : ℝ) • qhtGenerator N) ((-α * ε : ℝ) • qhtGenerator N) :=
    (Commute.refl (qhtGenerator N)).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_mul, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero]

/-- In the Fourier basis, `V_α(ε)` is diagonal with entries `exp(α ε a_k)`. -/
theorem qftMatrix_mul_stegoEmbedding {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ) :
    qftMatrix N * stegoEmbedding N α ε * (qftMatrix N)ᴴ =
      Matrix.diagonal fun k : Fin N ↦
        Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val) := by
  have hdiag : (qftMatrix N) * ((α * ε : ℝ) • qhtGenerator N) * (qftMatrix N)ᴴ =
      Matrix.diagonal fun k : Fin N ↦ ((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val := by
    rw [Matrix.mul_smul, Matrix.smul_mul, qhtGenerator_def]
    have hconj : qftMatrix N * ((qftMatrix N)ᴴ * qhtGeneratorDiag N * qftMatrix N) *
        (qftMatrix N)ᴴ = qhtGeneratorDiag N := by
      calc qftMatrix N * ((qftMatrix N)ᴴ * qhtGeneratorDiag N * qftMatrix N) * (qftMatrix N)ᴴ
          = (qftMatrix N * (qftMatrix N)ᴴ) * qhtGeneratorDiag N *
              (qftMatrix N * (qftMatrix N)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = qhtGeneratorDiag N := by
              rw [qftMatrix_mul_conjTranspose_self hN, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, qhtGeneratorDiag_def, ← diagonal_smul]
    rfl
  let F : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨qftMatrix N, (qftMatrix N)ᴴ, qftMatrix_mul_conjTranspose_self hN,
      qftMatrix_conjTranspose_mul_self hN⟩
  have hcexp := (Matrix.exp_units_conj F ((α * ε : ℝ) • qhtGenerator N)).symm
  have hF : (F : Matrix (Fin N) (Fin N) ℂ) = qftMatrix N := rfl
  have hFinv : ((F⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
      (qftMatrix N)ᴴ := rfl
  rw [stegoEmbedding_def]
  change (F : Matrix (Fin N) (Fin N) ℂ) * NormedSpace.exp ((α * ε : ℝ) • qhtGenerator N) *
      ((F⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
  rw [hcexp, hF, hFinv, hdiag, Matrix.exp_diagonal]
  congr 1
  ext k
  simp [← Complex.exp_eq_exp_ℂ]

/-- Fourier-coordinate action of `V_α(ε)`: `(F_N V_α(ε) |c⟩)_k = exp(α ε a_k) (F_N |c⟩)_k`. -/
theorem stegoEmbedding_fourier_coeff {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ)
    (c : EuclideanSpace ℂ (Fin N)) (k : Fin N) :
    ((qftMatrix N).toEuclideanLin ((stegoEmbedding N α ε).toEuclideanLin c)).ofLp k =
      Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val) *
        ((qftMatrix N).toEuclideanLin c).ofLp k := by
  have h1 : (qftMatrix N).toEuclideanLin ((stegoEmbedding N α ε).toEuclideanLin c) =
      ((qftMatrix N * stegoEmbedding N α ε * (qftMatrix N)ᴴ) * (qftMatrix N)).toEuclideanLin c := by
    rw [Matrix.mul_assoc (qftMatrix N * stegoEmbedding N α ε) (qftMatrix N)ᴴ (qftMatrix N),
      qftMatrix_conjTranspose_mul_self hN, Matrix.mul_one]
    change (Matrix.toLpLin 2 2 (qftMatrix N)) ((Matrix.toLpLin 2 2 (stegoEmbedding N α ε)) c) =
      Matrix.toLpLin 2 2 (qftMatrix N * stegoEmbedding N α ε) c
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [h1, qftMatrix_mul_stegoEmbedding hN α ε]
  change (Matrix.toLpLin 2 2 ((Matrix.diagonal fun j : Fin N ↦
    Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N j.val)) * qftMatrix N) c).ofLp k = _
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_apply]
  simp [Matrix.mulVec_diagonal]

/-- Stego state `|s⟩ = V_α(ε) |c⟩` in `EuclideanSpace ℂ (Fin N)`. -/
def stegoState (N : ℕ) (α ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  (stegoEmbedding N α ε).toEuclideanLin c

theorem stegoState_def (N : ℕ) (α ε : ℝ) (c : EuclideanSpace ℂ (Fin N)) :
    stegoState N α ε c = (stegoEmbedding N α ε).toEuclideanLin c := by
  rfl

/-- The steganographic embedding unitary preserves state normalization. -/
theorem isNormalizedState_stegoState {N : ℕ} (α ε : ℝ) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    QuantumInformation.IsNormalizedState (stegoState N α ε c) := by
  let U : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨stegoEmbedding N α ε, stegoEmbedding_mem_unitaryGroup N α ε⟩
  have hiso : (Matrix.UnitaryGroup.toLinearIsometryEquiv U) c = stegoState N α ε c := by
    rw [stegoState_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hiso]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).isNormalizedState_iff c |>.mpr hc

/-- Applying `stegoEmbedding N α ε` preserves inner products of vectors in
`EuclideanSpace ℂ (Fin N)`. -/
theorem inner_stegoState_stegoState (N : ℕ) (α ε : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    ⟪stegoState N α ε u, stegoState N α ε v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let U : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨stegoEmbedding N α ε, stegoEmbedding_mem_unitaryGroup N α ε⟩
  have hu : (Matrix.UnitaryGroup.toLinearIsometryEquiv U) u = stegoState N α ε u := by
    rw [stegoState_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hv : (Matrix.UnitaryGroup.toLinearIsometryEquiv U) v = stegoState N α ε v := by
    rw [stegoState_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hu, ← hv]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).inner_map_map u v

end FractionalGenerator

end Papers.arxiv_2609_07894
