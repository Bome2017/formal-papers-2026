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

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_07894.QHT

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Covertness and Disturbance Scaling under QHT Steganography

Formalizes Sections 4.1 and 4.2 of Nitin Jha and Abhishek Parakh, *A Novel Steganography
Scheme Using Quantum Hilbert Transform* (`arXiv:2609.07894v1`), proved under standard Lean
axioms.

## Main declarations

- `fourierBandWeightPos`, `fourierBandWeightNeg`, `fourierTotalWeight`,
  `fourierSignedWeight`, `expectationValue_qhtObservable`,
  `expectationValue_qhtObservable_sq`, `variance_qhtObservable`: Fourier spectral weights
  and `K_H` moments and variance.
- `pureStateFidelity_eq_quantumFidelity`, `inner_stegoState_eq_fourier`,
  `one_sub_pureStateFidelity_stegoState`, `abs_one_sub_pureStateFidelity_sub_variance_le`,
  `isBigO_one_sub_pureStateFidelity_sub_variance`: pure-state fidelity loss and `O(ε⁴)`
  bound.
- `traceDist_stego_cover_le`, `tendsto_traceDist_stego_cover_div_abs`,
  `tendsto_traceDist_stego_cover_div_abs_pos`, `fourQubitBalancedCover`,
  `exists_coverState_variance_pos_sixteen`: linear `Θ(|ε|)` trace distance on
  `Matrix.pureStateDensity` and `N = 16` witness.
- `whitenedStegoDensity`, `isDensityMatrix_whitenedStegoDensity`, `whitenedStegoDensity_neg`,
  `traceDist_whitenedStegoDensity_le`, `isBigO_traceDist_whitenedStegoDensity`: XOR-whitened
  stego ensemble cancelling first-order leakage to `O(ε²)`.
- `depolarizingChannel`, `depolarizingChannel_apply_of_trace_one`,
  `isQuantumChannel_depolarizingChannel`, `traceDist_depolarizingChannel`,
  `traceDist_depolarizing_true_eq`, `traceDist_depolarizing_true_le`,
  `traceDist_depolarizing_whitened_le`: global depolarizing CPTP channel and contraction
  bounds.

## Source correspondence

- `main.tex` (`arXiv:2609.07894v1`): §4.1 (`\label{Sec:setup}`,
  `main.tex:768-797`) and §4.2 (`\label{Sec:Numerical}`, `main.tex:821-860`,
  `main.tex:873-886`, Figs. 3, 5).

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_07894

/-! ### Section 1: Fourier-Band Spectral Weights and Observable Variance -/

section SpectralWeights

/-- Spectral weight of `c` on the positive QHT Fourier band `1 ≤ k < N / 2`. -/
def fourierBandWeightPos (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin N,
    if 1 ≤ k.val ∧ k.val < N / 2 then ‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 else 0

theorem fourierBandWeightPos_def (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    fourierBandWeightPos N c = ∑ k : Fin N, if 1 ≤ k.val ∧ k.val < N / 2
      then ‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 else 0 := by rfl

/-- Spectral weight of `c` on the negative QHT Fourier band `N / 2 < k < N`. -/
def fourierBandWeightNeg (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ k : Fin N,
    if N / 2 < k.val ∧ k.val < N then ‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 else 0

theorem fourierBandWeightNeg_def (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    fourierBandWeightNeg N c = ∑ k : Fin N, if N / 2 < k.val ∧ k.val < N
      then ‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 else 0 := by rfl

/-- Total spectral weight `p = w_+ + w_-` supported on nonzero non-Nyquist Fourier modes. -/
def fourierTotalWeight (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  fourierBandWeightPos N c + fourierBandWeightNeg N c

theorem fourierTotalWeight_def (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    fourierTotalWeight N c = fourierBandWeightPos N c + fourierBandWeightNeg N c := by rfl

/-- Signed spectral imbalance `d = w_+ - w_-` between positive and negative Fourier bands. -/
def fourierSignedWeight (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  fourierBandWeightPos N c - fourierBandWeightNeg N c

theorem fourierSignedWeight_def (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    fourierSignedWeight N c = fourierBandWeightPos N c - fourierBandWeightNeg N c := by rfl

/-- Nonnegativity of `fourierBandWeightPos`. -/
theorem fourierBandWeightPos_nonneg (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    0 ≤ fourierBandWeightPos N c := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity

/-- Nonnegativity of `fourierBandWeightNeg`. -/
theorem fourierBandWeightNeg_nonneg (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    0 ≤ fourierBandWeightNeg N c := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity

/-- Nonnegativity of `fourierTotalWeight`. -/
theorem fourierTotalWeight_nonneg (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    0 ≤ fourierTotalWeight N c :=
  add_nonneg (fourierBandWeightPos_nonneg N c) (fourierBandWeightNeg_nonneg N c)

/-- The signed spectral imbalance `|w_+ - w_-|` is bounded by the total band weight
`w_+ + w_-`. -/
theorem abs_fourierSignedWeight_le_fourierTotalWeight (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    |fourierSignedWeight N c| ≤ fourierTotalWeight N c := by
  rw [fourierSignedWeight_def, fourierTotalWeight_def]
  have hp := fourierBandWeightPos_nonneg N c; have hn := fourierBandWeightNeg_nonneg N c
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma qftMatrix_isometry_apply {N : ℕ} (hN : 1 ≤ N) (w : EuclideanSpace ℂ (Fin N)) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨qftMatrix N, qftMatrix_mem_unitaryGroup hN⟩) w = (qftMatrix N).toEuclideanLin w := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]

private lemma inner_qftMatrix_self {N : ℕ} (hN : 1 ≤ N) (u v : EuclideanSpace ℂ (Fin N)) :
    ⟪(qftMatrix N).toEuclideanLin u, (qftMatrix N).toEuclideanLin v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← qftMatrix_isometry_apply hN u, ← qftMatrix_isometry_apply hN v]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨qftMatrix N, qftMatrix_mem_unitaryGroup hN⟩).inner_map_map u v

private lemma norm_sq_qftMatrix_toEuclideanLin {N : ℕ} (hN : 1 ≤ N)
    (c : EuclideanSpace ℂ (Fin N)) : ‖(qftMatrix N).toEuclideanLin c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [← qftMatrix_isometry_apply hN c, (Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨qftMatrix N, qftMatrix_mem_unitaryGroup hN⟩).norm_map c]

/-- Total non-exceptional Fourier weight is bounded by `‖c‖²`. -/
theorem fourierTotalWeight_le_norm_sq {N : ℕ} (hN : 1 ≤ N) (c : EuclideanSpace ℂ (Fin N)) :
    fourierTotalWeight N c ≤ ‖c‖ ^ 2 := by
  rw [fourierTotalWeight_def, fourierBandWeightPos_def, fourierBandWeightNeg_def,
    ← Finset.sum_add_distrib, ← norm_sq_qftMatrix_toEuclideanLin hN c,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> first | omega | simp

/-- Total non-exceptional Fourier weight is at most `1` for any normalized state `c`. -/
theorem fourierTotalWeight_le_one {N : ℕ} (hN : 1 ≤ N) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) : fourierTotalWeight N c ≤ 1 :=
  (fourierTotalWeight_le_norm_sq hN c).trans_eq hc.norm_sq_eq_one

private lemma inner_conj_qft_diagonal {N : ℕ} (d : Fin N → ℂ) (c : EuclideanSpace ℂ (Fin N)) :
    ⟪c, ((qftMatrix N)ᴴ * Matrix.diagonal d * qftMatrix N).toEuclideanLin c⟫_ℂ =
      ∑ k : Fin N, d k * ((‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 : ℝ) : ℂ) := by
  rw [show ((qftMatrix N)ᴴ * Matrix.diagonal d * qftMatrix N).toEuclideanLin c =
      ((qftMatrix N)ᴴ).toEuclideanLin
        ((Matrix.diagonal d).toEuclideanLin ((qftMatrix N).toEuclideanLin c)) by
      change Matrix.toLpLin 2 2 _ c =
        Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ c))
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        LinearMap.comp_apply],
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((Matrix.diagonal d).toEuclideanLin ((qftMatrix N).toEuclideanLin c)).ofLp k =
      d k * ((qftMatrix N).toEuclideanLin c).ofLp k by
      change (Matrix.diagonal d *ᵥ ((qftMatrix N).toEuclideanLin c).ofLp) k = _
      rw [Matrix.mulVec_diagonal],
    RCLike.inner_apply', mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]

private lemma qhtObservableMask_eq_band (N : ℕ) (k : Fin N) :
    qhtObservableMask N k.val = (if 1 ≤ k.val ∧ k.val < N / 2 then (1 : ℝ) else 0) -
      (if N / 2 < k.val ∧ k.val < N then (1 : ℝ) else 0) := by
  have hklt : k.val < N := k.isLt
  rw [qhtObservableMask_def]
  split_ifs <;> first | omega | norm_num

/-- Expectation value of the Hermitian QHT observable `K_H` equals `d = w_+ - w_-`. -/
theorem expectationValue_qhtObservable {N : ℕ} (c : EuclideanSpace ℂ (Fin N)) :
    QuantumInformation.expectationValue (qhtObservable N).toEuclideanLin c =
      fourierSignedWeight N c := by
  rw [QuantumInformation.expectationValue_apply, qhtObservable_eq_conj, qhtObservableDiag_def,
    inner_conj_qft_diagonal, Complex.re_sum, fourierSignedWeight_def,
    fourierBandWeightPos_def, fourierBandWeightNeg_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, qhtObservableMask_eq_band]
  split_ifs <;> first | omega | ring

/-- Expectation value of `K_H²` equals the total non-exceptional Fourier weight
`p = w_+ + w_-`. -/
theorem expectationValue_qhtObservable_sq {N : ℕ} (hN : 1 ≤ N)
    (c : EuclideanSpace ℂ (Fin N)) :
    QuantumInformation.expectationValue ((qhtObservable N ^ 2).toEuclideanLin) c =
      fourierTotalWeight N c := by
  have hsq : qhtObservable N ^ 2 = (qftMatrix N)ᴴ * Matrix.diagonal
      (fun k : Fin N ↦ ((qhtObservableMask N k.val ^ 2 : ℝ) : ℂ)) * qftMatrix N := by
    rw [sq, qhtObservable_eq_conj,
      show (qftMatrix N)ᴴ * qhtObservableDiag N * qftMatrix N *
          ((qftMatrix N)ᴴ * qhtObservableDiag N * qftMatrix N) =
        (qftMatrix N)ᴴ * (qhtObservableDiag N * (qftMatrix N * (qftMatrix N)ᴴ) *
          qhtObservableDiag N) * qftMatrix N by simp only [Matrix.mul_assoc],
      qftMatrix_mul_conjTranspose_self hN, Matrix.mul_one]
    congr 2; rw [qhtObservableDiag_def, diagonal_mul_diagonal]
    congr 1; ext k; push_cast; ring
  rw [QuantumInformation.expectationValue_apply, hsq, inner_conj_qft_diagonal, Complex.re_sum,
    fourierTotalWeight_def, fourierBandWeightPos_def, fourierBandWeightNeg_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, qhtObservableMask_eq_band]
  split_ifs <;> first | omega | ring

/-- For every normalized state `c`, `Var_c(K_H) = p - d²`. -/
theorem variance_qhtObservable {N : ℕ} (hN : 1 ≤ N) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    QuantumInformation.variance (qhtObservable N).toEuclideanLin c =
      fourierTotalWeight N c - fourierSignedWeight N c ^ 2 := by
  have hcomp : (qhtObservable N).toEuclideanLin ∘ₗ (qhtObservable N).toEuclideanLin =
      (qhtObservable N ^ 2).toEuclideanLin := by
    rw [sq]
    change Matrix.toLpLin 2 2 _ ∘ₗ Matrix.toLpLin 2 2 _ = Matrix.toLpLin 2 2 (_ * _)
    rw [← Matrix.toLpLin_mul_same]
  rw [hc.variance_eq_expectationValue_comp_self_sub_sq
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_qhtObservable N)),
    hcomp, expectationValue_qhtObservable_sq hN, expectationValue_qhtObservable]

end SpectralWeights

/-! ### Section 2: Pure-State Fidelity Loss Scaling -/

section PureStateFidelityScaling

private lemma pureStateDensity_eq_vecMulVec {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N)) :
    Matrix.pureStateDensity ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
  ext i j
  simp [Matrix.pureStateDensity_apply, Matrix.vecMulVec_apply]

private lemma star_dotProduct_eq_inner {N : ℕ} (u v : EuclideanSpace ℂ (Fin N)) :
    star u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℂ := by
  rw [dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.inner_apply', Complex.star_def]

/-- Pure-state fidelity `|⟨u, v⟩|²` coincides with Uhlmann–Jozsa quantum fidelity of rank-one
density matrices `|u⟩⟨u|` and `|v⟩⟨v|`. -/
theorem pureStateFidelity_eq_quantumFidelity {N : ℕ} {u v : EuclideanSpace ℂ (Fin N)}
    (hu : QuantumInformation.IsNormalizedState u)
    (hv : QuantumInformation.IsNormalizedState v) :
    QuantumInformation.pureStateFidelity u v =
      Matrix.quantumFidelity (Matrix.pureStateDensity u) (Matrix.pureStateDensity v) := by
  rw [pureStateDensity_eq_vecMulVec, pureStateDensity_eq_vecMulVec,
    Matrix.quantumFidelity_vecMulVec
      (by rw [← EuclideanSpace.norm_sq_eq u, hu.norm_sq_eq_one])
      (by rw [← EuclideanSpace.norm_sq_eq v, hv.norm_sq_eq_one]),
    star_dotProduct_eq_inner, QuantumInformation.pureStateFidelity_def]

private lemma cexp_real_mul_negI (θ : ℝ) :
    Complex.exp ((θ : ℂ) * (-Complex.I)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  rw [show (θ : ℂ) * (-Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_real_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_qhtGeneratorMask_decomp (N : ℕ) (θ : ℝ) (k : Fin N) :
    Complex.exp ((θ : ℂ) * qhtGeneratorMask N k.val) =
      1 + ((Real.cos θ - 1 : ℝ) : ℂ) *
          (((if 1 ≤ k.val ∧ k.val < N / 2 then (1 : ℝ) else 0) +
            (if N / 2 < k.val ∧ k.val < N then (1 : ℝ) else 0) : ℝ) : ℂ) -
        Complex.I * ((Real.sin θ : ℝ) : ℂ) *
          (((if 1 ≤ k.val ∧ k.val < N / 2 then (1 : ℝ) else 0) -
            (if N / 2 < k.val ∧ k.val < N then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  have hklt : k.val < N := k.isLt
  by_cases hk0 : k.val = 0
  · rw [hk0, qhtGeneratorMask_zero]; split_ifs <;> first | omega | simp
  · by_cases hkpos : 1 ≤ k.val ∧ k.val < N / 2
    · rw [qhtGeneratorMask_pos hkpos.1 hkpos.2, cexp_real_mul_negI]
      split_ifs <;> first | omega | (push_cast; ring)
    · by_cases hkhalf : k.val = N / 2
      · rw [hkhalf, qhtGeneratorMask_half (by omega)]; split_ifs <;> first | omega | simp
      · have hn : N / 2 < k.val ∧ k.val < N := by omega
        rw [qhtGeneratorMask_neg hn.1 hn.2, cexp_real_mul_I]; split_ifs; push_cast; ring

/-- Exact Fourier-band overlap `⟨c, V_α(ε) c⟩ = (1 - p + p cos(αε)) - i d sin(αε)`. -/
theorem inner_stegoState_eq_fourier {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    ⟪c, stegoState N α ε c⟫_ℂ =
      ((1 - fourierTotalWeight N c + fourierTotalWeight N c * Real.cos (α * ε) : ℝ) : ℂ) -
        Complex.I * ((fourierSignedWeight N c * Real.sin (α * ε) : ℝ) : ℂ) := by
  let ch : EuclideanSpace ℂ (Fin N) := (qftMatrix N).toEuclideanLin c
  have hinner : ⟪c, stegoState N α ε c⟫_ℂ = ∑ k : Fin N,
      Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val) *
        ((‖ch.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_qftMatrix_self hN c (stegoState N α ε c), PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [stegoState_def, stegoEmbedding_fourier_coeff hN α ε c k, RCLike.inner_apply',
        mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hsum_c : (∑ k : Fin N, ((‖ch.ofLp k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast show (∑ k : Fin N, ‖ch.ofLp k‖ ^ 2) = 1 by
      change ∑ k : Fin N, ‖((qftMatrix N).toEuclideanLin c).ofLp k‖ ^ 2 = 1
      rw [← EuclideanSpace.norm_sq_eq, norm_sq_qftMatrix_toEuclideanLin hN c,
        hc.norm_sq_eq_one]
  rw [hinner]
  simp_rw [cexp_qhtGeneratorMask_decomp N (α * ε), sub_mul, add_mul, one_mul, mul_assoc]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hband {P : Fin N → Prop} [DecidablePred P] :
      (∑ k : Fin N, (((if P k then (1 : ℝ) else 0) : ℝ) : ℂ) *
          ((‖ch.ofLp k‖ ^ 2 : ℝ) : ℂ)) =
        ((∑ k : Fin N, if P k then ‖ch.ofLp k‖ ^ 2 else 0 : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  simp_rw [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hband]
  rw [hsum_c, ← fourierBandWeightPos_def, ← fourierBandWeightNeg_def,
    fourierTotalWeight_def, fourierSignedWeight_def]; push_cast; ring

/-- Exact trigonometric identity for pure-state fidelity loss under QHT-domain embedding:
`1 - F(|c⟩, V_α(ε)|c⟩) = 4 Var_c(K_H) sin²(αε/2) - 4 (p² - d²) sin⁴(αε/2)`. -/
theorem one_sub_pureStateFidelity_stegoState {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    1 - QuantumInformation.pureStateFidelity c (stegoState N α ε c) =
      4 * QuantumInformation.variance (qhtObservable N).toEuclideanLin c *
          Real.sin (α * ε / 2) ^ 2 -
        4 * (fourierTotalWeight N c ^ 2 - fourierSignedWeight N c ^ 2) *
          Real.sin (α * ε / 2) ^ 4 := by
  rw [QuantumInformation.pureStateFidelity_def, inner_stegoState_eq_fourier hN α ε hc,
    variance_qhtObservable hN hc]
  set p := fourierTotalWeight N c; set d := fourierSignedWeight N c
  have hnormsq : ‖((1 - p + p * Real.cos (α * ε) : ℝ) : ℂ) -
        Complex.I * ((d * Real.sin (α * ε) : ℝ) : ℂ)‖ ^ 2 =
      (1 - p + p * Real.cos (α * ε)) ^ 2 + (d * Real.sin (α * ε)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  rw [hnormsq, show Real.cos (α * ε) = 1 - 2 * Real.sin (α * ε / 2) ^ 2 by
      have h1 := Real.cos_two_mul' (α * ε / 2); have h2 := Real.cos_sq' (α * ε / 2)
      rw [show 2 * (α * ε / 2) = α * ε by ring] at h1; linarith,
    show Real.sin (α * ε) = 2 * Real.sin (α * ε / 2) * Real.cos (α * ε / 2) by
      simpa [show 2 * (α * ε / 2) = α * ε by ring] using Real.sin_two_mul (α * ε / 2)]
  calc 1 - ((1 - p + p * (1 - 2 * Real.sin (α * ε / 2) ^ 2)) ^ 2 +
        (d * (2 * Real.sin (α * ε / 2) * Real.cos (α * ε / 2))) ^ 2)
      = 1 - ((1 - 2 * p * Real.sin (α * ε / 2) ^ 2) ^ 2 + 4 * d ^ 2 *
          Real.sin (α * ε / 2) ^ 2 * (1 - Real.sin (α * ε / 2) ^ 2)) := by
        rw [← Real.cos_sq']; ring
    _ = 4 * (p - d ^ 2) * Real.sin (α * ε / 2) ^ 2 -
          4 * (p ^ 2 - d ^ 2) * Real.sin (α * ε / 2) ^ 4 := by ring

/-- Explicit global remainder bound for quadratic fidelity disturbance scaling:
`|(1 - F(|c⟩, V_α(ε)|c⟩)) - Var_c(K_H) (αε)²| ≤ (1 / 3) (αε)⁴`. -/
theorem abs_one_sub_pureStateFidelity_sub_variance_le {N : ℕ} (hN : 1 ≤ N)
    (α ε : ℝ) {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    |1 - QuantumInformation.pureStateFidelity c (stegoState N α ε c) -
        QuantumInformation.variance (qhtObservable N).toEuclideanLin c * (α * ε) ^ 2| ≤
      (1 / 3 : ℝ) * (α * ε) ^ 4 := by
  rw [one_sub_pureStateFidelity_stegoState hN α ε hc]
  have hVeq := variance_qhtObservable hN hc
  set V := QuantumInformation.variance (qhtObservable N).toEuclideanLin c
  set p := fourierTotalWeight N c; set d := fourierSignedWeight N c; set x := α * ε / 2
  have hp0 : 0 ≤ p := fourierTotalWeight_nonneg N c
  have hp1 : p ≤ 1 := fourierTotalWeight_le_one hN hc
  have hdsq : d ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg d)
      (abs_fourierSignedWeight_le_fourierTotalWeight N c) 2
  have hV0 : 0 ≤ V := QuantumInformation.variance_nonneg _ _
  have hV1 : V ≤ 1 := by linarith [sq_nonneg d]
  have hpd0 : 0 ≤ p ^ 2 - d ^ 2 := sub_nonneg.mpr hdsq
  have hpd1 : p ^ 2 - d ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
  have hsq_diff : |Real.sin x ^ 2 - x ^ 2| ≤ x ^ 4 / 3 := by
    rw [show Real.sin x ^ 2 - x ^ 2 = (Real.sin x - x) * (Real.sin x + x) by ring, abs_mul]
    calc |Real.sin x - x| * |Real.sin x + x|
        ≤ (|x| ^ 3 / 6) * (2 * |x|) := mul_le_mul
            (by simpa [abs_sub_comm] using Real.abs_sub_sin_le x)
            ((abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := x)]))
            (abs_nonneg _) (by positivity)
      _ = (|x| ^ 2) ^ 2 / 3 := by ring
      _ = x ^ 4 / 3 := by rw [sq_abs]; ring
  have hsin4 : Real.sin x ^ 4 ≤ x ^ 4 :=
    (by calc Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 := by ring
        _ ≤ (x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) Real.sin_sq_le_sq 2
        _ = x ^ 4 := by ring)
  have hsin4_nn : 0 ≤ Real.sin x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  rw [show 4 * V * Real.sin x ^ 2 - 4 * (p ^ 2 - d ^ 2) * Real.sin x ^ 4 -
        V * (α * ε) ^ 2 =
      4 * V * (Real.sin x ^ 2 - x ^ 2) - 4 * (p ^ 2 - d ^ 2) * Real.sin x ^ 4 by
      dsimp [x]; ring]
  calc |4 * V * (Real.sin x ^ 2 - x ^ 2) - 4 * (p ^ 2 - d ^ 2) * Real.sin x ^ 4|
      ≤ |4 * V * (Real.sin x ^ 2 - x ^ 2)| +
          |4 * (p ^ 2 - d ^ 2) * Real.sin x ^ 4| := abs_sub _ _
    _ = 4 * V * |Real.sin x ^ 2 - x ^ 2| + 4 * (p ^ 2 - d ^ 2) * Real.sin x ^ 4 := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hV0,
          abs_of_nonneg hpd0, abs_of_nonneg hsin4_nn]
    _ ≤ 4 * 1 * (x ^ 4 / 3) + 4 * 1 * x ^ 4 := add_le_add
        (mul_le_mul (by linarith) hsq_diff (abs_nonneg _) (by positivity))
        (mul_le_mul (by linarith) hsin4 hsin4_nn (by positivity))
    _ = (1 / 3 : ℝ) * (α * ε) ^ 4 := by dsimp [x]; ring

/-- Asymptotic quadratic fidelity-loss expansion:
`1 - F(|c⟩, V_α(ε)|c⟩) - Var_c(K_H) (αε)² = O(ε⁴)` as `ε → 0`. -/
theorem isBigO_one_sub_pureStateFidelity_sub_variance {N : ℕ} (hN : 1 ≤ N)
    (α : ℝ) {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    (fun ε : ℝ ↦ 1 - QuantumInformation.pureStateFidelity c (stegoState N α ε c) -
        QuantumInformation.variance (qhtObservable N).toEuclideanLin c * (α * ε) ^ 2) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 4) := by
  refine Asymptotics.IsBigO.of_bound ((1 / 3 : ℝ) * α ^ 4) (Eventually.of_forall fun ε ↦ ?_)
  have hnn : (0 : ℝ) ≤ ε ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (abs_one_sub_pureStateFidelity_sub_variance_le hN α ε hc).trans_eq (by ring)

end PureStateFidelityScaling

/-! ### Section 3: Side-Informed vs. Whitened Trace-Distance Scaling -/

section TraceDistanceScaling

/-- For a side-informed warden knowing the embedding sign `α`, the pure-state trace distance
between stego and cover states satisfies `T(|s⟩⟨s|, |c⟩⟨c|) ≤ |α ε|`. -/
theorem traceDist_stego_cover_le {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    Matrix.traceDist (Matrix.pureStateDensity (stegoState N α ε c))
        (Matrix.pureStateDensity c) ≤ |α * ε| := by
  have hs := isNormalizedState_stegoState α ε hc
  rw [pureStateDensity_eq_vecMulVec, pureStateDensity_eq_vecMulVec,
    Matrix.traceDist_vecMulVec
      (by rw [← EuclideanSpace.norm_sq_eq (stegoState N α ε c), hs.norm_sq_eq_one])
      (by rw [← EuclideanSpace.norm_sq_eq c, hc.norm_sq_eq_one]),
    star_dotProduct_eq_inner, norm_inner_symm, ← QuantumInformation.pureStateFidelity_def,
    one_sub_pureStateFidelity_stegoState hN α ε hc]
  have hp1 : fourierTotalWeight N c ≤ 1 := fourierTotalWeight_le_one hN hc
  have hV1 : QuantumInformation.variance (qhtObservable N).toEuclideanLin c ≤ 1 := by
    rw [variance_qhtObservable hN hc]; linarith [sq_nonneg (fourierSignedWeight N c)]
  have hpd0 : 0 ≤ fourierTotalWeight N c ^ 2 - fourierSignedWeight N c ^ 2 := by
    rw [sub_nonneg, ← sq_abs (fourierSignedWeight N c)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_fourierSignedWeight_le_fourierTotalWeight N c) 2
  have h4 : 4 * QuantumInformation.variance (qhtObservable N).toEuclideanLin c *
        Real.sin (α * ε / 2) ^ 2 ≤ 4 * 1 * (α * ε / 2) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hV1 (by norm_num)) Real.sin_sq_le_sq
      (sq_nonneg _) (by positivity)
  have hneg : 0 ≤ 4 * (fourierTotalWeight N c ^ 2 - fourierSignedWeight N c ^ 2) *
      Real.sin (α * ε / 2) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq_eq_abs (α * ε))

/-- Exact small-`ε` linear trace-distance rate for a side-informed warden:
`T(|s⟩⟨s|, |c⟩⟨c|) / |ε| → |α| √Var_c(K_H)` as `ε → 0`, `ε ≠ 0`. -/
theorem tendsto_traceDist_stego_cover_div_abs {N : ℕ} (hN : 1 ≤ N) (α : ℝ)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    Tendsto (fun ε : ℝ ↦ Matrix.traceDist (Matrix.pureStateDensity (stegoState N α ε c))
          (Matrix.pureStateDensity c) / |ε|)
      (𝓝[≠] 0)
      (𝓝 (|α| * √(QuantumInformation.variance (qhtObservable N).toEuclideanLin c))) := by
  set V := QuantumInformation.variance (qhtObservable N).toEuclideanLin c
  have hratio : Tendsto (fun ε : ℝ ↦
        (1 - QuantumInformation.pureStateFidelity c (stegoState N α ε c)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (V * α ^ 2)) := by
    have hbound : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
        ‖(1 - QuantumInformation.pureStateFidelity c (stegoState N α ε c)) / ε ^ 2 -
            V * α ^ 2‖ ≤ ((1 / 3 : ℝ) * α ^ 4) * ε ^ 2 := by
      refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
      rw [Real.norm_eq_abs, show (1 - QuantumInformation.pureStateFidelity c
            (stegoState N α ε c)) / ε ^ 2 - V * α ^ 2 =
          (1 - QuantumInformation.pureStateFidelity c
            (stegoState N α ε c) - V * (α * ε) ^ 2) / ε ^ 2 by
          rw [← mul_div_cancel_right₀ (V * α ^ 2) hε2, ← sub_div]; congr 1; ring,
        abs_div, abs_of_nonneg (sq_nonneg ε)]
      exact (div_le_div_of_nonneg_right (abs_one_sub_pureStateFidelity_sub_variance_le
        hN α ε hc) (sq_nonneg ε)).trans_eq (by rw [show (1 / 3 : ℝ) * (α * ε) ^ 4 =
          ((1 / 3 : ℝ) * α ^ 4 * ε ^ 2) * ε ^ 2 by ring, mul_div_cancel_right₀ _ hε2])
    have hc0 : Continuous (fun ε : ℝ ↦ ((1 / 3 : ℝ) * α ^ 4) * ε ^ 2) := by fun_prop
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using (hc0.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)))
  have hsqrt := (Real.continuous_sqrt.tendsto (V * α ^ 2)).comp hratio
  rw [show √(V * α ^ 2) = |α| * √V by
    rw [mul_comm, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]] at hsqrt
  refine hsqrt.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
  have hs := isNormalizedState_stegoState α ε hc
  dsimp only [Function.comp_apply]
  rw [pureStateDensity_eq_vecMulVec, pureStateDensity_eq_vecMulVec,
    Matrix.traceDist_vecMulVec
      (by rw [← EuclideanSpace.norm_sq_eq (stegoState N α ε c), hs.norm_sq_eq_one])
      (by rw [← EuclideanSpace.norm_sq_eq c, hc.norm_sq_eq_one]),
    star_dotProduct_eq_inner, norm_inner_symm, ← QuantumInformation.pureStateFidelity_def,
    Real.sqrt_div (sub_nonneg.mpr (QuantumInformation.pureStateFidelity_le_one hc hs)),
    Real.sqrt_sq_eq_abs]

/-- Non-degenerate linear trace-distance scaling (`Θ(|ε|)`): when `α ≠ 0` and
`0 < Var_c(K_H)`, the limiting trace-distance slope `|α| √Var_c(K_H)` is strictly positive. -/
theorem tendsto_traceDist_stego_cover_div_abs_pos {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : α ≠ 0)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c)
    (hvar : 0 < QuantumInformation.variance (qhtObservable N).toEuclideanLin c) :
    0 < |α| * √(QuantumInformation.variance (qhtObservable N).toEuclideanLin c) ∧
      Tendsto (fun ε : ℝ ↦ Matrix.traceDist (Matrix.pureStateDensity (stegoState N α ε c))
            (Matrix.pureStateDensity c) / |ε|)
        (𝓝[≠] 0)
        (𝓝 (|α| * √(QuantumInformation.variance (qhtObservable N).toEuclideanLin c))) :=
  ⟨mul_pos (abs_pos.mpr hα) (Real.sqrt_pos.mpr hvar),
    tendsto_traceDist_stego_cover_div_abs hN α hc⟩

/-- Concrete `4`-qubit (`N = 16`) cover state `(e₁ + e₉) / √2` in the Fourier basis, balancing
equal weight across positive (`k = 1`) and negative (`k = 9`) QHT frequency bands. -/
def fourQubitBalancedCover : EuclideanSpace ℂ (Fin 16) :=
  ((qftMatrix 16)ᴴ).toEuclideanLin
    (WithLp.toLp 2 fun k : Fin 16 ↦ if k.val = 1 ∨ k.val = 9 then (((√2)⁻¹ : ℝ) : ℂ) else 0)

theorem fourQubitBalancedCover_def :
    fourQubitBalancedCover = ((qftMatrix 16)ᴴ).toEuclideanLin (WithLp.toLp 2 fun k : Fin 16 ↦
      if k.val = 1 ∨ k.val = 9 then (((√2)⁻¹ : ℝ) : ℂ) else 0) := by rfl

private lemma qftMatrix_fourQubitBalancedCover :
    (qftMatrix 16).toEuclideanLin fourQubitBalancedCover = WithLp.toLp 2 fun k : Fin 16 ↦
      if k.val = 1 ∨ k.val = 9 then (((√2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [fourQubitBalancedCover_def]
  change (Matrix.toLpLin 2 2 (qftMatrix 16)) (Matrix.toLpLin 2 2 (qftMatrix 16)ᴴ _) = _
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    qftMatrix_mul_conjTranspose_self (by norm_num : 1 ≤ 16)]
  simp

private lemma norm_sq_balanced_entry (k : Fin 16) :
    ‖(if k.val = 1 ∨ k.val = 9 then (((√2)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
      if k.val = 1 ∨ k.val = 9 then (1 / 2 : ℝ) else 0 := by
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt zero_le_two]; norm_num
  · simp

/-- `fourQubitBalancedCover` is a normalized `4`-qubit quantum state. -/
theorem isNormalizedState_fourQubitBalancedCover :
    QuantumInformation.IsNormalizedState fourQubitBalancedCover := by
  rw [QuantumInformation.isNormalizedState_iff]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← norm_sq_qftMatrix_toEuclideanLin (by norm_num : 1 ≤ 16),
    qftMatrix_fourQubitBalancedCover, EuclideanSpace.norm_sq_eq]
  simp only [norm_sq_balanced_entry]; norm_num [Fin.sum_univ_succ]

private lemma sum_balanced_filter {P : Fin 16 → Prop} [DecidablePred P] (k0 : Fin 16)
    (hk0 : ∀ k : Fin 16, (P k ∧ (k.val = 1 ∨ k.val = 9)) ↔ k = k0) :
    (∑ k : Fin 16, if P k then ‖(WithLp.toLp 2 (fun j : Fin 16 ↦
        if j.val = 1 ∨ j.val = 9 then (((√2)⁻¹ : ℝ) : ℂ) else 0)).ofLp k‖ ^ 2 else 0) =
      1 / 2 := by
  simp only [norm_sq_balanced_entry]
  rw [Finset.sum_eq_single k0]
  · have h := (hk0 k0).mpr rfl; simp [h.1, h.2]
  · intro k _ hne; split_ifs with hP h19
    · exact absurd ((hk0 k).mp ⟨hP, h19⟩) hne
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- `fourQubitBalancedCover` has unit observable variance `Var_c(K_H) = 1 > 0`. -/
theorem variance_fourQubitBalancedCover :
    QuantumInformation.variance (qhtObservable 16).toEuclideanLin fourQubitBalancedCover =
      1 := by
  rw [variance_qhtObservable (by norm_num : 1 ≤ 16) isNormalizedState_fourQubitBalancedCover,
    fourierTotalWeight_def, fourierSignedWeight_def, fourierBandWeightPos_def,
    fourierBandWeightNeg_def, qftMatrix_fourQubitBalancedCover,
    sum_balanced_filter ⟨1, by omega⟩ (fun k ↦
      ⟨fun ⟨h1, h2⟩ ↦ by rcases h2 with h2 | h2 <;> ext <;> omega,
       fun h ↦ by subst h; exact ⟨by norm_num, Or.inl rfl⟩⟩),
    sum_balanced_filter ⟨9, by omega⟩ (fun k ↦
      ⟨fun ⟨h1, h2⟩ ↦ by rcases h2 with h2 | h2 <;> ext <;> omega,
       fun h ↦ by subst h; exact ⟨by norm_num, Or.inr rfl⟩⟩)]
  norm_num

/-- Non-vacuity witness on `4` qubits (`N = 16`): there exists a normalized cover state with
strictly positive variance `Var_c(K_H) = 1 > 0`. -/
theorem exists_coverState_variance_pos_sixteen :
    ∃ c : EuclideanSpace ℂ (Fin 16), QuantumInformation.IsNormalizedState c ∧
        QuantumInformation.variance (qhtObservable 16).toEuclideanLin c = 1 ∧
        0 < QuantumInformation.variance (qhtObservable 16).toEuclideanLin c :=
  ⟨fourQubitBalancedCover, isNormalizedState_fourQubitBalancedCover,
    variance_fourQubitBalancedCover, by rw [variance_fourQubitBalancedCover]; norm_num⟩

/-- Whitened stego ensemble `ρ̄_s(ε) = (1 / 2) (V₊(ε) ρ V₊(ε)† + V₋(ε) ρ V₋(ε)†)`. -/
def whitenedStegoDensity (N : ℕ) (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (stegoEmbedding N 1 ε * ρ * (stegoEmbedding N 1 ε)ᴴ +
    stegoEmbedding N (-1) ε * ρ * (stegoEmbedding N (-1) ε)ᴴ)

theorem whitenedStegoDensity_def (N : ℕ) (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    whitenedStegoDensity N ρ ε = ((1 / 2 : ℝ) : ℂ) •
      (stegoEmbedding N 1 ε * ρ * (stegoEmbedding N 1 ε)ᴴ +
        stegoEmbedding N (-1) ε * ρ * (stegoEmbedding N (-1) ε)ᴴ) := by rfl

/-- Whitened stego ensemble maps density matrices to density matrices. -/
theorem isDensityMatrix_whitenedStegoDensity {N : ℕ} {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (ε : ℝ) : (whitenedStegoDensity N ρ ε).IsDensityMatrix := by
  have hconj (α : ℝ) : (stegoEmbedding N α ε * ρ * (stegoEmbedding N α ε)ᴴ).IsDensityMatrix :=
    hρ.conj_of_conjTranspose_mul_self <| by
      simpa [star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (stegoEmbedding_mem_unitaryGroup N α ε)
  have hconv := Matrix.convex_setOf_isDensityMatrix (𝕜 := ℂ) (m := Fin N)
    (hconj 1) (hconj (-1)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  change ((1 / 2 : ℝ) • (stegoEmbedding N 1 ε * ρ * (stegoEmbedding N 1 ε)ᴴ) +
    (1 / 2 : ℝ) • (stegoEmbedding N (-1) ε * ρ * (stegoEmbedding N (-1) ε)ᴴ)).IsDensityMatrix
      at hconv
  rw [whitenedStegoDensity_def]; simp only [smul_add, Complex.coe_smul]; exact hconv

/-- The whitened stego ensemble is an even function of the embedding strength `ε`. -/
theorem whitenedStegoDensity_neg (N : ℕ) (ρ : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    whitenedStegoDensity N ρ (-ε) = whitenedStegoDensity N ρ ε := by
  rw [whitenedStegoDensity_def, whitenedStegoDensity_def,
    show stegoEmbedding N 1 (-ε) = stegoEmbedding N (-1) ε by
      rw [stegoEmbedding_def, stegoEmbedding_def]; congr 2; ring,
    show stegoEmbedding N (-1) (-ε) = stegoEmbedding N 1 ε by
      rw [stegoEmbedding_def, stegoEmbedding_def]; congr 2; ring, add_comm]

private lemma l2_opNorm_conj_qft_diagonal_le_one {N : ℕ} (hN : 1 ≤ N) {d : Fin N → ℂ}
    (hd : ∀ k : Fin N, ‖d k‖ ≤ 1) :
    ‖(qftMatrix N)ᴴ * Matrix.diagonal d * qftMatrix N‖ ≤ 1 := by
  have hF : ‖qftMatrix N‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; simpa [Matrix.toLpLin_apply] using
      (QuantumInformation.norm_toEuclideanLin_eq_of_mem_unitaryGroup
        (qftMatrix_mem_unitaryGroup hN) v).le
  have hFh : ‖(qftMatrix N)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hF
  have hD : ‖Matrix.diagonal d‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]; exact hd
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans <|
    (mul_le_mul (mul_le_mul hFh hD (norm_nonneg _) zero_le_one) hF
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

private lemma nonExceptionalProj_eq_conj (N : ℕ) :
    nonExceptionalProj N = (qftMatrix N)ᴴ * Matrix.diagonal (fun k : Fin N ↦
        if (1 ≤ k.val ∧ k.val < N / 2) ∨ (N / 2 < k.val ∧ k.val < N) then (1 : ℂ) else 0) *
      qftMatrix N := by
  rw [nonExceptionalProj_def, posFourierProj_def, negFourierProj_def,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> first | omega | norm_num
  · simp [hij]

private lemma stegoEmbedding_eq_three_band {N : ℕ} (hN : 1 ≤ N) (α ε : ℝ)
    (hα : α = 1 ∨ α = -1) :
    stegoEmbedding N α ε = (1 + ((Real.cos ε - 1 : ℝ) : ℂ) • nonExceptionalProj N) -
      ((α * Real.sin ε : ℝ) : ℂ) • Complex.I • qhtObservable N := by
  have hmul : stegoEmbedding N α ε = (qftMatrix N)ᴴ * (Matrix.diagonal fun k : Fin N ↦
      Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val)) * qftMatrix N := by
    calc stegoEmbedding N α ε
        = ((qftMatrix N)ᴴ * qftMatrix N) * stegoEmbedding N α ε *
            ((qftMatrix N)ᴴ * qftMatrix N) := by
          rw [qftMatrix_conjTranspose_mul_self hN, Matrix.one_mul, Matrix.mul_one]
      _ = (qftMatrix N)ᴴ * (qftMatrix N * stegoEmbedding N α ε * (qftMatrix N)ᴴ) *
            qftMatrix N := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [qftMatrix_mul_stegoEmbedding hN α ε]
  have hdiag : 1 + ((Real.cos ε - 1 : ℝ) : ℂ) • Matrix.diagonal (fun k : Fin N ↦
          if (1 ≤ k.val ∧ k.val < N / 2) ∨ (N / 2 < k.val ∧ k.val < N) then (1 : ℂ) else 0) -
        ((α * Real.sin ε : ℝ) : ℂ) • Complex.I • qhtObservableDiag N =
      Matrix.diagonal fun k : Fin N ↦
        Complex.exp (((α * ε : ℝ) : ℂ) * qhtGeneratorMask N k.val) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul, qhtObservableDiag_def, Matrix.diagonal_apply_eq]
      rw [qhtObservableMask_eq_band, cexp_qhtGeneratorMask_decomp N (α * ε) i]
      rcases hα with rfl | rfl <;>
        [simp only [one_mul]; simp only [neg_one_mul, Real.cos_neg, Real.sin_neg]] <;>
        split_ifs <;> first | omega | (push_cast; ring)
    · simp [qhtObservableDiag_def, hij]
  rw [hmul, ← hdiag, nonExceptionalProj_eq_conj, qhtObservable_eq_conj]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, qftMatrix_conjTranspose_mul_self hN]

/-- Whitening eliminates first-order `O(ε)` leakage in trace distance, leaving only an
`O(ε²)` residue `T(ρ̄_s(ε), ρ) ≤ 3 ε²` for every density matrix `ρ` and all `ε : ℝ`. -/
theorem traceDist_whitenedStegoDensity_le {N : ℕ} (hN : 1 ≤ N)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (ε : ℝ) :
    Matrix.traceDist (whitenedStegoDensity N ρ ε) ρ ≤ 3 * ε ^ 2 := by
  let R : Matrix (Fin N) (Fin N) ℂ := ((Real.cos ε - 1 : ℝ) : ℂ) • nonExceptionalProj N
  let A : Matrix (Fin N) (Fin N) ℂ := 1 + R
  let B : Matrix (Fin N) (Fin N) ℂ := ((Real.sin ε : ℝ) : ℂ) • qhtObservable N
  have hVp : stegoEmbedding N 1 ε = A - Complex.I • B := by
    rw [stegoEmbedding_eq_three_band hN 1 ε (Or.inl rfl)]
    simp only [A, R, B, one_mul, smul_smul, mul_comm Complex.I _]
  have hVm : stegoEmbedding N (-1) ε = A + Complex.I • B := by
    rw [stegoEmbedding_eq_three_band hN (-1) ε (Or.inr rfl)]
    simp only [A, R, B, Complex.ofReal_neg, neg_mul, one_mul, neg_smul, sub_neg_eq_add,
      smul_smul, mul_comm Complex.I _]
  have hdiff : whitenedStegoDensity N ρ ε - ρ = R * ρ + ρ * R + R * ρ * R + B * ρ * B := by
    rw [whitenedStegoDensity_def, stegoEmbedding_conjTranspose, stegoEmbedding_conjTranspose,
      neg_neg, hVp, hVm,
      show (A - Complex.I • B) * ρ * (A + Complex.I • B) +
          (A + Complex.I • B) * ρ * (A - Complex.I • B) =
          (2 : ℂ) • (A * ρ * A + B * ρ * B) by
        simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg, neg_smul,
          smul_smul, Complex.I_mul_I, one_smul, neg_neg, two_smul]; abel,
      smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
  have hQnorm : ‖nonExceptionalProj N‖ ≤ 1 := by
    rw [nonExceptionalProj_eq_conj]
    exact l2_opNorm_conj_qft_diagonal_le_one hN fun k ↦ by split_ifs <;> norm_num
  have hKnorm : ‖qhtObservable N‖ ≤ 1 := by
    rw [qhtObservable_eq_conj, qhtObservableDiag_def]
    exact l2_opNorm_conj_qft_diagonal_le_one hN fun k ↦ by
      rw [qhtObservableMask_def]; split_ifs <;> norm_num
  have hcos_le : |Real.cos ε - 1| ≤ ε ^ 2 / 2 := by
    have h1cos : 1 - Real.cos ε = 2 * Real.sin (ε / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (ε / 2); have h2 := Real.cos_sq' (ε / 2)
      rw [show 2 * (ε / 2) = ε by ring] at h1; linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one ε)), h1cos]
    exact (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq zero_le_two).trans_eq (by ring)
  have hRnorm_half : ‖R‖ ≤ ε ^ 2 / 2 := by
    dsimp [R]; simp only [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hQnorm (abs_nonneg _)).trans (by simpa using hcos_le)
  have hRnorm_two : ‖R‖ ≤ 2 := by
    dsimp [R]; simp only [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [Real.neg_one_le_cos ε],
      by linarith [Real.cos_le_one ε]⟩) hQnorm (norm_nonneg _) zero_le_two).trans_eq
      (mul_one 2)
  have hBnorm : ‖B‖ ≤ |ε| := by
    dsimp [B]; simp only [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul Real.abs_sin_le_abs hKnorm (norm_nonneg _)
      (abs_nonneg _)).trans_eq (mul_one _)
  have hRρ : Matrix.schattenNorm 1 (R * ρ) ≤ ε ^ 2 / 2 :=
    ((Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one R ρ).trans_eq
      (by rw [hρ.schattenNorm_one, mul_one])).trans hRnorm_half
  have hρR : Matrix.schattenNorm 1 (ρ * R) ≤ ε ^ 2 / 2 :=
    ((Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one ρ R).trans_eq
      (by rw [hρ.schattenNorm_one, one_mul])).trans hRnorm_half
  have hRρR : Matrix.schattenNorm 1 (R * ρ * R) ≤ ε ^ 2 :=
    ((Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one (R * ρ) R).trans
      (mul_le_mul hRρ hRnorm_two (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hBρB : Matrix.schattenNorm 1 (B * ρ * B) ≤ ε ^ 2 :=
    ((Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one (B * ρ) B).trans
      (mul_le_mul (((Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one B ρ).trans_eq
        (by rw [hρ.schattenNorm_one, mul_one])).trans hBnorm)
        hBnorm (norm_nonneg _) (abs_nonneg _))).trans_eq (by rw [← sq, sq_abs])
  have htri1 := Matrix.schattenNorm_add_le (le_rfl : (1 : ℝ) ≤ 1)
    (R * ρ + ρ * R + R * ρ * R) (B * ρ * B)
  have htri2 := Matrix.schattenNorm_add_le (le_rfl : (1 : ℝ) ≤ 1) (R * ρ + ρ * R) (R * ρ * R)
  have htri3 := Matrix.schattenNorm_add_le (le_rfl : (1 : ℝ) ≤ 1) (R * ρ) (ρ * R)
  rw [Matrix.traceDist_def, hdiff]; linarith [sq_nonneg ε]

/-- Asymptotic quadratic covertness scaling under whitening:
`T(ρ̄_s(ε), ρ) = O(ε²)` as `ε → 0`. -/
theorem isBigO_traceDist_whitenedStegoDensity {N : ℕ} (hN : 1 ≤ N)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    (fun ε : ℝ ↦ Matrix.traceDist (whitenedStegoDensity N ρ ε) ρ) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 3 (Eventually.of_forall fun ε ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Matrix.traceDist_nonneg _ _),
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  exact traceDist_whitenedStegoDensity_le hN hρ ε

end TraceDistanceScaling

/-! ### Section 4: Global Depolarizing Channel and Contraction -/

section DepolarizingChannel

/-- Global depolarizing linear map `𝒩_p(ρ) = (1 - p) ρ + (p / N) Tr(ρ) I`. -/
def depolarizingChannel (N : ℕ) (p : ℝ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun ρ := ((1 - p : ℝ) : ℂ) • ρ + (((p / N : ℝ) : ℂ) * ρ.trace) • 1
  map_add' ρ σ := by simp only [Matrix.trace_add, mul_add, add_smul, smul_add]; abel
  map_smul' c ρ := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 1; · rw [mul_comm]
    · congr 1; ring

theorem depolarizingChannel_def (N : ℕ) (p : ℝ) :
    depolarizingChannel N p =
      { toFun := fun ρ ↦ ((1 - p : ℝ) : ℂ) • ρ + (((p / N : ℝ) : ℂ) * ρ.trace) • 1
        map_add' := fun ρ σ ↦ by
          simp only [Matrix.trace_add, mul_add, add_smul, smul_add]; abel
        map_smul' := fun c ρ ↦ by
          simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
          congr 1; · rw [mul_comm]
          · congr 1; ring } := by rfl

@[simp, grind =]
theorem depolarizingChannel_apply (N : ℕ) (p : ℝ) (ρ : Matrix (Fin N) (Fin N) ℂ) :
    depolarizingChannel N p ρ = ((1 - p : ℝ) : ℂ) • ρ + (((p / N : ℝ) : ℂ) * ρ.trace) • 1 :=
  by rfl

/-- On unit-trace matrices (in particular density matrices),
`𝒩_p(ρ) = (1 - p) ρ + (p / N) I`. -/
theorem depolarizingChannel_apply_of_trace_one {N : ℕ} (p : ℝ) {ρ : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.trace = 1) :
    depolarizingChannel N p ρ = ((1 - p : ℝ) : ℂ) • ρ + ((p / N : ℝ) : ℂ) • 1 := by
  rw [depolarizingChannel_apply, hρ, mul_one]

/-- For `N ≥ 1` and `p ∈ [0, 1]`, the global depolarizing map `𝒩_p` is a quantum channel
(CPTP), realized via a finite Kraus family indexed by `Option (Fin N × Fin N)`. -/
theorem isQuantumChannel_depolarizingChannel {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : Matrix.IsQuantumChannel (depolarizingChannel N p) := by
  let K : Option (Fin N × Fin N) → Matrix (Fin N) (Fin N) ℂ
    | none => (Real.sqrt (1 - p)) • (1 : Matrix (Fin N) (Fin N) ℂ)
    | some (i, j) => (Real.sqrt (p / N)) • Matrix.single i j (1 : ℂ)
  have h1p_sq : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p :=
    Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hpN_sq : Real.sqrt (p / N) * Real.sqrt (p / N) = p / N :=
    Real.mul_self_sqrt (div_nonneg hp0 (Nat.cast_nonneg N))
  have hsingle_conj (i j : Fin N) :
      (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
    rw [Matrix.conjTranspose_single, star_one]
  have hsingle_mul (i j k : Fin N) :
      Matrix.single i j (1 : ℂ) * Matrix.single j k (1 : ℂ) = Matrix.single i k (1 : ℂ) := by
    ext a b; simp only [Matrix.mul_apply, Matrix.single_apply]; rw [Finset.sum_eq_single j]
    · by_cases ha : i = a <;> by_cases hb : k = b <;> simp [ha, hb]
    · intro x _ hxj; simp [hxj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hsum_diag : (∑ i : Fin N, Matrix.single i i (1 : ℂ)) = 1 := by
    ext a b; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro i _ hia; simp [hia]
    · intro h; exact False.elim (h (Finset.mem_univ a))
  have hchan_eq : depolarizingChannel N p = Matrix.krausChannel K := by
    ext1 ρ
    rw [depolarizingChannel_apply, Matrix.krausChannel_apply, Fintype.sum_option,
      Fintype.sum_prod_type, show K none * ρ * (K none)ᴴ = ((1 - p : ℝ) : ℂ) • ρ by
        dsimp [K]; rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
          h1p_sq]]
    have hsome_term (i j : Fin N) : K (some (i, j)) * ρ * (K (some (i, j)))ᴴ =
        ((p / N : ℝ) : ℂ) • (ρ j j • Matrix.single i i (1 : ℂ)) := by
      dsimp [K]; rw [Matrix.conjTranspose_smul, star_trivial, hsingle_conj]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpN_sq]; congr 1; ext a b
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb, mul_comm]
      · intro x _ hxj; simp [hxj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ j))
      · intro y _ hyj; simp [hyj.symm]
      · intro h; exact False.elim (h (Finset.mem_univ j))
    simp_rw [hsome_term, ← Finset.smul_sum]; congr 1
    rw [show (∑ i : Fin N, ∑ j : Fin N, ρ j j • Matrix.single i i (1 : ℂ)) =
        ρ.trace • (∑ i : Fin N, Matrix.single i i (1 : ℂ)) by
      simp_rw [← Finset.sum_smul]; rw [← Finset.smul_sum, Matrix.trace]; rfl,
      hsum_diag, smul_smul]
  have hkraus : ∑ r : Option (Fin N × Fin N), (K r)ᴴ * K r = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type,
      show (K none)ᴴ * K none = ((1 - p : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) by
        dsimp [K]; rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, h1p_sq]]
    have hsome (i j : Fin N) : (K (some (i, j)))ᴴ * K (some (i, j)) =
        ((p / N : ℝ) : ℂ) • Matrix.single j j (1 : ℂ) := by
      dsimp [K]; rw [Matrix.conjTranspose_smul, star_trivial, hsingle_conj]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpN_sq, hsingle_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [hsome, ← Finset.smul_sum, hsum_diag, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul,
      show ((1 - p : ℝ) : ℂ) + ((p / N : ℝ) : ℂ) * (N : ℂ) = 1 by
        push_cast; field_simp [hN0]; ring, one_smul]
  rw [hchan_eq]; exact Matrix.isQuantumChannel_krausChannel hkraus

/-- Exact trace-distance scaling of `𝒩_p` on equal-trace matrices (in particular density
matrices): `T(𝒩_p(ρ), 𝒩_p(σ)) = |1 - p| T(ρ, σ)`. -/
theorem traceDist_depolarizingChannel {N : ℕ} (p : ℝ) {ρ σ : Matrix (Fin N) (Fin N) ℂ}
    (htr : ρ.trace = σ.trace) :
    Matrix.traceDist (depolarizingChannel N p ρ) (depolarizingChannel N p σ) =
      |1 - p| * Matrix.traceDist ρ σ := by
  have hsub : depolarizingChannel N p ρ - depolarizingChannel N p σ =
      ((1 - p : ℝ) : ℂ) • (ρ - σ) := by
    rw [depolarizingChannel_apply, depolarizingChannel_apply, htr, smul_sub]; abel
  rw [Matrix.traceDist_def, Matrix.traceDist_def, hsub,
    Matrix.schattenNorm_smul zero_lt_one ((1 - p : ℝ) : ℂ) (ρ - σ),
    Complex.norm_real, Real.norm_eq_abs]; ring

/-- For `p ≤ 1`, `TD_true(p) = (1 - p) T(|s⟩⟨s|, |c⟩⟨c|)`. -/
theorem traceDist_depolarizing_true_eq {N : ℕ} {p : ℝ} (hp : p ≤ 1) (α ε : ℝ)
    {c : EuclideanSpace ℂ (Fin N)} (hc : QuantumInformation.IsNormalizedState c) :
    Matrix.traceDist
        (depolarizingChannel N p (Matrix.pureStateDensity (stegoState N α ε c)))
        (depolarizingChannel N p (Matrix.pureStateDensity c)) =
      (1 - p) * Matrix.traceDist (Matrix.pureStateDensity (stegoState N α ε c))
        (Matrix.pureStateDensity c) := by
  have htr : (Matrix.pureStateDensity (stegoState N α ε c)).trace =
      (Matrix.pureStateDensity c).trace := by
    rw [(Matrix.isDensityMatrix_pureStateDensity
        (isNormalizedState_stegoState α ε hc).norm_eq_one).trace,
      (Matrix.isDensityMatrix_pureStateDensity hc.norm_eq_one).trace]
  rw [traceDist_depolarizingChannel p htr, abs_of_nonneg (sub_nonneg.mpr hp)]

/-- Linear contraction bound for `TD_true(p)` under global depolarizing noise (`p ≤ 1`):
`TD_true(p) ≤ (1 - p) |α ε|`. -/
theorem traceDist_depolarizing_true_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ≤ 1) (α ε : ℝ) {c : EuclideanSpace ℂ (Fin N)}
    (hc : QuantumInformation.IsNormalizedState c) :
    Matrix.traceDist
        (depolarizingChannel N p (Matrix.pureStateDensity (stegoState N α ε c)))
        (depolarizingChannel N p (Matrix.pureStateDensity c)) ≤
      (1 - p) * |α * ε| := by
  rw [traceDist_depolarizing_true_eq hp α ε hc]
  exact mul_le_mul_of_nonneg_left (traceDist_stego_cover_le hN α ε hc) (sub_nonneg.mpr hp)

/-- Quadratic contraction bound for `TD_avg(p)` under global depolarizing noise (`p ≤ 1`):
`TD_avg(p) ≤ (1 - p) (3 ε²)`, preserving the whitening suppression across all noise levels. -/
theorem traceDist_depolarizing_whitened_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ≤ 1) {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) (ε : ℝ) :
    Matrix.traceDist (depolarizingChannel N p (whitenedStegoDensity N ρ ε))
        (depolarizingChannel N p ρ) ≤ (1 - p) * (3 * ε ^ 2) := by
  have htr : (whitenedStegoDensity N ρ ε).trace = ρ.trace := by
    rw [(isDensityMatrix_whitenedStegoDensity hρ ε).trace, hρ.trace]
  rw [traceDist_depolarizingChannel p htr, abs_of_nonneg (sub_nonneg.mpr hp)]
  exact mul_le_mul_of_nonneg_left (traceDist_whitenedStegoDensity_le hN hρ ε)
    (sub_nonneg.mpr hp)

end DepolarizingChannel

end Papers.arxiv_2609_07894
