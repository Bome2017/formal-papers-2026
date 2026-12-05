module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2601_10409.MetricRecurrence
public import Papers.arxiv_2601_10409.QuantumSetup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inverse Quantum Speed Limit, Fidelity Derivatives, and Mandelstam–Tamm Bounds

This module formalizes the inverse quantum speed limit, the
double-commutator operator bound, the second-derivative fidelity
integration (–), strict monotonicity of the trace
distance before `t_exit(ε_*)`, and the Mandelstam–Tamm Lipschitz and exit-time lower bounds from
Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in closed quantum
systems"* (`arXiv:2601.10409v3`):

1. **Double commutator `X_H` and operator-norm bound**: defines `doubleCommutator H ψ₀`
   (`X_H = -[H, [H, |ψ₀⟩⟨ψ₀|]]`), proves Hermiticity, gauge invariance under shifting `H` by
   `⟨H⟩ I`, the trace identities `Re Tr(X_H |ψ₀⟩⟨ψ₀|) = -2 ⟨ΔH²⟩` and
   `abs_inner_doubleCommutator_le`, and the trace-distance Lipschitz bound
   `abs_re_trace_doubleCommutator_mul_sub_le`.
2. **Fidelity evolution and second-derivative integration**: defines `fidelityEvolution` and
   `eigenFidelityEvolution`, proves the cosine double-sum formula, exact first and second
   derivatives `F''(t) = Re Tr(X_H |ψ_t⟩⟨ψ_t|)`, and integrates `F''(t) ≤ -2 A + 2 B ε` on
   `[0, T]` via the Mean Value Theorem to obtain `F'(t) ≤ (-2 A + 2 B ε) t` and
   `F(t) ≤ 1 - (A - B ε) t²`.
3. **Inverse quantum speed limit and strict monotonicity**: proves the non-eigenstate variance
   equivalence (`hamiltonianVariance_pos_iff_not_eigenstate`), defines `criticalScale` (`ε_*`),
   proves finiteness of `exitTime` for `0 < ε < ε_*` and the explicit upper bounds
   `t_exit(ε) ≤ (ε / √⟨ΔH²⟩) (1 - ε / ε_*)^{-1/2}` (and `≤ (√2 ε) / √⟨ΔH²⟩` for
   `ε < ε_* / 2`), and establishes strict monotonicity of `pureTraceDist ψ₀ ψ_t` on
   `[0, t_exit(ε')]` for `ε' < ε_*`.
4. **Mandelstam–Tamm lower bound and Lipschitz trace distance**: proves Lipschitz continuity of
   `t ↦ evolveVec H hH t ψ₀` in `pureTraceDist` with constant `√⟨ΔH²⟩` (and `√⟨H²⟩`), and
   deduces `ε / √⟨ΔH²⟩ ≤ t_exit(ε)`.

## Main declarations

* `doubleCommutator`: the double commutator `X_H = -[H, [H, |ψ₀⟩⟨ψ₀|]]`.
* `abs_inner_doubleCommutator_le`,
  `abs_re_trace_doubleCommutator_mul_sub_le`: operator-norm and trace-distance
  bounds for `X_H`.
* `fidelityEvolution`, `eigenFidelityEvolution`: fidelity
  `F(t) = |⟨ψ₀ | ψ_t⟩|²` along Hamiltonian evolution.
* `hasDerivAt_deriv_fidelityEvolution`,
  `secondDeriv_fidelityEvolution_le`,
  `deriv_fidelityEvolution_le`, `fidelityEvolution_le`:
  differential inequalities for `F(t)` (–).
* `hamiltonianVariance_pos_iff_not_eigenstate`, `criticalScale`,
  `hasFiniteExitTime_of_lt_criticalScale`, `exitTime_le_of_lt_criticalScale`:
  inverse quantum speed limit.
* `pureTraceDist_gt_of_mem_Ioc_exitTime`: strict growth beyond `ε` on
  `(t_exit(ε), t_exit(ε')]` for `ε < ε' < ε_*`.
* `pureTraceDist_evolveVec_sub_le`,
  `div_sqrt_variance_le_exitTime`: Lipschitz trace distance and Mandelstam–Tamm
  exit-time lower bound.

## Source correspondence

*  (`PRL_main.tex:373`):
  `doubleCommutator`, `hasDerivAt_deriv_fidelityEvolution`
* `PRL_main.tex:398-402`: `re_trace_doubleCommutator_mul_self`,
  `abs_re_trace_doubleCommutator_mul_sub_le`
*  (`PRL_appendix.tex:210-233`):
  `abs_inner_doubleCommutator_le`
* – (`PRL_main.tex:404-425`):
  `secondDeriv_fidelityEvolution_le`,
  `deriv_fidelityEvolution_le`, `fidelityEvolution_le`,
  `le_pureTraceDist_sq_of_forall_le`
* ,  (`PRL_main.tex:296-307`):
  `hamiltonianVariance_pos_iff_not_eigenstate`, `criticalScale`,
  `hasFiniteExitTime_of_lt_criticalScale`, `exitTime_le_of_lt_criticalScale`,
  `exitTime_le_div_sqrt_of_lt_criticalScale`
*  (`PRL_main.tex:311-316`):
  `exitTime_le_sqrt_two_mul_div_of_lt_half_criticalScale`
* `PRL_supplement.tex:229-231, 465-467`:
  `pureTraceDist_gt_of_mem_Ioc_exitTime`
* `PRL_main.tex:309`, `PRL_supplement.tex:215-218, 394-397`:
  `pureTraceDist_evolveVec_sub_le`,
  `div_sqrt_variance_le_exitTime`,
  `div_sqrt_lt_exitTime_of_variance_lt`

## Formalization notes

* In `PRL_supplement.tex:230, 466`, the lower-bound
  interval is written as `[t_exit(ε), T]` with strict inequality `d_tr(ψ₀, ψ_t) > ε`; at the left
  endpoint `t = t_exit(ε)`, `d_tr(ψ₀, ψ_t) = ε`, so strict inequality holds on
  `(t_exit(ε), t_exit(ε')]` (`pureTraceDist_gt_of_mem_Ioc_exitTime`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

/-! ### 1. Double Commutator `X_H` and Operator-Norm Bound -/

section DoubleCommutator

variable {d : ℕ}

/-- The double commutator
`X_H = -[H, [H, |ψ₀⟩⟨ψ₀|]] = 2 H |ψ₀⟩⟨ψ₀| H - (H² |ψ₀⟩⟨ψ₀| + |ψ₀⟩⟨ψ₀| H²)`
(`PRL_main.tex:373`). -/
def doubleCommutator (H : Matrix (Fin d) (Fin d) ℂ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ) • (H * pureStateMatrix ψ₀ * H) -
    (H ^ 2 * pureStateMatrix ψ₀ + pureStateMatrix ψ₀ * H ^ 2)

theorem doubleCommutator_def (H : Matrix (Fin d) (Fin d) ℂ) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    doubleCommutator H ψ₀ =
      (2 : ℂ) • (H * pureStateMatrix ψ₀ * H) -
        (H ^ 2 * pureStateMatrix ψ₀ + pureStateMatrix ψ₀ * H ^ 2) :=
  rfl

/-- For a Hermitian Hamiltonian `H`, the double commutator `X_H` is Hermitian. -/
@[simp]
theorem isHermitian_doubleCommutator {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    (doubleCommutator H ψ₀).IsHermitian := by
  have hH2 : (H ^ 2).IsHermitian := hH.pow 2
  rw [Matrix.IsHermitian, doubleCommutator_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH.eq, hH2.eq, (isHermitian_pureStateMatrix ψ₀).eq]
  simp only [RCLike.star_def, Complex.conj_ofNat, mul_assoc]
  rw [add_comm (pureStateMatrix ψ₀ * H ^ 2)]

private lemma doubleCommutator_sub_scalar (H : Matrix (Fin d) (Fin d) ℂ) (c : ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    doubleCommutator (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) ψ₀ = doubleCommutator H ψ₀ := by
  let P : Matrix (Fin d) (Fin d) ℂ := pureStateMatrix ψ₀
  have h1 : (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) * P *
      (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      H * P * H - c • (P * H) - c • (H * P) + (c * c) • P := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]; module
  have h2 : (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ 2 * P =
      H ^ 2 * P - (2 * c) • (H * P) + (c * c) • P := by
    rw [pow_two]; simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, pow_two]; module
  have h3 : P * (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ 2 =
      P * H ^ 2 - (2 * c) • (P * H) + (c * c) • P := by
    rw [pow_two]; simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, pow_two]; module
  rw [doubleCommutator_def, doubleCommutator_def]
  change (2 : ℂ) • ((H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) * P *
      (H - c • (1 : Matrix (Fin d) (Fin d) ℂ))) -
      ((H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ 2 * P +
        P * (H - c • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ 2) =
    (2 : ℂ) • (H * P * H) - (H ^ 2 * P + P * H ^ 2)
  rw [h1, h2, h3]; simp only [smul_add, smul_sub, smul_smul]; module

/-- Gauge invariance of `doubleCommutator` under mean-shifting `H` to
`shiftedHamiltonian ψ₀ H = H - ⟨H⟩ I`. -/
theorem doubleCommutator_shiftedHamiltonian (H : Matrix (Fin d) (Fin d) ℂ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    doubleCommutator (shiftedHamiltonian ψ₀ H) ψ₀ = doubleCommutator H ψ₀ := by
  rw [shiftedHamiltonian_def]
  exact doubleCommutator_sub_scalar H (expectation ψ₀ H : ℂ) ψ₀

private lemma mul_pureStateMatrix_apply (A : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    (A * pureStateMatrix ψ) i j = A.toEuclideanLin ψ i * star (ψ j) := by
  simp only [Matrix.mul_apply, pureStateMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc]

private lemma trace_mul_pureStateMatrix_mul_mul_pureStateMatrix
    (A B : Matrix (Fin d) (Fin d) ℂ) (ψ φ : EuclideanSpace ℂ (Fin d)) :
    (A * pureStateMatrix ψ * B * pureStateMatrix φ).trace =
      ⟪φ, A.toEuclideanLin ψ⟫_ℂ * ⟪ψ, B.toEuclideanLin φ⟫_ℂ := by
  have htr (X Y : Matrix (Fin d) (Fin d) ℂ) :
      (X * Y).trace = ∑ i : Fin d, ∑ j : Fin d, X i j * Y j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [mul_assoc (A * pureStateMatrix ψ) B (pureStateMatrix φ), htr]
  simp_rw [mul_pureStateMatrix_apply]
  have hsum :
      (∑ i : Fin d, ∑ j : Fin d,
        A.toEuclideanLin ψ i * star (ψ j) * (B.toEuclideanLin φ j * star (φ i))) =
      (∑ i : Fin d, A.toEuclideanLin ψ i * star (φ i)) *
        (∑ j : Fin d, B.toEuclideanLin φ j * star (ψ j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def]

/-- Trace pairing between the double commutator `X_H` and a rank-one matrix `|φ⟩⟨φ|`. -/
theorem re_trace_doubleCommutator_mul_pureStateMatrix {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ φ : EuclideanSpace ℂ (Fin d)) :
    ((doubleCommutator H ψ₀ * pureStateMatrix φ).trace).re =
      2 * ‖⟪ψ₀, H.toEuclideanLin φ⟫_ℂ‖ ^ 2 -
        2 * (⟪φ, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ).re := by
  have hsymmH : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hsymmH2 : (H ^ 2).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH.pow 2)
  have hterm1 : (H * pureStateMatrix ψ₀ * H * pureStateMatrix φ).trace =
      (‖⟪ψ₀, H.toEuclideanLin φ⟫_ℂ‖ ^ 2 : ℂ) := by
    rw [trace_mul_pureStateMatrix_mul_mul_pureStateMatrix, ← hsymmH φ ψ₀,
      ← inner_conj_symm (H.toEuclideanLin φ) ψ₀, mul_comm, Complex.mul_conj']
  have hterm2 : (H ^ 2 * pureStateMatrix ψ₀ * pureStateMatrix φ).trace =
      ⟪φ, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ := by
    have h1 : H ^ 2 * pureStateMatrix ψ₀ * pureStateMatrix φ =
        H ^ 2 * pureStateMatrix ψ₀ * (1 : Matrix (Fin d) (Fin d) ℂ) * pureStateMatrix φ := by simp
    rw [h1, trace_mul_pureStateMatrix_mul_mul_pureStateMatrix, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hterm3 : (pureStateMatrix ψ₀ * H ^ 2 * pureStateMatrix φ).trace =
      starRingEnd ℂ (⟪φ, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ) := by
    have h1 : pureStateMatrix ψ₀ * H ^ 2 * pureStateMatrix φ =
        (1 : Matrix (Fin d) (Fin d) ℂ) * pureStateMatrix ψ₀ * H ^ 2 * pureStateMatrix φ := by simp
    rw [h1, trace_mul_pureStateMatrix_mul_mul_pureStateMatrix, Matrix.toLpLin_one,
      LinearMap.id_apply, ← hsymmH2 ψ₀ φ, ← inner_conj_symm ψ₀ φ,
      ← inner_conj_symm ((H ^ 2).toEuclideanLin ψ₀) φ, map_mul, Complex.conj_conj, mul_comm]
  rw [doubleCommutator_def, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re,
    Complex.add_re, smul_eq_mul, hterm1, hterm2, hterm3]
  have hre1 : ((2 : ℂ) * (‖⟪ψ₀, H.toEuclideanLin φ⟫_ℂ‖ ^ 2 : ℂ)).re =
      2 * ‖⟪ψ₀, H.toEuclideanLin φ⟫_ℂ‖ ^ 2 := by norm_cast
  have hre2 : (starRingEnd ℂ (⟪φ, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ)).re =
      (⟪φ, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ).re := Complex.conj_re _
  rw [hre1, hre2]; ring

private lemma inner_hermitian_self_eq_expectation {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    ⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ = (expectation ψ₀ A : ℂ) := by
  have hsymm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have him : (⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ = ⟪ψ₀, A.toEuclideanLin ψ₀⟫_ℂ := by
      rw [inner_conj_symm, ← hsymm ψ₀ ψ₀]
    exact Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp [expectation_def]
  · simp [him]

/-- At `t = 0`, `Re Tr(X_H |ψ₀⟩⟨ψ₀|) = -2 ⟨ΔH²⟩` (`PRL_main.tex:398`). -/
theorem re_trace_doubleCommutator_mul_self {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) :
    ((doubleCommutator H ψ₀ * pureStateMatrix ψ₀).trace).re = -2 * hamiltonianVariance ψ₀ H := by
  let H₀ := shiftedHamiltonian ψ₀ H
  have hH₀ : H₀.IsHermitian := isHermitian_shiftedHamiltonian hH
  have hexp0 : expectation ψ₀ H₀ = 0 := by
    rw [expectation_eq_re_trace, show H₀ = shiftedHamiltonian ψ₀ H from rfl,
      shiftedHamiltonian_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hψ.trace_pureStateMatrix, mul_one,
      Complex.sub_re, Complex.ofReal_re, ← expectation_eq_re_trace, sub_self]
  have hinner1 : ⟪ψ₀, H₀.toEuclideanLin ψ₀⟫_ℂ = 0 := by
    rw [inner_hermitian_self_eq_expectation hH₀ ψ₀, hexp0, Complex.ofReal_zero]
  have hinner2 : ⟪ψ₀, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ = (hamiltonianVariance ψ₀ H : ℂ) := by
    rw [inner_hermitian_self_eq_expectation (hH₀.pow 2) ψ₀,
      show expectation ψ₀ (H₀ ^ 2) = hamiltonianVariance ψ₀ H from
        (hamiltonianVariance_def ψ₀ H).symm]
  rw [← doubleCommutator_shiftedHamiltonian H ψ₀,
    re_trace_doubleCommutator_mul_pureStateMatrix hH₀ ψ₀ ψ₀, hinner1, norm_zero, hinner2,
    hψ.inner_self, mul_one, Complex.ofReal_re]
  ring

private lemma norm_sq_add_of_inner_eq_zero {u w : EuclideanSpace ℂ (Fin d)} (h : ⟪u, w⟫_ℂ = 0) :
    ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h, RCLike.re_eq_complex_re, Complex.zero_re, mul_zero, add_zero]

private lemma quad_form_ineq_aux {a m₄ r₁ r₂ : ℝ} (ha : 0 ≤ a) (hm₄ : a ^ 2 ≤ m₄) :
    2 * r₁ * r₂ * Real.sqrt (m₄ - a ^ 2) ≤
      (Real.sqrt m₄ - a) * r₁ ^ 2 + (Real.sqrt m₄ + a) * r₂ ^ 2 ∧
    2 * r₁ * r₂ * Real.sqrt (m₄ - a ^ 2) ≤
      (Real.sqrt m₄ + a) * r₁ ^ 2 + (Real.sqrt m₄ - a) * r₂ ^ 2 := by
  have hm₄_nn : 0 ≤ m₄ := le_trans (sq_nonneg a) hm₄
  have hsub_nn : 0 ≤ Real.sqrt m₄ - a := sub_nonneg.mpr (Real.le_sqrt_of_sq_le hm₄)
  have hadd_nn : 0 ≤ Real.sqrt m₄ + a := add_nonneg (Real.sqrt_nonneg m₄) ha
  have hdiff_nn : 0 ≤ m₄ - a ^ 2 := sub_nonneg.mpr hm₄
  have hprod : (Real.sqrt m₄ - a) * (Real.sqrt m₄ + a) = m₄ - a ^ 2 := by
    nlinarith [Real.mul_self_sqrt hm₄_nn]
  have hkey : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → c₁ * c₂ = m₄ - a ^ 2 →
      2 * |r₁| * |r₂| * Real.sqrt (m₄ - a ^ 2) ≤ c₁ * r₁ ^ 2 + c₂ * r₂ ^ 2 := by
    intro c₁ c₂ hc₁ hc₂ hcc
    let p := c₁ * r₁ ^ 2
    let q := c₂ * r₂ ^ 2
    have h4pq : (2 * |r₁| * |r₂| * Real.sqrt (m₄ - a ^ 2)) ^ 2 = 4 * p * q := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hdiff_nn, ← hcc]
      dsimp [p, q]; ring
    have hle : (2 * |r₁| * |r₂| * Real.sqrt (m₄ - a ^ 2)) ^ 2 ≤ (p + q) ^ 2 := by
      rw [h4pq]; nlinarith [sq_nonneg (p - q)]
    nlinarith [Real.sqrt_nonneg (m₄ - a ^ 2), mul_nonneg hc₁ (sq_nonneg r₁),
      mul_nonneg hc₂ (sq_nonneg r₂)]
  have hle_abs : 2 * r₁ * r₂ * Real.sqrt (m₄ - a ^ 2) ≤
      2 * |r₁| * |r₂| * Real.sqrt (m₄ - a ^ 2) := by
    have hr : r₁ * r₂ ≤ |r₁| * |r₂| := (le_abs_self _).trans_eq (abs_mul r₁ r₂)
    nlinarith [Real.sqrt_nonneg (m₄ - a ^ 2)]
  exact ⟨hle_abs.trans (hkey _ _ hsub_nn hadd_nn hprod),
    hle_abs.trans (hkey _ _ hadd_nn hsub_nn (by linarith))⟩

/-- Operator-norm bound on `X_H` (, `PRL_appendix.tex:210-233`): for any
vector `v`, `|Re ⟨v | X_H | v⟩| ≤ (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ‖v‖²`. -/
theorem abs_inner_doubleCommutator_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (v : EuclideanSpace ℂ (Fin d)) :
    |(⟪v, (doubleCommutator H ψ₀).toEuclideanLin v⟫_ℂ).re| ≤
      (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ‖v‖ ^ 2 := by
  let H₀ := shiftedHamiltonian ψ₀ H
  have hH₀ : H₀.IsHermitian := isHermitian_shiftedHamiltonian hH
  let a := hamiltonianVariance ψ₀ H
  let m₄ := hamiltonianFourthMoment ψ₀ H
  have ha_nn : 0 ≤ a := hamiltonianVariance_nonneg hH
  have hm₄_ge : a ^ 2 ≤ m₄ := sq_hamiltonianVariance_le_hamiltonianFourthMoment hH hψ
  have ha_norm : ‖H₀.toEuclideanLin ψ₀‖ ^ 2 = a := (hamiltonianVariance_eq_norm_sq hH).symm
  have hm₄_norm : ‖(H₀ ^ 2).toEuclideanLin ψ₀‖ ^ 2 = m₄ :=
    (hamiltonianFourthMoment_eq_norm_sq hH).symm
  have hre_form : (⟪v, (doubleCommutator H ψ₀).toEuclideanLin v⟫_ℂ).re =
      2 * ‖⟪ψ₀, H₀.toEuclideanLin v⟫_ℂ‖ ^ 2 -
        2 * (⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, v⟫_ℂ).re := by
    have hexp : (⟪v, (doubleCommutator H ψ₀).toEuclideanLin v⟫_ℂ).re =
        ((doubleCommutator H₀ ψ₀ * pureStateMatrix v).trace).re := by
      rw [← doubleCommutator_shiftedHamiltonian H ψ₀, Matrix.trace_mul_comm,
        ← expectation_eq_re_trace, expectation_def]
    rw [hexp, re_trace_doubleCommutator_mul_pureStateMatrix hH₀ ψ₀ v]
  let x : ℂ := ⟪ψ₀, v⟫_ℂ
  let w : EuclideanSpace ℂ (Fin d) := v - x • ψ₀
  have hψw : ⟪ψ₀, w⟫_ℂ = 0 := by
    simp [w, x, inner_sub_right, inner_smul_right, hψ.norm_eq_one]
  have hwψ : ⟪w, ψ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hψw, map_zero]
  have hv_norm_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
    have h1 : ⟪x • ψ₀, w⟫_ℂ = 0 := by simp [inner_smul_left, hψw]
    rw [show v = x • ψ₀ + w from by simp [w], norm_sq_add_of_inner_eq_zero h1]
    simp [norm_smul, hψ.norm_eq_one]
  let z : EuclideanSpace ℂ (Fin d) := (H₀ ^ 2).toEuclideanLin ψ₀ - (a : ℂ) • ψ₀
  have hψH2ψ : ⟪ψ₀, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ = (a : ℂ) := by
    rw [inner_hermitian_self_eq_expectation (hH₀.pow 2) ψ₀,
      show expectation ψ₀ (H₀ ^ 2) = a from (hamiltonianVariance_def ψ₀ H).symm]
  have hψz : ⟪ψ₀, z⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hψH2ψ, hψ.inner_self, mul_one, sub_self]
  have hz_norm : ‖z‖ = Real.sqrt (m₄ - a ^ 2) := by
    have h1 : ⟪(a : ℂ) • ψ₀, z⟫_ℂ = 0 := by rw [inner_smul_left, hψz, mul_zero]
    have hsum : m₄ = a ^ 2 + ‖z‖ ^ 2 := by
      rw [← hm₄_norm, show (H₀ ^ 2).toEuclideanLin ψ₀ = (a : ℂ) • ψ₀ + z from by simp [z],
        norm_sq_add_of_inner_eq_zero h1]
      simp [norm_smul, hψ.norm_eq_one, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg z)]; congr 1; linarith
  have hterm2_eq : ⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, v⟫_ℂ =
      ((‖x‖ ^ 2 * a : ℝ) : ℂ) + ⟪w, z⟫_ℂ * x := by
    have hxψ_z : ⟪x • ψ₀, z⟫_ℂ = 0 := by rw [inner_smul_left, hψz, mul_zero]
    have hw_aψ : ⟪w, (a : ℂ) • ψ₀⟫_ℂ = 0 := by rw [inner_smul_right, hwψ, mul_zero]
    have hinner : ⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ = starRingEnd ℂ x * (a : ℂ) + ⟪w, z⟫_ℂ := by
      rw [show v = x • ψ₀ + w from by simp [w],
        show (H₀ ^ 2).toEuclideanLin ψ₀ = (a : ℂ) • ψ₀ + z from by simp [z],
        inner_add_left, inner_add_right, inner_add_right, hxψ_z, hw_aψ,
        inner_smul_left, inner_smul_right, hψ.inner_self]
      ring
    change ⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * x = _
    rw [hinner, add_mul, show starRingEnd ℂ x * (a : ℂ) * x = ((‖x‖ ^ 2 * a : ℝ) : ℂ) from by
      rw [mul_assoc, mul_comm (a : ℂ) x, ← mul_assoc, mul_comm (starRingEnd ℂ x) x,
        Complex.mul_conj']; push_cast; ring]
  have hre2_abs : |(⟪w, z⟫_ℂ * x).re| ≤ ‖x‖ * ‖w‖ * Real.sqrt (m₄ - a ^ 2) := by
    calc
      |(⟪w, z⟫_ℂ * x).re| ≤ ‖⟪w, z⟫_ℂ * x‖ := Complex.abs_re_le_norm _
      _ = ‖⟪w, z⟫_ℂ‖ * ‖x‖ := norm_mul _ _
      _ ≤ (‖w‖ * ‖z‖) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm w z) (norm_nonneg x)
      _ = ‖x‖ * ‖w‖ * Real.sqrt (m₄ - a ^ 2) := by rw [hz_norm]; ring
  have hquad := quad_form_ineq_aux (r₁ := ‖x‖) (r₂ := ‖w‖) ha_nn hm₄_ge
  have hre2_eq : (⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, v⟫_ℂ).re =
      ‖x‖ ^ 2 * a + (⟪w, z⟫_ℂ * x).re := by rw [hterm2_eq, Complex.add_re, Complex.ofReal_re]
  have h2_bounds : (a - Real.sqrt m₄) * ‖v‖ ^ 2 ≤
      2 * (⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, v⟫_ℂ).re ∧
      2 * (⟪v, (H₀ ^ 2).toEuclideanLin ψ₀⟫_ℂ * ⟪ψ₀, v⟫_ℂ).re ≤
      (a + Real.sqrt m₄) * ‖v‖ ^ 2 := by
    rw [hre2_eq, hv_norm_sq]; obtain ⟨_, _⟩ := abs_le.mp hre2_abs
    constructor <;> linarith [hquad.1, hquad.2]
  have h1_nn : 0 ≤ 2 * ‖⟪ψ₀, H₀.toEuclideanLin v⟫_ℂ‖ ^ 2 := by positivity
  have h1_le : 2 * ‖⟪ψ₀, H₀.toEuclideanLin v⟫_ℂ‖ ^ 2 ≤ 2 * a * ‖v‖ ^ 2 := by
    have hsymmH₀ : H₀.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH₀
    have hcs : ‖⟪ψ₀, H₀.toEuclideanLin v⟫_ℂ‖ ≤ ‖H₀.toEuclideanLin ψ₀‖ * ‖v‖ := by
      rw [← hsymmH₀ ψ₀ v]; exact norm_inner_le_norm _ _
    have hsq : ‖⟪ψ₀, H₀.toEuclideanLin v⟫_ℂ‖ ^ 2 ≤ a * ‖v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (by rw [mul_pow, ha_norm])
    linarith
  rw [hre_form, abs_le]; constructor <;> linarith [h2_bounds.1, h2_bounds.2]

private lemma isPureStateVec_unit_comb {p q : ℝ} {ψ' u : EuclideanSpace ℂ (Fin d)}
    (hpq : p ^ 2 + q ^ 2 = 1) (hψ' : IsPureStateVec ψ') (hu : IsPureStateVec u)
    (horth : ⟪ψ', u⟫_ℂ = 0) :
    IsPureStateVec ((p : ℂ) • ψ' + (q : ℂ) • u) := by
  have h1 : ⟪(p : ℂ) • ψ', (q : ℂ) • u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hsq : ‖(p : ℂ) • ψ' + (q : ℂ) • u‖ ^ 2 = 1 := by
    rw [norm_sq_add_of_inner_eq_zero h1, norm_smul, norm_smul, hψ'.norm_eq_one, hu.norm_eq_one,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hpq]
  rw [isPureStateVec_iff]
  nlinarith [norm_nonneg ((p : ℂ) • ψ' + (q : ℂ) • u)]

/-- Trace pairing bound for `X_H` against the difference of two pure-state density matrices
(`PRL_main.tex:402`):
`|Re Tr(X_H (|φ⟩⟨φ| - |ψ₀⟩⟨ψ₀|))| ≤ 2 (⟨ΔH²⟩ + √⟨ΔH⁴⟩) d_tr(ψ₀, φ)`. -/
theorem abs_re_trace_doubleCommutator_mul_sub_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ φ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀)
    (hφ : IsPureStateVec φ) :
    |((doubleCommutator H ψ₀ * (pureStateMatrix φ - pureStateMatrix ψ₀)).trace).re| ≤
      2 * (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) *
        pureTraceDist ψ₀ φ := by
  let c : ℂ := ⟪ψ₀, φ⟫_ℂ
  let r : ℝ := ‖c‖
  let s : ℝ := pureTraceDist ψ₀ φ
  have hs_nn : 0 ≤ s := pureTraceDist_nonneg ψ₀ φ
  have hr_nn : 0 ≤ r := norm_nonneg c
  have hrs_sq : r ^ 2 + s ^ 2 = 1 := by
    simp [r, s, c, sq_pureTraceDist hψ hφ, pureFidelity_def]
  have hs_le_one : s ≤ 1 := pureTraceDist_le_one ψ₀ φ
  let B := hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)
  by_cases hs0 : s = 0
  · have hr1 : ‖c‖ = 1 := by
      have : r ^ 2 = 1 := by nlinarith
      dsimp [r] at this
      nlinarith [norm_nonneg c]
    have hnorm_sub : ‖φ - c • ψ₀‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ, hφ.norm_eq_one, norm_smul, hr1, hψ.norm_eq_one, mul_one,
        inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) φ ψ₀,
        show ⟪ψ₀, φ⟫_ℂ = c from rfl, Complex.mul_conj', hr1]
      norm_num
    have hφ_eq : φ = c • ψ₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (φ - c • ψ₀)]))
    have hmat_eq : pureStateMatrix φ = pureStateMatrix ψ₀ := by
      rw [hφ_eq, pureStateMatrix_smul_of_norm_eq_one hr1]
    simp [s, hs0, hmat_eq]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    let e : ℂ := if c = 0 then 1 else c / (r : ℂ)
    have he_norm : ‖e‖ = 1 := by
      by_cases hc0 : c = 0
      · simp [e, hc0]
      · simp only [e, hc0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nn]
        exact div_self (by simpa [r] using hc0)
    have hce : (r : ℂ) * e = c := by
      by_cases hc0 : c = 0
      · simp [e, r, hc0]
      · simp only [e, hc0, ↓reduceIte]
        exact mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr (by simpa [r] using hc0))
    let ψ' : EuclideanSpace ℂ (Fin d) := e • ψ₀
    have hψ'_pure : IsPureStateVec ψ' := by
      rw [isPureStateVec_iff, norm_smul, he_norm, one_mul, hψ.norm_eq_one]
    have hψ'_mat : pureStateMatrix ψ' = pureStateMatrix ψ₀ :=
      pureStateMatrix_smul_of_norm_eq_one he_norm ψ₀
    have hψ'φ : ⟪ψ', φ⟫_ℂ = (r : ℂ) := by
      have he_conj : starRingEnd ℂ e * e = 1 := by
        rw [mul_comm, Complex.mul_conj', he_norm, Complex.ofReal_one, one_pow]
      calc
        ⟪ψ', φ⟫_ℂ = starRingEnd ℂ e * ⟪ψ₀, φ⟫_ℂ := by simp [ψ', inner_smul_left]
        _ = starRingEnd ℂ e * ((r : ℂ) * e) := by rw [hce]
        _ = (r : ℂ) := by rw [← mul_assoc, mul_comm (starRingEnd ℂ e) (r : ℂ), mul_assoc,
          he_conj, mul_one]
    let w : EuclideanSpace ℂ (Fin d) := φ - (r : ℂ) • ψ'
    have hψ'w : ⟪ψ', w⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hψ'φ, hψ'_pure.inner_self, mul_one, sub_self]
    have hw_norm : ‖w‖ = s := by
      have h1 : ⟪(r : ℂ) • ψ', w⟫_ℂ = 0 := by rw [inner_smul_left, hψ'w, mul_zero]
      have hsq : 1 = r ^ 2 + ‖w‖ ^ 2 := by
        rw [← one_pow 2, ← hφ.norm_eq_one, show φ = (r : ℂ) • ψ' + w from by simp [w],
          norm_sq_add_of_inner_eq_zero h1]
        simp [norm_smul, hψ'_pure.norm_eq_one, sq_abs]
      nlinarith [norm_nonneg w]
    let u : EuclideanSpace ℂ (Fin d) := (s⁻¹ : ℂ) • w
    have hu_pure : IsPureStateVec u := by
      rw [isPureStateVec_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_nn,
        hw_norm, inv_mul_cancel₀ hs_pos.ne']
    have hψ'u : ⟪ψ', u⟫_ℂ = 0 := by rw [inner_smul_right, hψ'w, mul_zero]
    have hφ_decomp : φ = (r : ℂ) • ψ' + (s : ℂ) • u := by
      simp [u, w, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
    let p : ℝ := Real.sqrt ((1 - s) / 2)
    let q : ℝ := Real.sqrt ((1 + s) / 2)
    have hp_sq : p ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have hq_sq : q ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hpq_prod : 2 * p * q = r := by
      have h2pq_sq : (2 * p * q) ^ 2 = r ^ 2 := by
        calc
          (2 * p * q) ^ 2 = 4 * p ^ 2 * q ^ 2 := by ring
          _ = 4 * ((1 - s) / 2) * ((1 + s) / 2) := by rw [hp_sq, hq_sq]
          _ = r ^ 2 := by linarith
      exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) hr_nn).mp h2pq_sq
    let v₁ : EuclideanSpace ℂ (Fin d) := (p : ℂ) • ψ' + (q : ℂ) • u
    let v₂ : EuclideanSpace ℂ (Fin d) := (-q : ℂ) • ψ' + (p : ℂ) • u
    have hv₁_pure : IsPureStateVec v₁ :=
      isPureStateVec_unit_comb (by linarith) hψ'_pure hu_pure hψ'u
    have hv₂_pure : IsPureStateVec v₂ := by
      simpa [v₂] using isPureStateVec_unit_comb (by linarith : (-q) ^ 2 + p ^ 2 = 1)
        hψ'_pure hu_pure hψ'u
    have hmat_diff : pureStateMatrix φ - pureStateMatrix ψ₀ =
        (s : ℂ) • (pureStateMatrix v₁ - pureStateMatrix v₂) := by
      rw [← hψ'_mat]; ext i j
      simp only [pureStateMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hφ_decomp, v₁, v₂, PiLp.add_apply, PiLp.smul_apply, RCLike.star_def, star_add,
        star_mul', star_neg, Complex.conj_ofReal]
      have hrs_c : ((r : ℂ) ^ 2 - 1) = -((s : ℂ) ^ 2) := by
        have : (r : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hrs_sq
        linear_combination this
      have hpq_diff_c : (p : ℂ) ^ 2 - (q : ℂ) ^ 2 = -(s : ℂ) := by
        exact_mod_cast (by linarith : p ^ 2 - q ^ 2 = -s)
      have hpq_prod_c : 2 * (p : ℂ) * (q : ℂ) = (r : ℂ) := by exact_mod_cast hpq_prod
      linear_combination (ψ' i * starRingEnd ℂ (ψ' j)) * hrs_c -
        (s : ℂ) * (ψ' i * starRingEnd ℂ (ψ' j)) * hpq_diff_c -
        (s : ℂ) * (ψ' i * starRingEnd ℂ (u j) + u i * starRingEnd ℂ (ψ' j)) * hpq_prod_c +
        (s : ℂ) * (u i * starRingEnd ℂ (u j)) * hpq_diff_c
    have hre_eq : ((doubleCommutator H ψ₀ * (pureStateMatrix φ - pureStateMatrix ψ₀)).trace).re =
        s * ((⟪v₁, (doubleCommutator H ψ₀).toEuclideanLin v₁⟫_ℂ).re -
          (⟪v₂, (doubleCommutator H ψ₀).toEuclideanLin v₂⟫_ℂ).re) := by
      have hv (v : EuclideanSpace ℂ (Fin d)) :
          ((doubleCommutator H ψ₀ * pureStateMatrix v).trace).re =
            (⟪v, (doubleCommutator H ψ₀).toEuclideanLin v⟫_ℂ).re := by
        rw [Matrix.trace_mul_comm, ← expectation_eq_re_trace, expectation_def]
      rw [hmat_diff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_sub,
        Matrix.trace_sub, Complex.sub_re, hv v₁, hv v₂]
    have hbd1 : |(⟪v₁, (doubleCommutator H ψ₀).toEuclideanLin v₁⟫_ℂ).re| ≤ B := by
      simpa [B, hv₁_pure.norm_eq_one] using abs_inner_doubleCommutator_le hH hψ v₁
    have hbd2 : |(⟪v₂, (doubleCommutator H ψ₀).toEuclideanLin v₂⟫_ℂ).re| ≤ B := by
      simpa [B, hv₂_pure.norm_eq_one] using abs_inner_doubleCommutator_le hH hψ v₂
    rw [hre_eq, abs_mul, abs_of_nonneg hs_nn]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hbd1 hbd2)) hs_nn).trans_eq
      (by ring)

end DoubleCommutator

/-! ### 2. Fidelity Evolution and Second-Derivative Integration -/

section FidelityEvolution

variable {d : ℕ}

/-- Fidelity `F(t) = |⟨ψ₀ | ψ_t⟩|²` along Schrödinger evolution under a Hermitian
Hamiltonian `H`. -/
noncomputable def fidelityEvolution (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) : ℝ :=
  pureFidelity ψ₀ (evolveVec H hH t ψ₀)

theorem fidelityEvolution_def (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    fidelityEvolution H hH ψ₀ t = pureFidelity ψ₀ (evolveVec H hH t ψ₀) :=
  rfl

/-- Fidelity `F(t) = |⟨a | e^{-i diag(λ) t} a⟩|²` along eigenbasis Schrödinger evolution. -/
noncomputable def eigenFidelityEvolution (lam : Fin d → ℝ)
    (a : EuclideanSpace ℂ (Fin d)) (t : ℝ) : ℝ :=
  pureFidelity a (eigenEvolveVec lam t a)

theorem eigenFidelityEvolution_def (lam : Fin d → ℝ)
    (a : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    eigenFidelityEvolution lam a t = pureFidelity a (eigenEvolveVec lam t a) :=
  rfl

/-- Fidelity evolution under a Hermitian Hamiltonian `H` equals eigenbasis fidelity evolution
with eigenvalues `hH.eigenvalues` and state vector `toEigenbasis H hH ψ₀`. -/
theorem fidelityEvolution_eq_eigenFidelityEvolution {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    fidelityEvolution H hH ψ₀ t =
      eigenFidelityEvolution hH.eigenvalues (toEigenbasis H hH ψ₀) t := by
  rw [fidelityEvolution_def, eigenFidelityEvolution_def,
    ← pureFidelity_toEigenbasis H hH ψ₀ (evolveVec H hH t ψ₀), toEigenbasis_evolveVec]

private lemma complex_exp_I_mul_ofReal_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma re_sum_exp_mul_sum_exp (w₁ w₂ lam : Fin d → ℝ) (t : ℝ) :
    ((∑ j : Fin d, (w₁ j : ℂ) * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))) *
        (∑ k : Fin d, (w₂ k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)))).re =
      ∑ j : Fin d, ∑ k : Fin d, w₁ j * w₂ k * Real.cos ((lam j - lam k) * t) := by
  have hprod :
      (∑ j : Fin d, (w₁ j : ℂ) * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ))) *
        (∑ k : Fin d, (w₂ k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))) =
      ∑ j : Fin d, ∑ k : Fin d, ((w₁ j * w₂ k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((lam j - lam k) * t : ℝ) : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Complex.I * (((lam j - lam k) * t : ℝ) : ℂ) =
      Complex.I * (lam j : ℂ) * (t : ℂ) + -Complex.I * (lam k : ℂ) * (t : ℂ) from by
      push_cast; ring, Complex.exp_add]
    push_cast; ring
  rw [hprod, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      complex_exp_I_mul_ofReal_re]

private lemma norm_sum_exp_sq (w lam : Fin d → ℝ) (t : ℝ) :
    ‖∑ k : Fin d, (w k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))‖ ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, w j * w k * Real.cos ((lam j - lam k) * t) := by
  let z : ℂ := ∑ k : Fin d, (w k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))
  have hnorm_sq : ‖z‖ ^ 2 = (star z * z).re := by
    have hmul : star z * z = (‖z‖ ^ 2 : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj']
    rw [hmul, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hstar : star z =
      ∑ j : Fin d, (w j : ℂ) * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
    simp only [z, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    rw [RCLike.star_def, Complex.conj_ofReal, hexp, mul_comm]
  change ‖z‖ ^ 2 = _
  rw [hnorm_sq, hstar]
  exact re_sum_exp_mul_sum_exp w w lam t

/-- Cosine double-sum formula for eigenbasis fidelity evolution:
`F(t) = ∑_j ∑_k ‖a j‖² ‖a k‖² cos((λ_j - λ_k) t)`. -/
theorem eigenFidelityEvolution_eq_sum_cos (lam : Fin d → ℝ)
    (a : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    eigenFidelityEvolution lam a t =
      ∑ j : Fin d, ∑ k : Fin d, ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * Real.cos ((lam j - lam k) * t) := by
  rw [eigenFidelityEvolution_def, pureFidelity_def, inner_eigenEvolveVec]
  have h := norm_sum_exp_sq (fun k ↦ ‖a k‖ ^ 2) lam t
  push_cast at h
  exact h

/-- First derivative of `fidelityEvolution H hH ψ₀` at time `t`. -/
theorem hasDerivAt_fidelityEvolution {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    HasDerivAt (fidelityEvolution H hH ψ₀)
      (- ∑ j : Fin d, ∑ k : Fin d,
        ‖toEigenbasis H hH ψ₀ j‖ ^ 2 * ‖toEigenbasis H hH ψ₀ k‖ ^ 2 *
          (hH.eigenvalues j - hH.eigenvalues k) *
          Real.sin ((hH.eigenvalues j - hH.eigenvalues k) * t)) t := by
  let a := toEigenbasis H hH ψ₀
  let lam := hH.eigenvalues
  have hfun : fidelityEvolution H hH ψ₀ = fun τ ↦ ∑ j : Fin d, ∑ k : Fin d,
      ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * Real.cos ((lam j - lam k) * τ) := by
    funext τ; rw [fidelityEvolution_eq_eigenFidelityEvolution, eigenFidelityEvolution_eq_sum_cos]
  rw [hfun]
  have hterm : ∀ j k : Fin d,
      HasDerivAt (fun τ ↦ ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * Real.cos ((lam j - lam k) * τ))
        (-(‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) * Real.sin ((lam j - lam k) * t))) t := by
    intro j k
    have hlin : HasDerivAt (fun τ ↦ (lam j - lam k) * τ) (lam j - lam k) t := by
      simpa using (hasDerivAt_id t).const_mul (lam j - lam k)
    exact (((Real.hasDerivAt_cos ((lam j - lam k) * t)).comp t hlin).const_mul
      (‖a j‖ ^ 2 * ‖a k‖ ^ 2)).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun τ ↦ ∑ j : Fin d, ∑ k : Fin d, ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * Real.cos ((lam j - lam k) * τ))
      (∑ j : Fin d, ∑ k : Fin d,
        -(‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) * Real.sin ((lam j - lam k) * t))) t :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ hterm j k
  convert hsum using 1
  dsimp only [a, lam]; simp [Finset.sum_neg_distrib]

/-- The first derivative of `fidelityEvolution H hH ψ₀` vanishes at `t = 0`. -/
theorem deriv_fidelityEvolution_zero {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    deriv (fidelityEvolution H hH ψ₀) 0 = 0 := by
  rw [(hasDerivAt_fidelityEvolution hH ψ₀ 0).deriv]; simp

private lemma toEigenbasis_pow_toEuclideanLin (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (m : ℕ) (ψ : EuclideanSpace ℂ (Fin d)) :
    toEigenbasis H hH ((H ^ m).toEuclideanLin ψ) =
      (diagonalHamiltonian hH.eigenvalues ^ m).toEuclideanLin (toEigenbasis H hH ψ) := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, toEigenbasis_toEuclideanLin, ih,
      pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Second-derivative identity (, `PRL_main.tex:367`):
`F''(t) = Re Tr(X_H |ψ_t⟩⟨ψ_t|)`. -/
theorem hasDerivAt_deriv_fidelityEvolution {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    HasDerivAt (deriv (fidelityEvolution H hH ψ₀))
      (((doubleCommutator H ψ₀ * pureStateMatrix (evolveVec H hH t ψ₀)).trace).re) t := by
  let a := toEigenbasis H hH ψ₀
  let lam := hH.eigenvalues
  have hderiv_fun : deriv (fidelityEvolution H hH ψ₀) = fun τ ↦
      - ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) * Real.sin ((lam j - lam k) * τ) := by
    funext τ; exact (hasDerivAt_fidelityEvolution hH ψ₀ τ).deriv
  have hterm : ∀ j k : Fin d,
      HasDerivAt (fun τ ↦ ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) *
          Real.sin ((lam j - lam k) * τ))
        (‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) ^ 2 * Real.cos ((lam j - lam k) * t)) t := by
    intro j k
    have hlin : HasDerivAt (fun τ ↦ (lam j - lam k) * τ) (lam j - lam k) t := by
      simpa using (hasDerivAt_id t).const_mul (lam j - lam k)
    exact (((Real.hasDerivAt_sin ((lam j - lam k) * t)).comp t hlin).const_mul
      (‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k))).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun τ ↦ - ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) * Real.sin ((lam j - lam k) * τ))
      (- ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j - lam k) ^ 2 * Real.cos ((lam j - lam k) * t)) t :=
    (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ hterm j k).neg
  rw [hderiv_fun]
  convert hsum using 1
  rw [re_trace_doubleCommutator_mul_pureStateMatrix hH ψ₀ (evolveVec H hH t ψ₀)]
  have h1 : ⟪ψ₀, H.toEuclideanLin (evolveVec H hH t ψ₀)⟫_ℂ =
      ∑ k : Fin d, ((‖a k‖ ^ 2 * lam k : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
    rw [← inner_toEigenbasis H hH, toEigenbasis_toEuclideanLin, toEigenbasis_evolveVec]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, diagonalHamiltonian_def,
      Matrix.mulVec_diagonal, eigenEvolveVec_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (lam k : ℂ) * (a k * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ))) * star (a k)
        = (a k * star (a k)) * (lam k : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
          ring
      _ = ((‖a k‖ ^ 2 * lam k : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
          rw [RCLike.star_def, Complex.mul_conj']; push_cast; ring
  have h1_sq : 2 * ‖⟪ψ₀, H.toEuclideanLin (evolveVec H hH t ψ₀)⟫_ℂ‖ ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d,
        2 * ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * lam j * lam k * Real.cos ((lam j - lam k) * t) := by
    rw [h1, norm_sum_exp_sq (fun k ↦ ‖a k‖ ^ 2 * lam k) lam t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2a : ⟪evolveVec H hH t ψ₀, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ =
      ∑ j : Fin d, ((‖a j‖ ^ 2 * lam j ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
    rw [← inner_toEigenbasis H hH, toEigenbasis_evolveVec, toEigenbasis_pow_toEuclideanLin]
    have hdiag2 : diagonalHamiltonian lam ^ 2 = Matrix.diagonal fun j ↦ (lam j : ℂ) ^ 2 := by
      simp [diagonalHamiltonian_def, Matrix.diagonal_pow]
    rw [hdiag2]
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      eigenEvolveVec_apply, RCLike.inner_apply, map_mul, ← RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : star (Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
    rw [hexp]
    calc
      (lam j : ℂ) ^ 2 * a j * (star (a j) * Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)))
        = (a j * star (a j)) * (lam j : ℂ) ^ 2 *
            Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by ring
      _ = ((‖a j‖ ^ 2 * lam j ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam j : ℂ) * (t : ℂ)) := by
          rw [RCLike.star_def, Complex.mul_conj']; push_cast; ring
  have h2b : ⟪ψ₀, evolveVec H hH t ψ₀⟫_ℂ =
      ∑ k : Fin d, (‖a k‖ ^ 2 : ℂ) * Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) := by
    rw [← inner_toEigenbasis H hH, toEigenbasis_evolveVec, inner_eigenEvolveVec]
  have h2_re : (⟪evolveVec H hH t ψ₀, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ *
      ⟪ψ₀, evolveVec H hH t ψ₀⟫_ℂ).re =
      ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * lam j ^ 2 * Real.cos ((lam j - lam k) * t) := by
    rw [h2a, h2b]
    have h := re_sum_exp_mul_sum_exp (fun j ↦ ‖a j‖ ^ 2 * lam j ^ 2) (fun k ↦ ‖a k‖ ^ 2) lam t
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, mul_right_comm] using h
  have h2_sym : 2 * (⟪evolveVec H hH t ψ₀, (H ^ 2).toEuclideanLin ψ₀⟫_ℂ *
      ⟪ψ₀, evolveVec H hH t ψ₀⟫_ℂ).re =
      ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * (lam j ^ 2 + lam k ^ 2) * Real.cos ((lam j - lam k) * t) := by
    rw [h2_re, two_mul]
    have hswap : (∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * lam j ^ 2 * Real.cos ((lam j - lam k) * t)) =
      ∑ j : Fin d, ∑ k : Fin d,
        ‖a j‖ ^ 2 * ‖a k‖ ^ 2 * lam k ^ 2 * Real.cos ((lam j - lam k) * t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (lam k - lam j) * t = -((lam j - lam k) * t) by ring, Real.cos_neg]; ring
    conv_lhs => enter [2]; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1_sq, h2_sym, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Second-derivative bound (, `PRL_main.tex:399`):
`F''(t) ≤ -2 ⟨ΔH²⟩ + 2 (⟨ΔH²⟩ + √⟨ΔH⁴⟩) d_tr(ψ₀, ψ_t)`. -/
theorem secondDeriv_fidelityEvolution_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (t : ℝ) :
    deriv (deriv (fidelityEvolution H hH ψ₀)) t ≤
      -2 * hamiltonianVariance ψ₀ H +
        2 * (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) *
          pureTraceDist ψ₀ (evolveVec H hH t ψ₀) := by
  rw [(hasDerivAt_deriv_fidelityEvolution hH ψ₀ t).deriv]
  have hsplit : ((doubleCommutator H ψ₀ * pureStateMatrix (evolveVec H hH t ψ₀)).trace).re =
      ((doubleCommutator H ψ₀ * pureStateMatrix ψ₀).trace).re +
        ((doubleCommutator H ψ₀ *
          (pureStateMatrix (evolveVec H hH t ψ₀) - pureStateMatrix ψ₀)).trace).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel]
  rw [hsplit, re_trace_doubleCommutator_mul_self hH hψ]
  have hle :
      ((doubleCommutator H ψ₀ *
        (pureStateMatrix (evolveVec H hH t ψ₀) - pureStateMatrix ψ₀)).trace).re ≤
      2 * (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) *
        pureTraceDist ψ₀ (evolveVec H hH t ψ₀) :=
    (le_abs_self _).trans
      (abs_re_trace_doubleCommutator_mul_sub_le hH hψ (isPureStateVec_evolveVec hH hψ))
  linarith

/-- First-derivative bound (, `PRL_main.tex:417`): if `d_tr(ψ₀, ψ_s) ≤ ε`
for all `s ∈ [0, T]`, then for all `t ∈ [0, T]`,
`F'(t) ≤ (-2 ⟨ΔH²⟩ + 2 (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ε) t`. -/
theorem deriv_fidelityEvolution_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) {T ε t : ℝ}
    (hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀ (evolveVec H hH s ψ₀) ≤ ε)
    (ht : t ∈ Set.Icc 0 T) :
    deriv (fidelityEvolution H hH ψ₀) t ≤
      (-2 * hamiltonianVariance ψ₀ H +
        2 * (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε) * t := by
  let B := hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)
  let c := -2 * hamiltonianVariance ψ₀ H + 2 * B * ε
  let g : ℝ → ℝ := fun s ↦ deriv (fidelityEvolution H hH ψ₀) s - c * s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (deriv (deriv (fidelityEvolution H hH ψ₀)) s - c) s := by
    intro s
    have h1 := hasDerivAt_deriv_fidelityEvolution hH ψ₀ s
    have h1' : HasDerivAt (deriv (fidelityEvolution H hH ψ₀))
        (deriv (deriv (fidelityEvolution H hH ψ₀)) s) s := by rwa [h1.deriv]
    exact h1'.sub (by simpa using (hasDerivAt_id s).const_mul c)
  have hg_anti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hg_deriv s).deriv]
    have h2 := secondDeriv_fidelityEvolution_le hH hψ s
    have hB_nn : 0 ≤ B := add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _)
    have hs_bd := hbound s (interior_subset hs)
    have hle : -2 * hamiltonianVariance ψ₀ H +
        2 * B * pureTraceDist ψ₀ (evolveVec H hH s ψ₀) ≤ c := by dsimp [c]; nlinarith
    linarith
  have hgt : g t ≤ g 0 := hg_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hg0 : g 0 = 0 := by simp [g, deriv_fidelityEvolution_zero hH ψ₀]
  rw [hg0] at hgt; dsimp [g] at hgt; linarith

/-- Fidelity upper bound (, `PRL_main.tex:418`): if `d_tr(ψ₀, ψ_s) ≤ ε`
for all `s ∈ [0, T]`, then for all `t ∈ [0, T]`,
`F(t) ≤ 1 - (⟨ΔH²⟩ - (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ε) t²`. -/
theorem fidelityEvolution_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) {T ε t : ℝ}
    (hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀ (evolveVec H hH s ψ₀) ≤ ε)
    (ht : t ∈ Set.Icc 0 T) :
    fidelityEvolution H hH ψ₀ t ≤
      1 - (hamiltonianVariance ψ₀ H -
        (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε) * t ^ 2 := by
  let c' := hamiltonianVariance ψ₀ H -
    (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε
  let h : ℝ → ℝ := fun s ↦ fidelityEvolution H hH ψ₀ s - (1 - c' * s ^ 2)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h
      (deriv (fidelityEvolution H hH ψ₀) s + 2 * c' * s) s := by
    intro s
    have h1 := hasDerivAt_fidelityEvolution hH ψ₀ s
    have h1' : HasDerivAt (fidelityEvolution H hH ψ₀)
        (deriv (fidelityEvolution H hH ψ₀) s) s := by rwa [h1.deriv]
    have hsq : HasDerivAt (fun x : ℝ ↦ 1 - c' * x ^ 2) (-2 * c' * s) s := by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      exact ((hasDerivAt_const s 1).sub (hpow.const_mul c')).congr_deriv (by ring)
    exact (h1'.sub hsq).congr_deriv (by ring)
  have hh_anti : AntitoneOn h (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hh_deriv s).deriv]
    have hd := deriv_fidelityEvolution_le hH hψ hbound (interior_subset hs)
    have hceq : -2 * hamiltonianVariance ψ₀ H +
        2 * (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε =
        -2 * c' := by dsimp [c']; ring
    rw [hceq] at hd; linarith
  have hht : h t ≤ h 0 := hh_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hh0 : h 0 = 0 := by simp [h, fidelityEvolution_def, evolveVec_zero, pureFidelity_self hψ]
  rw [hh0] at hht; dsimp [h] at hht; linarith

/-- Squared trace-distance lower bound on `[0, T]` under `∀ s ∈ [0, T], d_tr(ψ₀, ψ_s) ≤ ε`. -/
theorem le_pureTraceDist_sq_of_forall_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) {T ε t : ℝ}
    (hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀ (evolveVec H hH s ψ₀) ≤ ε)
    (ht : t ∈ Set.Icc 0 T) :
    (hamiltonianVariance ψ₀ H -
        (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε) * t ^ 2 ≤
      pureTraceDist ψ₀ (evolveVec H hH t ψ₀) ^ 2 := by
  have hfid := fidelityEvolution_le hH hψ hbound ht
  rw [fidelityEvolution_def] at hfid
  rw [sq_pureTraceDist hψ (isPureStateVec_evolveVec hH hψ)]
  linarith

end FidelityEvolution

/-! ### 3. Inverse Quantum Speed Limit and Strict Monotonicity -/

section InverseSpeedLimit

variable {d : ℕ}

/-- Critical trace-distance scale `ε_* = ⟨ΔH²⟩ / (⟨ΔH²⟩ + √⟨ΔH⁴⟩)`
(, `PRL_main.tex:292`). -/
noncomputable def criticalScale (ψ₀ : EuclideanSpace ℂ (Fin d))
    (H : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  hamiltonianVariance ψ₀ H /
    (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H))

theorem criticalScale_def (ψ₀ : EuclideanSpace ℂ (Fin d)) (H : Matrix (Fin d) (Fin d) ℂ) :
    criticalScale ψ₀ H =
      hamiltonianVariance ψ₀ H /
        (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) :=
  rfl

/-- The critical scale `criticalScale ψ₀ H` is nonnegative for any Hermitian Hamiltonian `H`. -/
theorem criticalScale_nonneg {ψ₀ : EuclideanSpace ℂ (Fin d)} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    0 ≤ criticalScale ψ₀ H :=
  div_nonneg (hamiltonianVariance_nonneg hH)
    (add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _))

/-- The critical scale `criticalScale ψ₀ H` is at most `1` for any Hermitian Hamiltonian `H`. -/
theorem criticalScale_le_one {ψ₀ : EuclideanSpace ℂ (Fin d)} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    criticalScale ψ₀ H ≤ 1 := by
  rw [criticalScale_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _))

/-- Invariance of `criticalScale` under unitary transformation to the eigenbasis of `H`. -/
theorem criticalScale_eq_eigenbasis {ψ₀ : EuclideanSpace ℂ (Fin d)}
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hψ : IsPureStateVec ψ₀) :
    criticalScale ψ₀ H =
      criticalScale (toEigenbasis H hH ψ₀) (diagonalHamiltonian hH.eigenvalues) := by
  rw [criticalScale_def, criticalScale_def, hamiltonianVariance_eq_eigenbasis hH hψ,
    hamiltonianFourthMoment_eq_eigenbasis hH hψ]

/-- Non-eigenstate equivalence for positive variance (,
`PRL_main.tex:297`): for a pure state `ψ₀`, `0 < ⟨ΔH²⟩` iff `ψ₀` is not an eigenstate of `H`. -/
theorem hamiltonianVariance_pos_iff_not_eigenstate {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) :
    0 < hamiltonianVariance ψ₀ H ↔ ¬ ∃ E : ℂ, H.toEuclideanLin ψ₀ = E • ψ₀ := by
  have hshift_eq : ∀ ψ : EuclideanSpace ℂ (Fin d),
      (shiftedHamiltonian ψ₀ H).toEuclideanLin ψ =
        H.toEuclideanLin ψ - (expectation ψ₀ H : ℂ) • ψ := fun ψ ↦ by
    ext i
    simp [shiftedHamiltonian_def, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hamiltonianVariance_eq_norm_sq hH, sq_pos_iff, norm_ne_zero_iff, not_iff_not]
  refine ⟨fun h0 ↦ ⟨(expectation ψ₀ H : ℂ), by
      simpa [hshift_eq, sub_eq_zero] using h0⟩, ?_⟩
  rintro ⟨E, hE⟩
  have hinner : ⟪ψ₀, H.toEuclideanLin ψ₀⟫_ℂ = E := by
    rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ.norm_eq_one]; simp
  have him : E.im = 0 := Complex.conj_eq_iff_im.mp (by
    rw [← hinner, inner_conj_symm, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) ψ₀ ψ₀])
  have hc : (expectation ψ₀ H : ℂ) = E := Complex.ext (by simp [expectation_def, hinner])
    (by simp [him])
  simp [hshift_eq, hc, hE]

private lemma evolvePureState_zero (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (ψ₀ : PureState d) :
    evolvePureState H hH 0 ψ₀ = ψ₀ :=
  Subtype.ext (by simp [evolvePureState_coe, evolveVec_zero])

private lemma pos_params_of_lt_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : EuclideanSpace ℂ (Fin d)) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀ H) :
    0 < hamiltonianVariance ψ₀ H ∧
      0 < hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H) ∧
      0 < hamiltonianVariance ψ₀ H -
        (hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)) * ε := by
  let A := hamiltonianVariance ψ₀ H
  let B := hamiltonianVariance ψ₀ H + Real.sqrt (hamiltonianFourthMoment ψ₀ H)
  have hcrit_pos : 0 < A / B := hε₀.trans hε_lt
  have hA_pos : 0 < A := by
    by_contra hA_le
    have hA0 : A = 0 := le_antisymm (not_lt.mp hA_le) (hamiltonianVariance_nonneg hH)
    simp [hA0] at hcrit_pos
  have hB_pos : 0 < B := by
    by_contra hB_le
    have hB0 : B = 0 := le_antisymm (not_lt.mp hB_le)
      (add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _))
    simp [hB0] at hcrit_pos
  have hdiff_pos : 0 < A - B * ε := by
    have hlt : ε * B < A := (lt_div_iff₀ hB_pos).mp hε_lt
    linarith
  exact ⟨hA_pos, hB_pos, hdiff_pos⟩

/-- Finiteness of exit time below the critical scale (,
`PRL_main.tex:294`): for `0 < ε < ε_*`, the trajectory `t ↦ evolvePureState H hH t ψ₀` leaves
the open `ε`-ball around `ψ₀` in finite positive time. -/
theorem hasFiniteExitTime_of_lt_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀.1 H) :
    HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
  obtain ⟨_, _, hdiff_pos⟩ := pos_params_of_lt_criticalScale hH ψ₀.1 hε₀ hε_lt
  let c' := hamiltonianVariance ψ₀.1 H -
    (hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)) * ε
  let T : ℝ := ε / Real.sqrt c' + 1
  have hT_pos : 0 < T := by positivity
  by_contra hnot
  rw [hasFiniteExitTime_iff, Set.not_nonempty_iff_eq_empty] at hnot
  have hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀.1 (evolveVec H hH s ψ₀.1) ≤ ε := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · simp [evolveVec_zero, pureTraceDist_self ψ₀.2, hε₀.le]
    · by_contra! hgt
      have hmem : s ∈ exitTimeSet (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
        rw [mem_exitTimeSet, PureState.dist_eq, evolvePureState_coe]
        exact ⟨hs_pos, hgt.le⟩
      rw [hnot] at hmem
      exact hmem
  have hsq := le_pureTraceDist_sq_of_forall_le hH ψ₀.2 hbound ⟨hT_pos.le, le_rfl⟩
  have hT_le : pureTraceDist ψ₀.1 (evolveVec H hH T ψ₀.1) ≤ ε := hbound T ⟨hT_pos.le, le_rfl⟩
  have hsq_le : pureTraceDist ψ₀.1 (evolveVec H hH T ψ₀.1) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (pureTraceDist_nonneg _ _) (hbound T ⟨hT_pos.le, le_rfl⟩) 2
  have hT_sq : c' * T ^ 2 > ε ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt c' := Real.sqrt_pos.mpr hdiff_pos
    have hmul : ε < T * Real.sqrt c' := (div_lt_iff₀ hsqrt_pos).mp (lt_add_one _)
    calc
      ε ^ 2 < (T * Real.sqrt c') ^ 2 := pow_lt_pow_left₀ hmul hε₀.le (by norm_num)
      _ = c' * T ^ 2 := by rw [mul_pow, Real.sq_sqrt hdiff_pos.le]; ring
  linarith

/-- Exit-time upper bound (, `PRL_main.tex:299`) in denominator-root
form: for `0 < ε < ε_*`,
`t_exit(ε) ≤ ε / √(⟨ΔH²⟩ - (⟨ΔH²⟩ + √⟨ΔH⁴⟩) ε)`. -/
theorem exitTime_le_div_sqrt_of_lt_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀.1 H) :
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      ε / Real.sqrt (hamiltonianVariance ψ₀.1 H -
        (hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)) * ε) := by
  obtain ⟨_, _, hdiff_pos⟩ := pos_params_of_lt_criticalScale hH ψ₀.1 hε₀ hε_lt
  have hfin := hasFiniteExitTime_of_lt_criticalScale hH ψ₀ hε₀ hε_lt
  let x : ℝ → PureState d := fun t ↦ evolvePureState H hH t ψ₀
  let τ := exitTime x ψ₀ ε
  have hbound : ∀ s ∈ Set.Icc 0 τ, pureTraceDist ψ₀.1 (evolveVec H hH s ψ₀.1) ≤ ε := fun s hs ↦ by
    simpa [x, PureState.dist_eq, evolvePureState_coe] using dist_le_of_le_exitTime
      (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε₀ hs.1 hs.2
  have hsq := le_pureTraceDist_sq_of_forall_le hH ψ₀.2 hbound ⟨exitTime_nonneg x ψ₀ ε, le_rfl⟩
  have hτ_eq : pureTraceDist ψ₀.1 (evolveVec H hH τ ψ₀.1) = ε := by
    simpa [x, PureState.dist_eq, evolvePureState_coe] using dist_exitTime_eq
      (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε₀ hfin
  rw [hτ_eq] at hsq
  let c' := hamiltonianVariance ψ₀.1 H -
    (hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)) * ε
  have hsqrt_pos : 0 < Real.sqrt c' := Real.sqrt_pos.mpr hdiff_pos
  have hprod_sq : (τ * Real.sqrt c') ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdiff_pos.le, mul_comm]; exact hsq
  exact (le_div_iff₀ hsqrt_pos).mpr (by nlinarith)

/-- Inverse quantum speed limit (, ,
`PRL_main.tex:299`): for `0 < ε < ε_*`,
`t_exit(ε) ≤ (ε / √⟨ΔH²⟩) (1 - ε / ε_*)^{-1/2}`. -/
theorem exitTime_le_of_lt_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀.1 H) :
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      (ε / Real.sqrt (hamiltonianVariance ψ₀.1 H)) *
        (1 - ε / criticalScale ψ₀.1 H) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hA_pos, _, hdiff_pos⟩ := pos_params_of_lt_criticalScale hH ψ₀.1 hε₀ hε_lt
  have hle := exitTime_le_div_sqrt_of_lt_criticalScale hH ψ₀ hε₀ hε_lt
  let A := hamiltonianVariance ψ₀.1 H
  let B := hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)
  have hfactor : A - B * ε = A * (1 - ε / criticalScale ψ₀.1 H) := by
    rw [criticalScale_def]; change A - B * ε = A * (1 - ε / (A / B))
    rw [div_div_eq_mul_div, mul_sub, mul_one, mul_div_cancel₀ _ hA_pos.ne']; ring
  have h1_pos : 0 < 1 - ε / criticalScale ψ₀.1 H :=
    (mul_pos_iff_of_pos_left hA_pos).mp (hfactor ▸ hdiff_pos)
  refine hle.trans_eq ?_
  rw [hfactor, Real.sqrt_mul hA_pos.le, Real.rpow_neg h1_pos.le, ← Real.sqrt_eq_rpow]
  ring

/-- For a diagonal Hamiltonian `diagonalHamiltonian lam`, general Hermitian evolution `evolveVec`
agrees identically with eigenbasis evolution `eigenEvolveVec lam`. -/
@[simp]
theorem evolveVec_diagonalHamiltonian (lam : Fin d → ℝ) (t : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin d)) :
    evolveVec (diagonalHamiltonian lam) (isHermitian_diagonalHamiltonian lam) t ψ₀ =
      eigenEvolveVec lam t ψ₀ := by
  let D := diagonalHamiltonian lam
  have hD : D.IsHermitian := isHermitian_diagonalHamiltonian lam
  let e : Fin d → EuclideanSpace ℂ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let w : Fin d → EuclideanSpace ℂ (Fin d) := fun k ↦ fromEigenbasis D hD (e k)
  have he_inner : ∀ (k : Fin d) (u : EuclideanSpace ℂ (Fin d)), ⟪e k, u⟫_ℂ = u k := by
    intro k u
    simp [e, EuclideanSpace.inner_single_left]
  have hcoord : ∀ (k : Fin d) (v : EuclideanSpace ℂ (Fin d)),
      (toEigenbasis D hD v) k = ⟪w k, v⟫_ℂ := by
    intro k v
    rw [← he_inner k (toEigenbasis D hD v),
      show e k = toEigenbasis D hD (w k) from (toEigenbasis_fromEigenbasis D hD (e k)).symm,
      inner_toEigenbasis]
  have hsymm_eig : (diagonalHamiltonian hD.eigenvalues).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonalHamiltonian hD.eigenvalues)
  have hDe : ∀ j : Fin d, D.toEuclideanLin (e j) = (lam j : ℂ) • e j := by
    intro j; ext i
    simp [D, e, diagonalHamiltonian_def, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
  have heig_e : ∀ k : Fin d,
      (diagonalHamiltonian hD.eigenvalues).toEuclideanLin (e k) =
        (hD.eigenvalues k : ℂ) • e k := by
    intro k; ext i
    simp [diagonalHamiltonian_def, e, Matrix.toLpLin_apply, PiLp.single_apply, eq_comm]
  have hlam_eq : ∀ j k : Fin d, star (w k j) ≠ 0 → hD.eigenvalues k = lam j := by
    intro j k hne
    have h1 : (hD.eigenvalues k : ℂ) * ⟪w k, e j⟫_ℂ = ⟪w k, D.toEuclideanLin (e j)⟫_ℂ := by
      have he1 :
          ⟪e k, (diagonalHamiltonian hD.eigenvalues).toEuclideanLin (toEigenbasis D hD (e j))⟫_ℂ =
            (hD.eigenvalues k : ℂ) * ⟪w k, e j⟫_ℂ := by
        rw [← hsymm_eig (e k) _, heig_e k, inner_smul_left, Complex.conj_ofReal,
          he_inner k, hcoord k]
      rw [← he1, ← toEigenbasis_toEuclideanLin D hD (e j), he_inner k, hcoord k]
    rw [hDe j, inner_smul_right] at h1
    have hinner_ej : ⟪w k, e j⟫_ℂ = star (w k j) := by
      rw [← inner_conj_symm, he_inner j, RCLike.star_def]
    rw [hinner_ej] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ hne h1)
  have hexp_comm : ∀ j k : Fin d,
      star (w k j) * Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (hD.eigenvalues k : ℂ) * (t : ℂ)) * star (w k j) := by
    intro j k; by_cases hne : star (w k j) = 0 <;> [simp [hne]; rw [hlam_eq j k hne, mul_comm]]
  have hto_eq : toEigenbasis D hD (eigenEvolveVec lam t ψ₀) =
      toEigenbasis D hD (evolveVec D hD t ψ₀) := by
    rw [toEigenbasis_evolveVec]; ext k
    rw [hcoord k, eigenEvolveVec_apply, hcoord k]
    simp only [PiLp.inner_apply, eigenEvolveVec_apply, RCLike.inner_apply]
    calc
      ∑ j : Fin d, ψ₀ j * Complex.exp (-Complex.I * (lam j : ℂ) * (t : ℂ)) * star (w k j)
        = ∑ j : Fin d, ψ₀ j *
            (Complex.exp (-Complex.I * (hD.eigenvalues k : ℂ) * (t : ℂ)) * star (w k j)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_assoc, mul_comm (Complex.exp _), hexp_comm j k]
      _ = (∑ j : Fin d, ψ₀ j * star (w k j)) *
            Complex.exp (-Complex.I * (hD.eigenvalues k : ℂ) * (t : ℂ)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hres := congrArg (fromEigenbasis D hD) hto_eq
  rw [fromEigenbasis_toEigenbasis, fromEigenbasis_toEigenbasis] at hres
  exact hres.symm

/-- For a diagonal Hamiltonian `diagonalHamiltonian lam`, `evolvePureState` agrees identically
with `eigenEvolvePureState lam`. -/
@[simp]
theorem evolvePureState_diagonalHamiltonian (lam : Fin d → ℝ) (t : ℝ) (ψ₀ : PureState d) :
    evolvePureState (diagonalHamiltonian lam) (isHermitian_diagonalHamiltonian lam) t ψ₀ =
      eigenEvolvePureState lam t ψ₀ :=
  Subtype.ext (by simp [evolvePureState_coe, eigenEvolvePureState_coe])

/-- Eigenbasis version of `hasFiniteExitTime_of_lt_criticalScale`. -/
theorem hasFiniteExitTime_eigen_of_lt_criticalScale (lam : Fin d → ℝ) (ψ₀ : PureState d)
    {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < criticalScale ψ₀.1 (diagonalHamiltonian lam)) :
    HasFiniteExitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε := by
  simpa only [← evolvePureState_diagonalHamiltonian] using
    hasFiniteExitTime_of_lt_criticalScale (isHermitian_diagonalHamiltonian lam) ψ₀ hε₀ hε_lt

/-- Eigenbasis version of `exitTime_le_of_lt_criticalScale`. -/
theorem exitTime_eigen_le_of_lt_criticalScale (lam : Fin d → ℝ) (ψ₀ : PureState d)
    {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < criticalScale ψ₀.1 (diagonalHamiltonian lam)) :
    exitTime (fun t ↦ eigenEvolvePureState lam t ψ₀) ψ₀ ε ≤
      (ε / Real.sqrt (hamiltonianVariance ψ₀.1 (diagonalHamiltonian lam))) *
        (1 - ε / criticalScale ψ₀.1 (diagonalHamiltonian lam)) ^ (-(1 / 2 : ℝ)) := by
  simpa only [← evolvePureState_diagonalHamiltonian] using
    exitTime_le_of_lt_criticalScale (isHermitian_diagonalHamiltonian lam) ψ₀ hε₀ hε_lt

/-- Strict antitone monotonicity of fidelity on `[0, T]` whenever `d_tr(ψ₀, ψ_s) ≤ ε'` on `[0, T]`
with `ε' < ε_*` (`PRL_main.tex:301`, `PRL_supplement.tex:209`). -/
theorem strictAntiOn_fidelityEvolution_of_forall_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {T ε' : ℝ} (hT : 0 ≤ T)
    (hε' : ε' < criticalScale ψ₀.1 H)
    (hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀.1 (evolveVec H hH s ψ₀.1) ≤ ε') :
    StrictAntiOn (fidelityEvolution H hH ψ₀.1) (Set.Icc 0 T) := by
  have hε'_nn : 0 ≤ ε' :=
    (pureTraceDist_nonneg ψ₀.1 (evolveVec H hH 0 ψ₀.1)).trans (hbound 0 ⟨le_rfl, hT⟩)
  let A := hamiltonianVariance ψ₀.1 H
  let B := hamiltonianVariance ψ₀.1 H + Real.sqrt (hamiltonianFourthMoment ψ₀.1 H)
  have hcrit_pos : 0 < A / B := hε'_nn.trans_lt hε'
  have hB_pos : 0 < B := by
    by_contra hB_le
    have hB0 : B = 0 := le_antisymm (not_lt.mp hB_le)
      (add_nonneg (hamiltonianVariance_nonneg hH) (Real.sqrt_nonneg _))
    simp [hB0] at hcrit_pos
  have hcoeff_neg : -2 * A + 2 * B * ε' < 0 := by
    have : ε' * B < A := (lt_div_iff₀ hB_pos).mp hε'
    linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    (fun s _ ↦ (hasDerivAt_fidelityEvolution hH ψ₀.1 s).continuousAt.continuousWithinAt) ?_
  intro s hs
  have hs_oo : s ∈ Set.Ioo 0 T := by simpa [interior_Icc] using hs
  have hd := deriv_fidelityEvolution_le hH ψ₀.2 hbound (Set.Ioo_subset_Icc_self hs_oo)
  exact hd.trans_lt (mul_neg_of_neg_of_pos hcoeff_neg hs_oo.1)

/-- Strict monotonicity of trace distance `t ↦ d_tr(ψ₀, ψ_t)` on `[0, T]` whenever
`d_tr(ψ₀, ψ_s) ≤ ε'` on `[0, T]` with `ε' < ε_*`. -/
theorem strictMonoOn_pureTraceDist_of_forall_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {T ε' : ℝ} (hT : 0 ≤ T)
    (hε' : ε' < criticalScale ψ₀.1 H)
    (hbound : ∀ s ∈ Set.Icc 0 T, pureTraceDist ψ₀.1 (evolveVec H hH s ψ₀.1) ≤ ε') :
    StrictMonoOn (fun t ↦ pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1)) (Set.Icc 0 T) := by
  have hanti := strictAntiOn_fidelityEvolution_of_forall_le hH ψ₀ hT hε' hbound
  intro t₁ ht₁ t₂ ht₂ hlt
  have hfid_lt := hanti ht₁ ht₂ hlt
  rw [fidelityEvolution_def, fidelityEvolution_def] at hfid_lt
  dsimp only
  rw [pureTraceDist_def, pureTraceDist_def]
  exact Real.sqrt_lt_sqrt
    (sub_nonneg.mpr (pureFidelity_le_one ψ₀.2 (isPureStateVec_evolveVec hH ψ₀.2))) (by linarith)

/-- Strict antitone monotonicity of fidelity on `[0, t_exit(ε')]` for `0 < ε' < ε_*`. -/
theorem strictAntiOn_fidelityEvolution_Icc_exitTime {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε' : ℝ} (hε'₀ : 0 < ε')
    (hε'₂ : ε' < criticalScale ψ₀.1 H) :
    StrictAntiOn (fidelityEvolution H hH ψ₀.1)
      (Set.Icc 0 (exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε')) :=
  strictAntiOn_fidelityEvolution_of_forall_le hH ψ₀ (exitTime_nonneg _ ψ₀ ε') hε'₂ fun s hs ↦ by
    simpa [PureState.dist_eq, evolvePureState_coe] using dist_le_of_le_exitTime
      (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε'₀ hs.1 hs.2

/-- Strict monotonicity of `t ↦ d_tr(ψ₀, ψ_t)` on `[0, t_exit(ε')]` for `0 < ε' < ε_*`. -/
theorem strictMonoOn_pureTraceDist_Icc_exitTime {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε' : ℝ} (hε'₀ : 0 < ε')
    (hε'₂ : ε' < criticalScale ψ₀.1 H) :
    StrictMonoOn (fun t ↦ pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1))
      (Set.Icc 0 (exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε')) :=
  strictMonoOn_pureTraceDist_of_forall_le hH ψ₀ (exitTime_nonneg _ ψ₀ ε') hε'₂ fun s hs ↦ by
    simpa [PureState.dist_eq, evolvePureState_coe] using dist_le_of_le_exitTime
      (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε'₀ hs.1 hs.2

/-- Strict monotonicity of `exitTime` in the threshold on `(0, ε_*)`. -/
theorem exitTime_strictMono_of_lt_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε ε' : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < ε')
    (hε₂ : ε' < criticalScale ψ₀.1 H) :
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε <
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε' := by
  let x : ℝ → PureState d := fun t ↦ evolvePureState H hH t ψ₀
  have hfin := hasFiniteExitTime_of_lt_criticalScale hH ψ₀ hε₀ (hε₁.trans hε₂)
  have hfin' := hasFiniteExitTime_of_lt_criticalScale hH ψ₀ (hε₀.trans hε₁) hε₂
  refine (exitTime_mono hε₁.le hfin').lt_of_ne fun hEq ↦ ?_
  have hd1 := dist_exitTime_eq (continuous_evolvePureState H hH ψ₀)
    (evolvePureState_zero H hH ψ₀) hε₀ hfin
  have hd2 := dist_exitTime_eq (continuous_evolvePureState H hH ψ₀)
    (evolvePureState_zero H hH ψ₀) (hε₀.trans hε₁) hfin'
  rw [hEq, hd2] at hd1
  exact hε₁.ne hd1.symm

/-- Strict lower bound beyond `ε` after exit (`PRL_main.tex:301`, `PRL_supplement.tex:204-210`):
for `0 < ε < ε' < ε_*` and every `t ∈ (t_exit(ε), t_exit(ε')]`, `ε < d_tr(ψ₀, ψ_t)`. -/
theorem pureTraceDist_gt_of_mem_Ioc_exitTime {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε ε' t : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < ε')
    (hε₂ : ε' < criticalScale ψ₀.1 H)
    (ht : t ∈ Set.Ioc (exitTime (fun s ↦ evolvePureState H hH s ψ₀) ψ₀ ε)
      (exitTime (fun s ↦ evolvePureState H hH s ψ₀) ψ₀ ε')) :
    ε < pureTraceDist ψ₀.1 (evolveVec H hH t ψ₀.1) := by
  let x : ℝ → PureState d := fun s ↦ evolvePureState H hH s ψ₀
  let t₁ := exitTime x ψ₀ ε
  have ht₁_nn : 0 ≤ t₁ := exitTime_nonneg x ψ₀ ε
  have hlt := strictMonoOn_pureTraceDist_Icc_exitTime hH ψ₀ (hε₀.trans hε₁) hε₂
    ⟨ht₁_nn, ht.1.le.trans ht.2⟩ ⟨ht₁_nn.trans ht.1.le, ht.2⟩ ht.1
  dsimp only at hlt
  have hfin := hasFiniteExitTime_of_lt_criticalScale hH ψ₀ hε₀ (hε₁.trans hε₂)
  have hdist : pureTraceDist ψ₀.1 (evolveVec H hH t₁ ψ₀.1) = ε := by
    simpa [x, PureState.dist_eq, evolvePureState_coe] using
      dist_exitTime_eq (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε₀ hfin
  rwa [hdist] at hlt

/-- Half-critical-scale exit-time bound (,
`PRL_main.tex:306-310`): if `0 < ε < ε_* / 2`, then `t_exit(ε) ≤ (√2 ε) / √⟨ΔH²⟩`. -/
theorem exitTime_le_sqrt_two_mul_div_of_lt_half_criticalScale {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_lt : ε < criticalScale ψ₀.1 H / 2) :
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε ≤
      (Real.sqrt 2 * ε) / Real.sqrt (hamiltonianVariance ψ₀.1 H) := by
  have hcrit_nn := criticalScale_nonneg (ψ₀ := ψ₀.1) hH
  have hε_lt_crit : ε < criticalScale ψ₀.1 H := by linarith
  have hcrit_pos := hε₀.trans hε_lt_crit
  have hle := exitTime_le_of_lt_criticalScale hH ψ₀ hε₀ hε_lt_crit
  have hratio : ε / criticalScale ψ₀.1 H < 1 / 2 := by
    rw [div_lt_div_iff₀ hcrit_pos two_pos]; linarith
  have hsub_pos : (1 / 2 : ℝ) < 1 - ε / criticalScale ψ₀.1 H := by linarith
  have hrpow_le : (1 - ε / criticalScale ψ₀.1 H) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have hsqrt_gt : 1 / Real.sqrt 2 < Real.sqrt (1 - ε / criticalScale ψ₀.1 H) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt 2),
        show (1 / Real.sqrt 2) ^ 2 = 1 / 2 from by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]]
      exact Real.sqrt_lt_sqrt (by norm_num) hsub_pos
    simpa using (inv_strictAnti₀ (by positivity) hsqrt_gt).le
  calc
    exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε
      ≤ (ε / Real.sqrt (hamiltonianVariance ψ₀.1 H)) *
          (1 - ε / criticalScale ψ₀.1 H) ^ (-(1 / 2 : ℝ)) := hle
    _ ≤ (ε / Real.sqrt (hamiltonianVariance ψ₀.1 H)) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (Real.sqrt 2 * ε) / Real.sqrt (hamiltonianVariance ψ₀.1 H) := by ring

end InverseSpeedLimit

/-! ### 4. Mandelstam–Tamm Lower Bound and Lipschitz Trace Distance -/

section MandelstamTamm

variable {d : ℕ}

private lemma norm_one_sub_exp_neg_I_mul_sq (θ : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 ≤ θ ^ 2 := by
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I from by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_neg, Real.sin_neg]; ring
  have hsub : 1 - Complex.exp (-Complex.I * (θ : ℂ)) =
      ((1 - Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hexp]; push_cast; ring
  have hnorm_sq : ‖1 - Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 =
      (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    rw [hsub, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero, sq]
  have htrig : (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      rw [show Real.cos θ = Real.cos (2 * (θ / 2)) from by congr 1; ring,
        Real.cos_two_mul, hsq]; ring
    have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin_sq, hcos_half]; ring
  rw [hnorm_sq, htrig]
  have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

/-- Eigenbasis Lipschitz trace-distance bound (`PRL_supplement.tex:302-305`):
`d_tr(e^{-i diag(λ) s} ψ₀, e^{-i diag(λ) t} ψ₀) ≤ √(∑_k ‖ψ₀ k‖² λ_k²) |t - s|`. -/
theorem pureTraceDist_eigenEvolveVec_sub_le (lam : Fin d → ℝ)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (s t : ℝ) :
    pureTraceDist (eigenEvolveVec lam s ψ₀) (eigenEvolveVec lam t ψ₀) ≤
      Real.sqrt (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (lam k) ^ 2) * |t - s| := by
  let τ := t - s
  have heq : eigenEvolveVec lam t ψ₀ = eigenEvolveVec lam s (eigenEvolveVec lam τ ψ₀) := by
    rw [show t = s + τ from by dsimp [τ]; ring, eigenEvolveVec_add]
  rw [heq, pureTraceDist_eigenEvolveVec]
  have hdist_le : pureTraceDist ψ₀ (eigenEvolveVec lam τ ψ₀) ≤
      ‖ψ₀ - eigenEvolveVec lam τ ψ₀‖ := by
    calc
      pureTraceDist ψ₀ (eigenEvolveVec lam τ ψ₀)
        ≤ projEuclideanDist ψ₀ (eigenEvolveVec lam τ ψ₀) :=
          pureTraceDist_le_projEuclideanDist hψ (isPureStateVec_eigenEvolveVec hψ)
      _ ≤ ‖ψ₀ - Complex.exp (Complex.I * (0 : ℂ)) • eigenEvolveVec lam τ ψ₀‖ :=
          projEuclideanDist_le ψ₀ (eigenEvolveVec lam τ ψ₀) 0
      _ = ‖ψ₀ - eigenEvolveVec lam τ ψ₀‖ := by simp
  have hnorm_sq : ‖ψ₀ - eigenEvolveVec lam τ ψ₀‖ ^ 2 ≤
      (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (lam k) ^ 2) * τ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_eq : (∑ k : Fin d, ‖(ψ₀ - eigenEvolveVec lam τ ψ₀) k‖ ^ 2) =
        ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * ‖1 - Complex.exp (-Complex.I * (lam k : ℂ) * (τ : ℂ))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.sub_apply, eigenEvolveVec_apply]
      rw [show ψ₀ k - ψ₀ k * Complex.exp (-Complex.I * (lam k : ℂ) * (τ : ℂ)) =
          ψ₀ k * (1 - Complex.exp (-Complex.I * (lam k : ℂ) * (τ : ℂ))) from by ring,
        norm_mul, mul_pow]
    rw [hsum_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbd := norm_one_sub_exp_neg_I_mul_sq (lam k * τ)
    rw [show -Complex.I * (lam k : ℂ) * (τ : ℂ) = -Complex.I * ((lam k * τ : ℝ) : ℂ) from by
      push_cast; ring]
    calc
      ‖ψ₀ k‖ ^ 2 * ‖1 - Complex.exp (-Complex.I * ((lam k * τ : ℝ) : ℂ))‖ ^ 2
        ≤ ‖ψ₀ k‖ ^ 2 * (lam k * τ) ^ 2 := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = ‖ψ₀ k‖ ^ 2 * lam k ^ 2 * τ ^ 2 := by ring
  have hnorm_le : ‖ψ₀ - eigenEvolveVec lam τ ψ₀‖ ≤
      Real.sqrt (∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (lam k) ^ 2) * |τ| := by
    have hS_nn : 0 ≤ ∑ k : Fin d, ‖ψ₀ k‖ ^ 2 * (lam k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs τ, ← Real.sqrt_mul hS_nn]
    exact Real.sqrt_le_sqrt hnorm_sq
  exact hdist_le.trans hnorm_le

/-- Lipschitz continuity of Schrödinger evolution in pure-state trace distance with constant
`√⟨ΔH²⟩` (`PRL_supplement.tex:302-305`):
`d_tr(ψ_s, ψ_t) ≤ √⟨ΔH²⟩ |t - s|`. -/
theorem pureTraceDist_evolveVec_sub_le {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (s t : ℝ) :
    pureTraceDist (evolveVec H hH s ψ₀) (evolveVec H hH t ψ₀) ≤
      Real.sqrt (hamiltonianVariance ψ₀ H) * |t - s| := by
  let a := toEigenbasis H hH ψ₀
  have ha_pure : IsPureStateVec a := isPureStateVec_toEigenbasis hH hψ
  let τ := t - s
  have hshift_time : pureTraceDist (evolveVec H hH s ψ₀) (evolveVec H hH t ψ₀) =
      pureTraceDist ψ₀ (evolveVec H hH τ ψ₀) := by
    rw [show t = s + τ from by dsimp [τ]; ring, evolveVec_add,
      ← evolveVec_zero H hH ψ₀, pureTraceDist_evolveVec, evolveVec_zero]
  rw [hshift_time, pureTraceDist_evolveVec_eq_eigenEvolveVec]
  let c : ℝ := expectation ψ₀ H
  let μ : Fin d → ℝ := fun k ↦ hH.eigenvalues k - c
  let phase : ℂ := Complex.exp (-Complex.I * (c : ℂ) * (τ : ℂ))
  have hphase_norm : ‖phase‖ = 1 := by
    rw [show phase = Complex.exp (((-c * τ : ℝ) : ℂ) * Complex.I) from by
      dsimp [phase]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have heigen_phase : eigenEvolveVec hH.eigenvalues τ a = phase • eigenEvolveVec μ τ a := by
    ext k
    simp only [eigenEvolveVec_apply, PiLp.smul_apply, smul_eq_mul, phase, μ]
    rw [show -Complex.I * (hH.eigenvalues k : ℂ) * (τ : ℂ) =
      -Complex.I * (c : ℂ) * (τ : ℂ) +
        -Complex.I * ((hH.eigenvalues k - c : ℝ) : ℂ) * (τ : ℂ) from by push_cast; ring,
      Complex.exp_add]
    ring
  rw [heigen_phase, pureTraceDist_smul_right hphase_norm]
  have hbd := pureTraceDist_eigenEvolveVec_sub_le μ ha_pure 0 τ
  rw [eigenEvolveVec_zero, sub_zero] at hbd
  have hvar_eq : ∑ k : Fin d, ‖a k‖ ^ 2 * (μ k) ^ 2 = hamiltonianVariance ψ₀ H := by
    have hexp_eq : expectation a (diagonalHamiltonian hH.eigenvalues) = c := by
      dsimp only [a, c]
      rw [expectation_def, expectation_def, ← toEigenbasis_toEuclideanLin H hH ψ₀,
        inner_toEigenbasis]
    have hdiag_shift : shiftedHamiltonian a (diagonalHamiltonian hH.eigenvalues) =
        diagonalHamiltonian μ := by
      ext i j
      rw [shiftedHamiltonian_def, hexp_eq, diagonalHamiltonian_def, diagonalHamiltonian_def]
      by_cases hij : i = j
      · subst hij; simp [μ]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hamiltonianVariance_eq_eigenbasis hH hψ, hamiltonianVariance_def, hdiag_shift,
      expectation_diagonalHamiltonian_pow]
  rwa [hvar_eq] at hbd

/-- Lipschitz continuity of Schrödinger evolution in pure-state trace distance with constant
`√⟨H²⟩` (`PRL_supplement.tex:302-305`):
`d_tr(ψ_s, ψ_t) ≤ √⟨H²⟩ |t - s|`. -/
theorem pureTraceDist_evolveVec_sub_le_sqrt_expectation_sq {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ (Fin d)} (hψ : IsPureStateVec ψ₀) (s t : ℝ) :
    pureTraceDist (evolveVec H hH s ψ₀) (evolveVec H hH t ψ₀) ≤
      Real.sqrt (expectation ψ₀ (H ^ 2)) * |t - s| := by
  let a := toEigenbasis H hH ψ₀
  have ha_pure : IsPureStateVec a := isPureStateVec_toEigenbasis hH hψ
  have hdist : pureTraceDist (evolveVec H hH s ψ₀) (evolveVec H hH t ψ₀) =
      pureTraceDist (eigenEvolveVec hH.eigenvalues s a)
        (eigenEvolveVec hH.eigenvalues t a) := by
    rw [← pureTraceDist_toEigenbasis H hH, toEigenbasis_evolveVec, toEigenbasis_evolveVec]
  rw [hdist]
  have hbd := pureTraceDist_eigenEvolveVec_sub_le hH.eigenvalues ha_pure s t
  have hexp2 : ∑ k : Fin d, ‖a k‖ ^ 2 * (hH.eigenvalues k) ^ 2 = expectation ψ₀ (H ^ 2) := by
    dsimp only [a]
    rw [← expectation_diagonalHamiltonian_pow hH.eigenvalues _ 2, expectation_def,
      expectation_def, ← toEigenbasis_pow_toEuclideanLin H hH 2 ψ₀, inner_toEigenbasis]
  rwa [hexp2] at hbd

private lemma dist_evolvePureState_exitTime_eq {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) :
    pureTraceDist ψ₀.1
      (evolveVec H hH (exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) ψ₀.1) = ε := by
  simpa [PureState.dist_eq, evolvePureState_coe] using
    dist_exitTime_eq (continuous_evolvePureState H hH ψ₀) (evolvePureState_zero H hH ψ₀) hε hfin

/-- Mandelstam–Tamm exit-time lower bound (`PRL_main.tex:304`, `PRL_supplement.tex:192`):
`ε / √⟨ΔH²⟩ ≤ t_exit(ε)` whenever `0 < ε` and `HasFiniteExitTime`. -/
theorem div_sqrt_variance_le_exitTime {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε) :
    ε / Real.sqrt (hamiltonianVariance ψ₀.1 H) ≤
      exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
  let τ := exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε
  have hτ_nn : 0 ≤ τ := exitTime_nonneg _ ψ₀ ε
  have hlip := pureTraceDist_evolveVec_sub_le hH ψ₀.2 0 τ
  rw [evolveVec_zero, sub_zero, abs_of_nonneg hτ_nn,
    dist_evolvePureState_exitTime_eq hH ψ₀ hε hfin] at hlip
  have hsqrt_pos : 0 < Real.sqrt (hamiltonianVariance ψ₀.1 H) := by
    by_contra! hle
    have h0 : Real.sqrt (hamiltonianVariance ψ₀.1 H) = 0 :=
      le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0, zero_mul] at hlip
    exact hε.not_ge hlip
  exact (div_le_iff₀ hsqrt_pos).mpr (by linarith)

/-- Strict Mandelstam–Tamm lower bound under a strict variance upper bound `⟨ΔH²⟩ < A₁`
(`PRL_supplement.tex:192`): `ε / √A₁ < t_exit(ε)`. -/
theorem div_sqrt_lt_exitTime_of_variance_lt {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (ψ₀ : PureState d) {ε A₁ : ℝ} (hε : 0 < ε)
    (hfin : HasFiniteExitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε)
    (hA₁ : hamiltonianVariance ψ₀.1 H < A₁) :
    ε / Real.sqrt A₁ < exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε := by
  have hle := div_sqrt_variance_le_exitTime hH ψ₀ hε hfin
  have hvar_pos : 0 < hamiltonianVariance ψ₀.1 H := by
    by_contra! hvar_le
    have hvar0 : hamiltonianVariance ψ₀.1 H = 0 :=
      le_antisymm hvar_le (hamiltonianVariance_nonneg hH)
    have hlip := pureTraceDist_evolveVec_sub_le hH ψ₀.2 0
      (exitTime (fun t ↦ evolvePureState H hH t ψ₀) ψ₀ ε)
    rw [evolveVec_zero, hvar0, Real.sqrt_zero, zero_mul,
      dist_evolvePureState_exitTime_eq hH ψ₀ hε hfin] at hlip
    exact hε.not_ge hlip
  have hdiv_lt : ε / Real.sqrt A₁ < ε / Real.sqrt (hamiltonianVariance ψ₀.1 H) :=
    div_lt_div_of_pos_left hε (Real.sqrt_pos.mpr hvar_pos) (Real.sqrt_lt_sqrt hvar_pos.le hA₁)
  exact hdiv_lt.trans_le hle

end MandelstamTamm

end Papers.arxiv_2601_10409

end
