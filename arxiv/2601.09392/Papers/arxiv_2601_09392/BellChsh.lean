module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky, "The
   wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
   operator", arXiv:2601.09392, https://arxiv.org/abs/2601.09392. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Albrecht Böttcher, Ilya M. Spitkovsky,
"The wanted extension of Fujii and Tsurumaru's formula for the spectral radius of the Bell-CHSH
operator", arXiv:2601.09392 (v3), https://arxiv.org/abs/2601.09392. Original paper copyright (c)
2026 Albrecht Böttcher, Ilya M. Spitkovsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09392/README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Fredholm.DirectSumSpectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Bell--CHSH Operator and Exact Spectral Radius Formula via Two Involutions

For two pairs of orthogonal projections $(P_1, Q_1)$ and $(P_2, Q_2)$ on complex Hilbert spaces
$V_1$ and $V_2$ with associated self-adjoint involutions $A_i = 2P_i - I$ and $B_i = 2Q_i - I$,
the Bell--CHSH operator on the completed Hilbert tensor product $V_1 \widehat{\otimes} V_2$ is
$$\mathcal{B} = (A_1 + B_1) \widehat{\otimes} A_2 + (A_1 - B_1) \widehat{\otimes} B_2.$$
We establish the square identity $\mathcal{B}^2 = 4 I + [A_1, B_1] \widehat{\otimes} [B_2, A_2]$,
the spectral radius reduction
$$\varrho(\mathcal{B}) = \sqrt{4 + \varrho([A_1, B_1])\varrho([A_2, B_2])},$$
Tsirelson's bound $\varrho(\mathcal{B}) \le 2\sqrt{2}$, and the dimension-independent spectral
radius formula
$$\varrho([A, B]) = \max_{\lambda \in \sigma_{\mathbb{R}}(A+B)} \sqrt{\lambda^2(4-\lambda^2)}
  = \sqrt{\lambda_0^2(4-\lambda_0^2)}$$
where $\lambda_0 \in \sigma_{\mathbb{R}}(A+B)$ minimizes $|\lambda^2 - 2|$, together with the
$3 \times 3$ counterexample showing that $\lambda_0$ need not minimize $|\lambda - \sqrt{2}|$.

## Main declarations

* `Papers.arxiv_2601_09392.involutionOfProjection`, `Papers.arxiv_2601_09392.opSpectralRadius`,
  `Papers.arxiv_2601_09392.bellChshOperator`: self-adjoint involutions of orthogonal
  projections, real-valued operator spectral radius, and the Bell--CHSH operator on
  `HilbertTensor ℂ V₁ V₂`.
* `Papers.arxiv_2601_09392.bellChshOperator_sq`,
  `Papers.arxiv_2601_09392.spectralRadius_bellChshOperator`,
  `Papers.arxiv_2601_09392.spectralRadius_commutator_le_two`,
  `Papers.arxiv_2601_09392.spectralRadius_bellChshOperator_le_two_sqrt_two`: Section 1
  Bell--CHSH spectral radius formula and Tsirelson's inequality.
* `Papers.arxiv_2601_09392.neg_commutator_sq_eq_polynomial`,
  `Papers.arxiv_2601_09392.spectralRadius_commutator_eq_sSup`,
  `Papers.arxiv_2601_09392.exists_closest_sq_two_spectralRadius_commutator`: Section 2 exact
  spectral radius formula.
* `Papers.arxiv_2601_09392.closenessSubtletyA`,
  `Papers.arxiv_2601_09392.closenessSubtletyB`,
  `Papers.arxiv_2601_09392.spectrum_real_closenessSubtlety_add`,
  `Papers.arxiv_2601_09392.closenessSubtlety_two_closer_to_sqrt_two`,
  `Papers.arxiv_2601_09392.closenessSubtlety_one_fifth_sq_closer_to_two`: $3 \times 3$ matrix
  witness distinguishing $|\lambda^2 - 2|$ from $|\lambda - \sqrt{2}|$.

## Source correspondence

* `Fujii-Tsurumaru-v3-aXv.tex`:
  - Section 1 (, lines 193--225) & : `involutionOfProjection`,
    `bellChshOperator`, `bellChshOperator_sq`, `spectralRadius_bellChshOperator`,
    `spectralRadius_commutator_le_two`, `spectralRadius_bellChshOperator_le_two_sqrt_two`.
  - Section 2 (, lines 231--338) & :
    `neg_commutator_sq_eq_polynomial`, `spectralRadius_commutator_eq_sSup`,
    `exists_closest_sq_two_spectralRadius_commutator`, `closenessSubtletyA`,
    `closenessSubtletyB`, `spectrum_real_closenessSubtlety_add`,
    `closenessSubtlety_two_closer_to_sqrt_two`, `closenessSubtlety_one_fifth_sq_closer_to_two`.

## Formalization Notes

* In `Fujii-Tsurumaru-v3-aXv.tex` (lines 329--333), the lower-right
  $2 \times 2$ block of the $3 \times 3$ matrix $B$ is written with off-diagonal entries
  $\sqrt{x(1-x)}$ instead of $2\sqrt{x(1-x)}$; with $\sqrt{x(1-x)}$ at $x = 0.01$, $B^2 \neq I$
  (`not_closenessSubtletyLiteralB_mul_self`). `closenessSubtletyB` uses the involutive off-diagonal
  entry $2\sqrt{x(1-x)}$.
-/

public section

open Filter Set Polynomial ContinuousLinearMap
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2601_09392

/-! ### Self-adjoint involutions associated with orthogonal projections -/

section Involution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Self-adjoint involution $A = 2P - I$ associated with a projection $P : V \toL[\mathbb{C}] V$. -/
noncomputable def involutionOfProjection (P : V →L[ℂ] V) : V →L[ℂ] V :=
  (2 : ℂ) • P - 1

/-- Definitional unfolding of `involutionOfProjection`. -/
theorem involutionOfProjection_def (P : V →L[ℂ] V) :
    involutionOfProjection P = (2 : ℂ) • P - 1 := (rfl)

/-- For any operators $P, Q$, the commutator of $2P - I$ and $2Q - I$ satisfies
$[2P - I, 2Q - I] = 4[P, Q]$. -/
theorem commutator_involutionOfProjection (P Q : V →L[ℂ] V) :
    involutionOfProjection P * involutionOfProjection Q -
        involutionOfProjection Q * involutionOfProjection P =
      (4 : ℂ) • (P * Q - Q * P) := by
  simp only [involutionOfProjection_def, sub_mul, mul_sub, one_mul, mul_one,
    smul_mul_smul_comm, smul_sub]
  have h4 : (2 : ℂ) * 2 = 4 := by norm_num
  rw [h4]; abel

variable [CompleteSpace V]

/-- If $P$ is an orthogonal projection, then $2P - I$ is self-adjoint. -/
theorem isSelfAdjoint_involutionOfProjection {P : V →L[ℂ] V} (hP : IsStarProjection P) :
    IsSelfAdjoint (involutionOfProjection P) := by
  rw [involutionOfProjection_def, isSelfAdjoint_iff, star_sub, star_smul, hP.isSelfAdjoint.star_eq,
    star_one]
  norm_num

/-- If $P$ is an orthogonal projection, then $(2P - I)^2 = I$. -/
@[simp]
theorem involutionOfProjection_mul_self {P : V →L[ℂ] V} (hP : IsStarProjection P) :
    involutionOfProjection P * involutionOfProjection P = 1 := by
  rw [involutionOfProjection_def, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm,
    hP.isIdempotentElem.eq]
  have h4 : ((2 : ℂ) * 2) • P = (2 : ℂ) • P + (2 : ℂ) • P := by
    rw [← add_smul]; norm_num
  rw [h4]; abel

/-- Any self-adjoint involution $A$ ($A^* = A$, $A^2 = I$) preserves vector norms. -/
theorem norm_apply_of_isSelfAdjoint_involution {A : V →L[ℂ] V}
    (hAsa : IsSelfAdjoint A) (hA2 : A * A = 1) (x : V) : ‖A x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hinner : ⟪A x, A x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← adjoint_inner_left, hAsa.adjoint_eq]
    change ⟪(A * A) x, x⟫_ℂ = ⟪x, x⟫_ℂ
    rw [hA2]; rfl
  have hre := congrArg RCLike.re hinner
  simpa only [inner_self_eq_norm_sq] using hre

/-- On a nontrivial Hilbert space, any self-adjoint involution has operator norm `1`. -/
theorem norm_eq_one_of_isSelfAdjoint_involution [Nontrivial V] {A : V →L[ℂ] V}
    (hAsa : IsSelfAdjoint A) (hA2 : A * A = 1) : ‖A‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_apply_of_isSelfAdjoint_involution hAsa hA2, one_mul]) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hle := A.le_opNorm v
  rw [norm_apply_of_isSelfAdjoint_involution hAsa hA2] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hv)

end Involution

/-! ### Real-valued spectral radius, tensor product norms, and the Bell--CHSH formula -/

section BellChsh

private lemma hilbertTensor_mapL_neg_left {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (S : V₁ →L[ℂ] V₁) (T : V₂ →L[ℂ] V₂) :
    HilbertTensor.mapL (-S) T = -HilbertTensor.mapL S T := by
  have h : -S = (-1 : ℂ) • S := by simp
  rw [h, HilbertTensor.mapL_smul_left]; simp

private lemma hilbertTensor_mapL_neg_right {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (S : V₁ →L[ℂ] V₁) (T : V₂ →L[ℂ] V₂) :
    HilbertTensor.mapL S (-T) = -HilbertTensor.mapL S T := by
  have h : -T = (-1 : ℂ) • T := by simp
  rw [h, HilbertTensor.mapL_smul_right]; simp

private lemma hilbertTensor_mapL_sub_left {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (S₁ S₂ : V₁ →L[ℂ] V₁) (T : V₂ →L[ℂ] V₂) :
    HilbertTensor.mapL (S₁ - S₂) T = HilbertTensor.mapL S₁ T - HilbertTensor.mapL S₂ T := by
  rw [sub_eq_add_neg, HilbertTensor.mapL_add_left, hilbertTensor_mapL_neg_left, ← sub_eq_add_neg]

private lemma exists_mul_lt_apply_of_lt_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ‖T‖) :
    ∃ x : E, r * ‖x‖ < ‖T x‖ := by
  by_contra h
  push Not at h
  exact not_le.mpr hr (opNorm_le_bound T hr0 h)

private lemma mem_spectrum_real_iff_complex_clm {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : V →L[ℂ] V) (μ : ℝ) :
    μ ∈ spectrum ℝ T ↔ (μ : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have hsmul : (μ : ℝ) • (1 : V →L[ℂ] V) = (μ : ℂ) • 1 := by
    ext x; simp
  rw [hsmul]

private lemma spectrum_real_nonempty_of_isSelfAdjoint {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    {T : V →L[ℂ] V} (hT : IsSelfAdjoint T) : (spectrum ℝ T).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨μ, hμ, _⟩ := hT.exists_mem_spectrum_real_mul_norm_le (l := 0) hv
  exact ⟨μ, hμ⟩

private lemma norm_le_of_mem_spectrum_real {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : V →L[ℂ] V} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ T) : |μ| ≤ ‖T‖ := by
  have hle := spectrum.norm_le_norm_mul_of_mem hμ
  rw [Real.norm_eq_abs] at hle
  have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := norm_id_le
  nlinarith [norm_nonneg T]

private lemma norm_eq_sSup_spectrum_real_of_nonneg {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    {T : V →L[ℂ] V} (hT : IsSelfAdjoint T) (hnonneg : ∀ μ ∈ spectrum ℝ T, 0 ≤ μ) :
    ‖T‖ = sSup (spectrum ℝ T) := by
  have hne : (spectrum ℝ T).Nonempty := spectrum_real_nonempty_of_isSelfAdjoint hT
  have hbdd : BddAbove (spectrum ℝ T) :=
    ⟨‖T‖, fun μ hμ ↦ (le_abs_self μ).trans (norm_le_of_mem_spectrum_real hμ)⟩
  have hsr : (spectralRadius ℂ T).toReal = ‖T‖ := by
    rw [ContinuousLinearMap.spectralRadius_eq_nnNorm T hT, ENNReal.coe_toReal, coe_nnNorm]
  have hle_sr : ‖T‖ ≤ sSup (spectrum ℝ T) := by
    rw [← hsr]
    obtain ⟨z, hz, hznorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
    have hzeq : (z.re : ℂ) = z := (hT.mem_spectrum_eq_re hz).symm
    have hzmem : z.re ∈ spectrum ℝ T := by
      rw [mem_spectrum_real_iff_complex_clm, hzeq]; exact hz
    have hzn : (‖z‖₊ : ℝ) = z.re := by
      rw [← hzeq, Complex.nnNorm_real, Real.nnNorm_of_nonneg (hnonneg z.re hzmem)]
      rfl
    have htoReal : (spectralRadius ℂ T).toReal = z.re := by
      rw [← hznorm, ENNReal.coe_toReal, hzn]
    rw [htoReal]
    exact le_csSup hbdd hzmem
  exact le_antisymm hle_sr
    (csSup_le hne fun μ hμ ↦ (le_abs_self μ).trans (norm_le_of_mem_spectrum_real hμ))

/-- Real-valued spectral radius $\varrho(T) \in [0, \infty)$ of a bounded linear operator
$T : V \toL[\mathbb{C}] V$. -/
noncomputable def opSpectralRadius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) : ℝ :=
  (spectralRadius ℂ T).toReal

/-- Definitional unfolding of `opSpectralRadius`. -/
theorem opSpectralRadius_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) : opSpectralRadius T = (spectralRadius ℂ T).toReal := (rfl)

/-- `opSpectralRadius T` is nonnegative. -/
theorem opSpectralRadius_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →L[ℂ] V) : 0 ≤ opSpectralRadius T := ENNReal.toReal_nonneg

/-- For any self-adjoint operator $T$ on a complex Hilbert space, $\varrho(T) = \|T\|$. -/
theorem opSpectralRadius_eq_norm_of_isSelfAdjoint {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {T : V →L[ℂ] V} (hT : IsSelfAdjoint T) :
    opSpectralRadius T = ‖T‖ := by
  rw [opSpectralRadius_def, ContinuousLinearMap.spectralRadius_eq_nnNorm T hT,
    ENNReal.coe_toReal, coe_nnNorm]

/-- For any skew-adjoint operator $C$ ($C^* = -C$) on a complex Hilbert space,
$\varrho(C) = \|C\|$. -/
theorem opSpectralRadius_eq_norm_of_star_eq_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {C : V →L[ℂ] V} (hC : star C = -C) :
    opSpectralRadius C = ‖C‖ := by
  let S : V →L[ℂ] V := Complex.I • C
  have hS : IsSelfAdjoint S := by
    dsimp [S]; rw [isSelfAdjoint_iff, star_smul, hC, Complex.star_def, Complex.conj_I,
      neg_smul, smul_neg, neg_neg]
  have hSnorm : ‖S‖ = ‖C‖ := by
    dsimp [S]; rw [norm_smul, Complex.norm_I, one_mul]
  have hSspec : spectrum ℂ S = (fun z : ℂ ↦ Complex.I * z) '' spectrum ℂ C := by
    ext w
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_image]
    constructor
    · intro hw
      refine ⟨-Complex.I * w, ?_, by
        calc Complex.I * (-Complex.I * w) = (-(Complex.I * Complex.I)) * w := by ring
          _ = w := by rw [Complex.I_mul_I]; ring⟩
      intro hunit
      apply hw
      have heq : w • (1 : V →L[ℂ] V) - S =
          Complex.I • ((-Complex.I * w) • (1 : V →L[ℂ] V) - C) := by
        dsimp [S]
        rw [smul_sub, smul_smul, show Complex.I * (-Complex.I * w) = w by
          calc Complex.I * (-Complex.I * w) = (-(Complex.I * Complex.I)) * w := by ring
            _ = w := by rw [Complex.I_mul_I]; ring]
      rw [heq]
      rcases hunit with ⟨u, hu⟩
      refine ⟨⟨Complex.I • (u : V →L[ℂ] V), (-Complex.I) • (↑u⁻¹ : V →L[ℂ] V), ?_, ?_⟩, ?_⟩
      · rw [smul_mul_smul_comm, show Complex.I * -Complex.I = (1 : ℂ) by
          calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I]; ring,
          one_smul, u.mul_inv]
      · rw [smul_mul_smul_comm, show -Complex.I * Complex.I = (1 : ℂ) by
          calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I]; ring,
          one_smul, u.inv_mul]
      · exact congrArg (Complex.I • ·) hu
    · rintro ⟨z, hz, rfl⟩ hunit
      apply hz
      have heq : z • (1 : V →L[ℂ] V) - C =
          (-Complex.I) • ((Complex.I * z) • (1 : V →L[ℂ] V) - S) := by
        dsimp [S]
        rw [smul_sub, smul_smul, smul_smul,
          show -Complex.I * (Complex.I * z) = z by
            calc -Complex.I * (Complex.I * z) = (-(Complex.I * Complex.I)) * z := by ring
              _ = z := by rw [Complex.I_mul_I]; ring,
          show -Complex.I * Complex.I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg],
          one_smul]
      rw [heq]
      rcases hunit with ⟨u, hu⟩
      refine ⟨⟨(-Complex.I) • (u : V →L[ℂ] V), Complex.I • (↑u⁻¹ : V →L[ℂ] V), ?_, ?_⟩, ?_⟩
      · rw [smul_mul_smul_comm, show -Complex.I * Complex.I = (1 : ℂ) by
          calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I]; ring,
          one_smul, u.mul_inv]
      · rw [smul_mul_smul_comm, show Complex.I * -Complex.I = (1 : ℂ) by
          calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I]; ring,
          one_smul, u.inv_mul]
      · exact congrArg ((-Complex.I) • ·) hu
  have hsr_spec (T : V →L[ℂ] V) : spectralRadius ℂ T = ⨆ z ∈ spectrum ℂ T, (‖z‖₊ : ℝ≥0∞) := by
    rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, iSup_union,
      iSup_singleton, nnNorm_zero, ENNReal.coe_zero, ← bot_eq_zero, sup_bot_eq]
  have hsr_eq : spectralRadius ℂ C = spectralRadius ℂ S := by
    rw [hsr_spec C, hsr_spec S, hSspec]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (iSup₂_le ?_)
    · have hmem : Complex.I * z ∈ (fun w : ℂ ↦ Complex.I * w) '' spectrum ℂ C := ⟨z, hz, rfl⟩
      have hle := le_iSup₂ (f := fun w (_ : w ∈ (fun w : ℂ ↦ Complex.I * w) '' spectrum ℂ C) ↦
        (‖w‖₊ : ℝ≥0∞)) (Complex.I * z) hmem
      simpa [nnNorm_mul] using hle
    · rintro _ ⟨z, hz, rfl⟩
      have hle := le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ C) ↦ (‖w‖₊ : ℝ≥0∞)) z hz
      simpa [nnNorm_mul] using hle
  rw [opSpectralRadius_def, hsr_eq, ← opSpectralRadius_def,
    opSpectralRadius_eq_norm_of_isSelfAdjoint hS, hSnorm]

/-- The operator norm of `HilbertTensor.mapL S T` equals `‖S‖ * ‖T‖`. -/
theorem norm_hilbertTensor_mapL {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (S : V₁ →L[ℂ] V₁) (T : V₂ →L[ℂ] V₂) :
    ‖HilbertTensor.mapL S T‖ = ‖S‖ * ‖T‖ := by
  refine le_antisymm (HilbertTensor.norm_mapL_le S T) ?_
  by_cases hS : ‖S‖ = 0
  · simp [hS]
  by_cases hT : ‖T‖ = 0
  · simp [hT]
  have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS)
  have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hS_lt : ‖S‖ - ε / (2 * (‖T‖ + 1)) < ‖S‖ := by
    linarith [div_pos hε (by positivity : 0 < 2 * (‖T‖ + 1))]
  have hT_lt : ‖T‖ - ε / (2 * (‖S‖ + 1)) < ‖T‖ := by
    linarith [div_pos hε (by positivity : 0 < 2 * (‖S‖ + 1))]
  set r₁ := max 0 (‖S‖ - ε / (2 * (‖T‖ + 1)))
  set r₂ := max 0 (‖T‖ - ε / (2 * (‖S‖ + 1)))
  obtain ⟨x, hx⟩ := exists_mul_lt_apply_of_lt_opNorm S (le_max_left _ _) (max_lt hSpos hS_lt)
  obtain ⟨y, hy⟩ := exists_mul_lt_apply_of_lt_opNorm T (le_max_left _ _) (max_lt hTpos hT_lt)
  have hx_pos : 0 < ‖x‖ := by
    by_contra hx0
    have hx_eq : ‖x‖ = 0 := le_antisymm (not_lt.mp hx0) (norm_nonneg x)
    rw [norm_eq_zero.mp hx_eq, norm_zero, mul_zero, map_zero, norm_zero] at hx
    exact lt_irrefl 0 hx
  have hy_pos : 0 < ‖y‖ := by
    by_contra hy0
    have hy_eq : ‖y‖ = 0 := le_antisymm (not_lt.mp hy0) (norm_nonneg y)
    rw [norm_eq_zero.mp hy_eq, norm_zero, mul_zero, map_zero, norm_zero] at hy
    exact lt_irrefl 0 hy
  have hxy : r₁ * r₂ * (‖x‖ * ‖y‖) ≤ ‖HilbertTensor.mapL S T‖ * (‖x‖ * ‖y‖) := by
    have h1 : ‖HilbertTensor.mapL S T (HilbertTensor.tmul ℂ x y)‖ ≤
        ‖HilbertTensor.mapL S T‖ * ‖HilbertTensor.tmul ℂ x y‖ :=
      (HilbertTensor.mapL S T).le_opNorm _
    rw [HilbertTensor.mapL_tmul, HilbertTensor.norm_tmul, HilbertTensor.norm_tmul] at h1
    have hr1 : r₁ * ‖x‖ ≤ ‖S x‖ := hx.le
    have hr2 : r₂ * ‖y‖ ≤ ‖T y‖ := hy.le
    have hmul : (r₁ * ‖x‖) * (r₂ * ‖y‖) ≤ ‖S x‖ * ‖T y‖ :=
      mul_le_mul hr1 hr2 (mul_nonneg (le_max_left _ _) (norm_nonneg y)) (norm_nonneg _)
    linarith [show (r₁ * ‖x‖) * (r₂ * ‖y‖) = r₁ * r₂ * (‖x‖ * ‖y‖) by ring]
  have hr1r2 : r₁ * r₂ ≤ ‖HilbertTensor.mapL S T‖ :=
    le_of_mul_le_mul_right hxy (mul_pos hx_pos hy_pos)
  have h1_ge : ‖S‖ - ε / (2 * (‖T‖ + 1)) ≤ r₁ := le_max_right _ _
  have h2_ge : ‖T‖ - ε / (2 * (‖S‖ + 1)) ≤ r₂ := le_max_right _ _
  have hr1_nn : 0 ≤ r₁ := le_max_left _ _
  have hr1_le : r₁ ≤ ‖S‖ :=
    max_le hSpos.le (by linarith [div_pos hε (by positivity : 0 < 2 * (‖T‖ + 1))])
  have hST_bound : ‖S‖ * ‖T‖ < r₁ * r₂ + ε := by
    have hε1 : ε / (2 * (‖T‖ + 1)) * ‖T‖ < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hε2 : ‖S‖ * (ε / (2 * (‖S‖ + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hstep1 : (‖S‖ - ε / (2 * (‖T‖ + 1))) * ‖T‖ ≤ r₁ * ‖T‖ :=
      mul_le_mul_of_nonneg_right h1_ge hTpos.le
    have hstep2 : r₁ * (‖T‖ - ε / (2 * (‖S‖ + 1))) ≤ r₁ * r₂ :=
      mul_le_mul_of_nonneg_left h2_ge hr1_nn
    have hstep3 : r₁ * (ε / (2 * (‖S‖ + 1))) ≤ ‖S‖ * (ε / (2 * (‖S‖ + 1))) :=
      mul_le_mul_of_nonneg_right hr1_le (div_nonneg hε.le (by positivity))
    nlinarith
  linarith

/-- The Bell--CHSH operator $\mathcal{B} = (A_1 + B_1) \widehat{\otimes} A_2 +
(A_1 - B_1) \widehat{\otimes} B_2$ on `HilbertTensor ℂ V₁ V₂`. -/
noncomputable def bellChshOperator {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (A₁ B₁ : V₁ →L[ℂ] V₁) (A₂ B₂ : V₂ →L[ℂ] V₂) :
    HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂ :=
  HilbertTensor.mapL (A₁ + B₁) A₂ + HilbertTensor.mapL (A₁ - B₁) B₂

/-- Definitional unfolding of `bellChshOperator`. -/
theorem bellChshOperator_def {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (A₁ B₁ : V₁ →L[ℂ] V₁) (A₂ B₂ : V₂ →L[ℂ] V₂) :
    bellChshOperator A₁ B₁ A₂ B₂ =
      HilbertTensor.mapL (A₁ + B₁) A₂ + HilbertTensor.mapL (A₁ - B₁) B₂ := (rfl)

/-- If $A_1, B_1, A_2, B_2$ are self-adjoint, then `bellChshOperator A₁ B₁ A₂ B₂` is
self-adjoint. -/
theorem isSelfAdjoint_bellChshOperator {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    {A₁ B₁ : V₁ →L[ℂ] V₁} {A₂ B₂ : V₂ →L[ℂ] V₂}
    (hA₁ : IsSelfAdjoint A₁) (hB₁ : IsSelfAdjoint B₁)
    (hA₂ : IsSelfAdjoint A₂) (hB₂ : IsSelfAdjoint B₂) :
    IsSelfAdjoint (bellChshOperator A₁ B₁ A₂ B₂) := by
  rw [bellChshOperator_def, isSelfAdjoint_iff, star_add, star_eq_adjoint, star_eq_adjoint,
    HilbertTensor.adjoint_mapL, HilbertTensor.adjoint_mapL, ← star_eq_adjoint, ← star_eq_adjoint,
    ← star_eq_adjoint, ← star_eq_adjoint, star_add, star_sub, hA₁.star_eq, hB₁.star_eq,
    hA₂.star_eq, hB₂.star_eq]

/-- **Bell--CHSH square identity**: for involutions $A_1^2 = B_1^2 = I$ and $A_2^2 = B_2^2 = I$,
$$\mathcal{B}^2 = 4(I \widehat{\otimes} I) + [A_1, B_1] \widehat{\otimes} [B_2, A_2].$$ -/
theorem bellChshOperator_sq {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {A₁ B₁ : V₁ →L[ℂ] V₁} {A₂ B₂ : V₂ →L[ℂ] V₂}
    (hA₁ : A₁ * A₁ = 1) (hB₁ : B₁ * B₁ = 1)
    (hA₂ : A₂ * A₂ = 1) (hB₂ : B₂ * B₂ = 1) :
    bellChshOperator A₁ B₁ A₂ B₂ * bellChshOperator A₁ B₁ A₂ B₂ =
      (4 : ℂ) • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) +
        HilbertTensor.mapL (A₁ * B₁ - B₁ * A₁) (B₂ * A₂ - A₂ * B₂) := by
  rw [bellChshOperator_def, add_mul, mul_add, mul_add,
    ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
    ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hA₂, hB₂]
  have h11 : (A₁ + B₁) * (A₁ + B₁) = (2 : ℂ) • 1 + (A₁ * B₁ + B₁ * A₁) := by
    rw [add_mul, mul_add, mul_add, hA₁, hB₁, two_smul]; abel
  have h22 : (A₁ - B₁) * (A₁ - B₁) = (2 : ℂ) • 1 + -(A₁ * B₁ + B₁ * A₁) := by
    rw [sub_mul, mul_sub, mul_sub, hA₁, hB₁, two_smul]; abel
  have h12 : (A₁ + B₁) * (A₁ - B₁) = -(A₁ * B₁ - B₁ * A₁) := by
    rw [add_mul, mul_sub, mul_sub, hA₁, hB₁]; abel
  have h21 : (A₁ - B₁) * (A₁ + B₁) = A₁ * B₁ - B₁ * A₁ := by
    rw [sub_mul, mul_add, mul_add, hA₁, hB₁]; abel
  rw [h11, h22, h12, h21, HilbertTensor.mapL_add_left,
    HilbertTensor.mapL_add_left ((2 : ℂ) • 1) (-(A₁ * B₁ + B₁ * A₁)) 1,
    HilbertTensor.mapL_smul_left, HilbertTensor.mapL_one_one,
    hilbertTensor_mapL_neg_left, hilbertTensor_mapL_neg_left, ← hilbertTensor_mapL_neg_right,
    ← add_assoc, add_assoc ((2 : ℂ) • 1 + HilbertTensor.mapL (A₁ * B₁ + B₁ * A₁) 1),
    ← HilbertTensor.mapL_add_right]
  have h4 : (2 : ℂ) • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) +
      (2 : ℂ) • 1 = (4 : ℂ) • 1 := by rw [← add_smul]; norm_num
  have hcomm : -(A₂ * B₂) + B₂ * A₂ = B₂ * A₂ - A₂ * B₂ := by abel
  rw [← h4, ← hcomm]
  abel

private lemma star_commutator_of_isSelfAdjoint {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {A B : V →L[ℂ] V} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    star (A * B - B * A) = -(A * B - B * A) := by
  rw [star_sub, star_mul, star_mul, hA.star_eq, hB.star_eq]; abel

private lemma nontrivial_hilbertTensor {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [Nontrivial V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [Nontrivial V₂] :
    Nontrivial (HilbertTensor ℂ V₁ V₂) := by
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  refine ⟨⟨HilbertTensor.tmul ℂ v₁ v₂, 0, fun h0 ↦ ?_⟩⟩
  have hnorm := congrArg norm h0
  rw [HilbertTensor.norm_tmul, norm_zero, mul_eq_zero] at hnorm
  rcases hnorm with h1 | h2
  · exact hv₁ (norm_eq_zero.mp h1)
  · exact hv₂ (norm_eq_zero.mp h2)

/-- **Equation (1)**: for two pairs of self-adjoint involutions $(A_1, B_1)$ and
$(A_2, B_2)$ on nontrivial complex Hilbert spaces $V_1$ and $V_2$,
$$\varrho(\mathcal{B}) = \sqrt{4 + \varrho([A_1, B_1])\,\varrho([A_2, B_2])}.$$ -/
theorem spectralRadius_bellChshOperator {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [Nontrivial V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂] [Nontrivial V₂]
    {A₁ B₁ : V₁ →L[ℂ] V₁} {A₂ B₂ : V₂ →L[ℂ] V₂}
    (hA₁sa : IsSelfAdjoint A₁) (hB₁sa : IsSelfAdjoint B₁)
    (hA₂sa : IsSelfAdjoint A₂) (hB₂sa : IsSelfAdjoint B₂)
    (hA₁2 : A₁ * A₁ = 1) (hB₁2 : B₁ * B₁ = 1)
    (hA₂2 : A₂ * A₂ = 1) (hB₂2 : B₂ * B₂ = 1) :
    opSpectralRadius (bellChshOperator A₁ B₁ A₂ B₂) =
      Real.sqrt (4 + opSpectralRadius (A₁ * B₁ - B₁ * A₁) *
        opSpectralRadius (A₂ * B₂ - B₂ * A₂)) := by
  have : Nontrivial (HilbertTensor ℂ V₁ V₂) := nontrivial_hilbertTensor
  let Bop := bellChshOperator A₁ B₁ A₂ B₂
  let C₁ := A₁ * B₁ - B₁ * A₁
  let C₂ := A₂ * B₂ - B₂ * A₂
  let X := HilbertTensor.mapL C₁ (-C₂)
  have hBsa : IsSelfAdjoint Bop := isSelfAdjoint_bellChshOperator hA₁sa hB₁sa hA₂sa hB₂sa
  have hB2_eq : Bop * Bop =
      (4 : ℂ) • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) + X := by
    have h := bellChshOperator_sq hA₁2 hB₁2 hA₂2 hB₂2
    have hneg : B₂ * A₂ - A₂ * B₂ = -C₂ := by dsimp [C₂]; abel
    rwa [hneg] at h
  have hXsa : IsSelfAdjoint X := by
    rw [isSelfAdjoint_iff, star_eq_adjoint, HilbertTensor.adjoint_mapL, ← star_eq_adjoint,
      ← star_eq_adjoint, star_commutator_of_isSelfAdjoint hA₁sa hB₁sa, star_neg,
      star_commutator_of_isSelfAdjoint hA₂sa hB₂sa, neg_neg, hilbertTensor_mapL_neg_left,
      ← hilbertTensor_mapL_neg_right]
  have hnorm_B2 : ‖Bop * Bop‖ = ‖Bop‖ ^ 2 := by
    have h1 : ‖star Bop * Bop‖ = ‖Bop‖ * ‖Bop‖ := CStarRing.norm_star_mul_self
    rw [hBsa.star_eq] at h1
    exact h1.trans (sq ‖Bop‖).symm
  have hnorm_X : ‖X‖ = opSpectralRadius C₁ * opSpectralRadius C₂ := by
    change ‖HilbertTensor.mapL C₁ (-C₂)‖ = opSpectralRadius C₁ * opSpectralRadius C₂
    rw [norm_hilbertTensor_mapL, norm_neg,
      opSpectralRadius_eq_norm_of_star_eq_neg (star_commutator_of_isSelfAdjoint hA₁sa hB₁sa),
      opSpectralRadius_eq_norm_of_star_eq_neg (star_commutator_of_isSelfAdjoint hA₂sa hB₂sa)]
  have hnorm_B2_eq : ‖Bop * Bop‖ = 4 + ‖X‖ := by
    refine le_antisymm ?_ ?_
    · rw [hB2_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_ofNat]
      have h1 : ‖(1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂)‖ ≤ 1 := norm_id_le
      nlinarith [norm_nonneg X]
    · by_cases hX0 : ‖X‖ = 0
      · rw [hX0, add_zero]
        have hXzero : X = 0 := norm_eq_zero.mp hX0
        have hB2_four : Bop * Bop = (4 : ℂ) •
            (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) := by
          rw [hB2_eq, hXzero, add_zero]
        have h1norm : ‖(1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂)‖ = 1 := norm_one
        rw [hB2_four, norm_smul, Complex.norm_ofNat, h1norm, mul_one]
      · have hsrC : (spectralRadius ℂ X).toReal = ‖X‖ := by
          rw [ContinuousLinearMap.spectralRadius_eq_nnNorm X hXsa, ENNReal.coe_toReal, coe_nnNorm]
        obtain ⟨z, hz, hznorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius X
        have hzeq : (z.re : ℂ) = z := (hXsa.mem_spectrum_eq_re hz).symm
        have hzmem : z.re ∈ spectrum ℝ X := by
          rw [mem_spectrum_real_iff_complex_clm, hzeq]; exact hz
        have habs_z : |z.re| = ‖X‖ := by
          have h1 : (‖z‖₊ : ℝ) = ‖X‖ := by
            rw [← hsrC, ← hznorm, ENNReal.coe_toReal]
          rw [← hzeq, Complex.nnNorm_real, coe_nnNorm] at h1
          exact h1
        have hmem_add (hplus : ‖X‖ ∈ spectrum ℝ X) : 4 + ‖X‖ ≤ ‖Bop * Bop‖ := by
          have hmemB2 : (4 + ‖X‖ : ℝ) ∈ spectrum ℝ (Bop * Bop) := by
            rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hB2_eq]
            rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hplus
            have heq : (4 + ‖X‖ : ℝ) • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) -
                ((4 : ℂ) • 1 + X) = ‖X‖ • 1 - X := by
              ext w
              have h4x : ((4 + ‖X‖ : ℝ) : ℂ) = 4 + (‖X‖ : ℂ) := by push_cast; rfl
              change ((4 + ‖X‖ : ℝ) : ℂ) • w - ((4 : ℂ) • w + X w) = (‖X‖ : ℂ) • w - X w
              rw [h4x, add_smul]
              abel
            rwa [heq]
          have hle := norm_le_of_mem_spectrum_real hmemB2
          rwa [abs_of_pos (by positivity)] at hle
        rcases eq_or_eq_neg_of_abs_eq habs_z with hzr | hzr
        · exact hmem_add (hzr ▸ hzmem)
        · have hminus : -‖X‖ ∈ spectrum ℝ X := hzr ▸ hzmem
          let U : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂ := HilbertTensor.mapL A₁ 1
          have hUU : U * U = 1 := by
            dsimp [U]; rw [← HilbertTensor.mapL_mul, hA₁2, mul_one, HilbertTensor.mapL_one_one]
          have hUXU : U * X * U = -X := by
            dsimp [U, X]
            rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul]
            have hconj : A₁ * C₁ * A₁ = -C₁ := by
              dsimp [C₁]
              calc
                A₁ * (A₁ * B₁ - B₁ * A₁) * A₁ =
                    (A₁ * A₁) * B₁ * A₁ - A₁ * (B₁ * A₁) * A₁ := by
                  rw [mul_sub, sub_mul, mul_assoc A₁ A₁ B₁]
                _ = (A₁ * A₁) * B₁ * A₁ - A₁ * B₁ * (A₁ * A₁) := by
                  simp only [mul_assoc]
                _ = B₁ * A₁ - A₁ * B₁ := by rw [hA₁2, one_mul, mul_one]
                _ = -(A₁ * B₁ - B₁ * A₁) := by abel
            rw [hconj, hilbertTensor_mapL_neg_left]
          have hplus : ‖X‖ ∈ spectrum ℝ X := by
            rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hminus ⊢
            intro hunit
            apply hminus
            have hconj_eq : (-‖X‖) • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂) - X =
                -(U * (‖X‖ • 1 - X) * U) := by
              rw [mul_sub, sub_mul, hUXU]
              have hU1U : U * (‖X‖ • (1 : HilbertTensor ℂ V₁ V₂ →L[ℂ] HilbertTensor ℂ V₁ V₂)) * U =
                  ‖X‖ • 1 := by
                rw [mul_smul_comm, smul_mul_assoc, mul_one, hUU]
              rw [hU1U, neg_smul]
              abel
            rw [hconj_eq]
            have hU_unit : IsUnit U := ⟨⟨U, U, hUU, hUU⟩, rfl⟩
            exact ((hU_unit.mul hunit).mul hU_unit).neg
          exact hmem_add hplus
  rw [opSpectralRadius_eq_norm_of_isSelfAdjoint hBsa, ← Real.sqrt_sq (norm_nonneg Bop),
    ← hnorm_B2, hnorm_B2_eq, hnorm_X]

/-- **Tsirelson's commutator bound**: for self-adjoint involutions $A, B$,
$\varrho([A, B]) \le 2$. -/
theorem spectralRadius_commutator_le_two {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {A B : V →L[ℂ] V} (hAsa : IsSelfAdjoint A) (hBsa : IsSelfAdjoint B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    opSpectralRadius (A * B - B * A) ≤ 2 := by
  rw [opSpectralRadius_eq_norm_of_star_eq_neg (star_commutator_of_isSelfAdjoint hAsa hBsa)]
  by_cases hnt : Nontrivial V
  · have hA1 : ‖A‖ = 1 := norm_eq_one_of_isSelfAdjoint_involution hAsa hA2
    have hB1 : ‖B‖ = 1 := norm_eq_one_of_isSelfAdjoint_involution hBsa hB2
    calc
      ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le A B) (norm_mul_le B A)
      _ = 2 := by rw [hA1, hB1]; norm_num
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : A * B - B * A = 0 := Subsingleton.elim _ _
    simp [h0]

/-- **Tsirelson's inequality**: for two pairs of self-adjoint involutions $(A_1, B_1)$ and
$(A_2, B_2)$ on nontrivial complex Hilbert spaces, $\varrho(\mathcal{B}) \le 2\sqrt{2}$. -/
theorem spectralRadius_bellChshOperator_le_two_sqrt_two {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [Nontrivial V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂] [Nontrivial V₂]
    {A₁ B₁ : V₁ →L[ℂ] V₁} {A₂ B₂ : V₂ →L[ℂ] V₂}
    (hA₁sa : IsSelfAdjoint A₁) (hB₁sa : IsSelfAdjoint B₁)
    (hA₂sa : IsSelfAdjoint A₂) (hB₂sa : IsSelfAdjoint B₂)
    (hA₁2 : A₁ * A₁ = 1) (hB₁2 : B₁ * B₁ = 1)
    (hA₂2 : A₂ * A₂ = 1) (hB₂2 : B₂ * B₂ = 1) :
    opSpectralRadius (bellChshOperator A₁ B₁ A₂ B₂) ≤ 2 * Real.sqrt 2 := by
  rw [spectralRadius_bellChshOperator hA₁sa hB₁sa hA₂sa hB₂sa hA₁2 hB₁2 hA₂2 hB₂2]
  have h1 := spectralRadius_commutator_le_two hA₁sa hB₁sa hA₁2 hB₁2
  have h2 := spectralRadius_commutator_le_two hA₂sa hB₂sa hA₂2 hB₂2
  have h1nn := opSpectralRadius_nonneg (A₁ * B₁ - B₁ * A₁)
  have h2nn := opSpectralRadius_nonneg (A₂ * B₂ - B₂ * A₂)
  calc
    Real.sqrt (4 + opSpectralRadius (A₁ * B₁ - B₁ * A₁) * opSpectralRadius (A₂ * B₂ - B₂ * A₂)) ≤
        Real.sqrt 8 := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]

end BellChsh

/-! ### Section 2: Exact spectral radius formula via $\sigma_{\mathbb{R}}(A + B)$ -/

section ExactSpectralRadiusFormula

/-- **Noncommutative involution commutator identity**: in any unital ring, if $A^2 = 1$ and
$B^2 = 1$, then
$$-[A, B]^2 = (A + B)^2 \bigl(4 \cdot 1 - (A + B)^2\bigr).$$ -/
theorem neg_commutator_sq_eq_polynomial {R : Type*} [Ring R] {A B : R}
    (hA : A * A = 1) (hB : B * B = 1) :
    -((A * B - B * A) * (A * B - B * A)) =
      ((A + B) * (A + B)) * ((4 : R) - (A + B) * (A + B)) := by
  have hS2 : (A + B) * (A + B) = 2 + (A * B + B * A) := by
    rw [add_mul, mul_add, mul_add, hA, hB]
    have h2 : (1 : R) + 1 = 2 := one_add_one_eq_two
    calc
      1 + A * B + (B * A + 1) = (1 + 1) + (A * B + B * A) := by abel
      _ = 2 + (A * B + B * A) := by rw [h2]
  have h4sub : (4 : R) - (2 + (A * B + B * A)) = 2 - (A * B + B * A) := by
    have h42 : (4 : R) - 2 = 2 := by norm_num
    calc
      (4 : R) - (2 + (A * B + B * A)) = ((4 : R) - 2) - (A * B + B * A) := by abel
      _ = 2 - (A * B + B * A) := by rw [h42]
  have hanti2 : (A * B + B * A) * (A * B + B * A) = A * B * (A * B) + B * A * (B * A) + 2 := by
    have h1 : A * B * (B * A) = 1 := by
      calc
        A * B * (B * A) = A * (B * B) * A := by simp only [mul_assoc]
        _ = 1 := by rw [hB, mul_one, hA]
    have h2 : B * A * (A * B) = 1 := by
      calc
        B * A * (A * B) = B * (A * A) * B := by simp only [mul_assoc]
        _ = 1 := by rw [hA, mul_one, hB]
    rw [add_mul, mul_add, mul_add, h1, h2]
    have h11 : (1 : R) + 1 = 2 := one_add_one_eq_two
    calc
      A * B * (A * B) + 1 + (1 + B * A * (B * A)) =
          A * B * (A * B) + B * A * (B * A) + (1 + 1) := by abel
      _ = A * B * (A * B) + B * A * (B * A) + 2 := by rw [h11]
  have hcomm2 : (A * B - B * A) * (A * B - B * A) = A * B * (A * B) + B * A * (B * A) - 2 := by
    have h1 : A * B * (B * A) = 1 := by
      calc
        A * B * (B * A) = A * (B * B) * A := by simp only [mul_assoc]
        _ = 1 := by rw [hB, mul_one, hA]
    have h2 : B * A * (A * B) = 1 := by
      calc
        B * A * (A * B) = B * (A * A) * B := by simp only [mul_assoc]
        _ = 1 := by rw [hA, mul_one, hB]
    rw [sub_mul, mul_sub, mul_sub, h1, h2]
    have h11 : (1 : R) + 1 = 2 := one_add_one_eq_two
    calc
      A * B * (A * B) - 1 - (1 - B * A * (B * A)) =
          A * B * (A * B) + B * A * (B * A) - (1 + 1) := by abel
      _ = A * B * (A * B) + B * A * (B * A) - 2 := by rw [h11]
  rw [hS2, h4sub, hcomm2, add_mul, mul_sub, mul_sub, hanti2, add_mul (A * B) (B * A) 2,
    mul_add (2 : R) (A * B) (B * A)]
  have hc1 : A * B * 2 = 2 * (A * B) := by rw [mul_two, two_mul]
  have hc2 : B * A * 2 = 2 * (B * A) := by rw [mul_two, two_mul]
  have h22 : (2 : R) * 2 = 4 := by norm_num
  rw [hc1, hc2, h22]
  abel_nf
  rw [show (-1 : ℤ) • (2 : R) + 4 = 2 by norm_num]

/-- **Theorem 1 (, supremum form)**: for any two self-adjoint involutions $A, B$
on a complex Hilbert space $V$,
$$\varrho([A, B]) = \sup_{\lambda \in \sigma_{\mathbb{R}}(A + B)}
\sqrt{\lambda^2 (4 - \lambda^2)}.$$ -/
theorem spectralRadius_commutator_eq_sSup {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {A B : V →L[ℂ] V} (hAsa : IsSelfAdjoint A) (hBsa : IsSelfAdjoint B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    opSpectralRadius (A * B - B * A) =
      sSup ((fun l : ℝ ↦ Real.sqrt (l ^ 2 * (4 - l ^ 2))) '' spectrum ℝ (A + B)) := by
  by_cases hnt : Nontrivial V
  · set C := A * B - B * A
    set S := A + B
    set K := -(C * C)
    have hSsa : IsSelfAdjoint S := by rw [isSelfAdjoint_iff, star_add, hAsa.star_eq, hBsa.star_eq]
    have hCstar : star C = -C := star_commutator_of_isSelfAdjoint hAsa hBsa
    have hKsa : IsSelfAdjoint K := by
      dsimp [K]; rw [isSelfAdjoint_iff, star_neg, star_mul, hCstar, neg_mul_neg]
    have hnormK : ‖K‖ = ‖C‖ ^ 2 := by
      have h1 : ‖star C * C‖ = ‖C‖ * ‖C‖ := CStarRing.norm_star_mul_self
      rw [hCstar, neg_mul, norm_neg] at h1
      dsimp [K]
      rw [norm_neg]
      exact h1.trans (sq ‖C‖).symm
    have hpoly : K = aeval S (X ^ 2 * (Polynomial.C (4 : ℂ) - X ^ 2)) := by
      dsimp [K, S]
      rw [neg_commutator_sq_eq_polynomial hA2 hB2]
      have h4 : algebraMap ℂ (V →L[ℂ] V) 4 = (4 : V →L[ℂ] V) := by
        rw [Algebra.algebraMap_eq_smul_one]
        ext x
        rw [FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
          show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Nat.cast_smul_eq_nsmul]
        rfl
      simp [sq, map_mul, map_sub, aeval_C, aeval_X, h4]
    have hspecK : spectrum ℝ K = (fun l : ℝ ↦ l ^ 2 * (4 - l ^ 2)) '' spectrum ℝ S := by
      ext μ
      rw [mem_spectrum_real_iff_complex_clm, hpoly, spectrum.map_polynomial_aeval]
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, mem_image]
      constructor
      · rintro ⟨z, hz, hzeq⟩
        have hz_re : (z.re : ℂ) = z := (hSsa.mem_spectrum_eq_re hz).symm
        have hz_mem : z.re ∈ spectrum ℝ S := by
          rw [mem_spectrum_real_iff_complex_clm, hz_re]; exact hz
        refine ⟨z.re, hz_mem, ?_⟩
        apply Complex.ofReal_injective
        push_cast
        rw [hz_re]; exact hzeq
      · rintro ⟨l, hl, rfl⟩
        refine ⟨(l : ℂ), (mem_spectrum_real_iff_complex_clm S l).mp hl, ?_⟩
        push_cast; rfl
    have hSspec_ne : (spectrum ℝ S).Nonempty := spectrum_real_nonempty_of_isSelfAdjoint hSsa
    have hS_norm_le : ‖S‖ ≤ 2 := by
      have hA1 : ‖A‖ = 1 := norm_eq_one_of_isSelfAdjoint_involution hAsa hA2
      have hB1 : ‖B‖ = 1 := norm_eq_one_of_isSelfAdjoint_involution hBsa hB2
      exact (norm_add_le A B).trans_eq (by rw [hA1, hB1]; norm_num)
    have hf_nonneg : ∀ l ∈ spectrum ℝ S, 0 ≤ l ^ 2 * (4 - l ^ 2) := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := abs_le.mp ((norm_le_of_mem_spectrum_real hl).trans hS_norm_le)
      exact mul_nonneg (sq_nonneg l) (by nlinarith)
    have hKspec_nonneg : ∀ μ ∈ spectrum ℝ K, 0 ≤ μ := by
      intro μ hμ
      rw [hspecK] at hμ
      rcases hμ with ⟨l, hl, rfl⟩
      exact hf_nonneg l hl
    have hnormK_eq_sSup : ‖K‖ = sSup (spectrum ℝ K) :=
      norm_eq_sSup_spectrum_real_of_nonneg hKsa hKspec_nonneg
    rw [opSpectralRadius_eq_norm_of_star_eq_neg hCstar, ← Real.sqrt_sq (norm_nonneg C), ← hnormK,
      hnormK_eq_sSup, hspecK]
    set f : ℝ → ℝ := fun l ↦ l ^ 2 * (4 - l ^ 2)
    have hf_bdd : BddAbove (f '' spectrum ℝ S) := by
      rw [← hspecK]
      exact ⟨‖K‖, fun μ hμ ↦ (le_abs_self μ).trans (norm_le_of_mem_spectrum_real hμ)⟩
    have hsqrt_bdd : BddAbove ((fun l ↦ Real.sqrt (f l)) '' spectrum ℝ S) := by
      refine ⟨Real.sqrt (sSup (f '' spectrum ℝ S)), ?_⟩
      rintro _ ⟨l, hl, rfl⟩
      exact Real.sqrt_le_sqrt (le_csSup hf_bdd ⟨l, hl, rfl⟩)
    refine le_antisymm ?_ ?_
    · rw [Real.sqrt_le_iff]
      refine ⟨Real.sSup_nonneg (by rintro _ ⟨l, _, rfl⟩; exact Real.sqrt_nonneg _), ?_⟩
      refine csSup_le (hSspec_ne.image f) ?_
      rintro _ ⟨l, hl, rfl⟩
      have hle : Real.sqrt (f l) ≤ sSup ((fun x ↦ Real.sqrt (f x)) '' spectrum ℝ S) :=
        le_csSup hsqrt_bdd ⟨l, hl, rfl⟩
      calc
        f l = Real.sqrt (f l) ^ 2 := (Real.sq_sqrt (hf_nonneg l hl)).symm
        _ ≤ (sSup ((fun x ↦ Real.sqrt (f x)) '' spectrum ℝ S)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    · refine csSup_le (hSspec_ne.image _) ?_
      rintro _ ⟨l, hl, rfl⟩
      exact Real.sqrt_le_sqrt (le_csSup hf_bdd ⟨l, hl, rfl⟩)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hC0 : A * B - B * A = 0 := Subsingleton.elim _ _
    have hspec0 : spectrum ℝ (A + B) = ∅ := by
      ext μ
      rw [spectrum.mem_iff]
      exact iff_of_false (not_not.mpr (isUnit_of_subsingleton _)) (Set.notMem_empty μ)
    simp [opSpectralRadius_def, hC0]

/-- **Theorem 1 (, attaining minimizer form)**: on a nontrivial complex Hilbert
space $V$, for any two self-adjoint involutions $A, B$, there exists $\lambda_0 \in
\sigma_{\mathbb{R}}(A + B)$ minimizing $|\lambda^2 - 2|$ over $\sigma_{\mathbb{R}}(A + B)$ such
that $\varrho([A, B]) = \sqrt{\lambda_0^2 (4 - \lambda_0^2)}$. -/
theorem exists_closest_sq_two_spectralRadius_commutator {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    {A B : V →L[ℂ] V} (hAsa : IsSelfAdjoint A) (hBsa : IsSelfAdjoint B)
    (hA2 : A * A = 1) (hB2 : B * B = 1) :
    ∃ l₀ ∈ spectrum ℝ (A + B),
      (∀ l ∈ spectrum ℝ (A + B), |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2|) ∧
      opSpectralRadius (A * B - B * A) = Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
  let S := A + B
  have hSsa : IsSelfAdjoint S := by rw [isSelfAdjoint_iff, star_add, hAsa.star_eq, hBsa.star_eq]
  have hSspec_ne : (spectrum ℝ S).Nonempty := spectrum_real_nonempty_of_isSelfAdjoint hSsa
  have hSspec_comp : IsCompact (spectrum ℝ S) := by
    have hclosed : IsClosed (spectrum ℝ S) := spectrum.isClosed S
    have hbdd : Bornology.IsBounded (spectrum ℝ S) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨‖S‖, fun μ hμ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact norm_le_of_mem_spectrum_real hμ
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont : ContinuousOn (fun l : ℝ ↦ |l ^ 2 - 2|) (spectrum ℝ S) :=
    ((continuous_pow 2).sub continuous_const).abs.continuousOn
  obtain ⟨l₀, hl₀, hmin⟩ := hSspec_comp.exists_isMinOn hSspec_ne hcont
  refine ⟨l₀, hl₀, fun l hl ↦ hmin hl, ?_⟩
  rw [spectralRadius_commutator_eq_sSup hAsa hBsa hA2 hB2]
  have hmax : ∀ l ∈ spectrum ℝ S,
      Real.sqrt (l ^ 2 * (4 - l ^ 2)) ≤ Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)) := by
    intro l hl
    refine Real.sqrt_le_sqrt ?_
    have hle : |l₀ ^ 2 - 2| ≤ |l ^ 2 - 2| := hmin hl
    have hsq_le : (l₀ ^ 2 - 2) ^ 2 ≤ (l ^ 2 - 2) ^ 2 := by
      rw [← sq_abs (l₀ ^ 2 - 2), ← sq_abs (l ^ 2 - 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    nlinarith
  refine le_antisymm (csSup_le (hSspec_ne.image _) ?_)
    (le_csSup ⟨Real.sqrt (l₀ ^ 2 * (4 - l₀ ^ 2)), by rintro _ ⟨l, hl, rfl⟩; exact hmax l hl⟩
      ⟨l₀, hl₀, rfl⟩)
  rintro _ ⟨l, hl, rfl⟩
  exact hmax l hl

end ExactSpectralRadiusFormula

/-! ### Section 2 Subtlety Witness on $\mathbb{C}^3$ -/

section ClosenessSubtlety

private noncomputable def vec3 (a b c : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c

@[simp] private lemma vec3_zero (a b c : ℂ) : vec3 a b c 0 = a := (rfl)
@[simp] private lemma vec3_one (a b c : ℂ) : vec3 a b c 1 = b := (rfl)
@[simp] private lemma vec3_two (a b c : ℂ) : vec3 a b c 2 = c := (rfl)

@[simp] private lemma eucl3_sub (u w : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (u - w) i = u i - w i := (rfl)
@[simp] private lemma eucl3_add (u w : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (u + w) i = u i + w i := (rfl)
@[simp] private lemma eucl3_smul (c : ℂ) (u : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (c • u) i = c * u i := (rfl)
@[simp] private lemma eucl3_rsmul (r : ℝ) (u : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    (r • u) i = (r : ℂ) * u i := (rfl)
@[simp] private lemma eucl3_zero (i : Fin 3) :
    (0 : EuclideanSpace ℂ (Fin 3)) i = 0 := (rfl)

private noncomputable def diag3CLM (d0 d1 d2 : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec3 (d0 * v 0) (d1 * v 1) (d2 * v 2)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp] private lemma diag3CLM_zero (d0 d1 d2 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    diag3CLM d0 d1 d2 v 0 = d0 * v 0 := (rfl)
@[simp] private lemma diag3CLM_one (d0 d1 d2 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    diag3CLM d0 d1 d2 v 1 = d1 * v 1 := (rfl)
@[simp] private lemma diag3CLM_two (d0 d1 d2 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    diag3CLM d0 d1 d2 v 2 = d2 * v 2 := (rfl)

private noncomputable def block23CLM (a11 a12 a21 a22 : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec3 (v 0) (a11 * v 1 + a12 * v 2) (a21 * v 1 + a22 * v 2)
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp] private lemma block23CLM_zero (a11 a12 a21 a22 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    block23CLM a11 a12 a21 a22 v 0 = v 0 := (rfl)
@[simp] private lemma block23CLM_one (a11 a12 a21 a22 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    block23CLM a11 a12 a21 a22 v 1 = a11 * v 1 + a12 * v 2 := (rfl)
@[simp] private lemma block23CLM_two (a11 a12 a21 a22 : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    block23CLM a11 a12 a21 a22 v 2 = a21 * v 1 + a22 * v 2 := (rfl)

/-- First involution $A = \mathrm{diag}(1, 1, -1)$ on $\mathbb{C}^3$ from Section 2. -/
noncomputable def closenessSubtletyA :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  diag3CLM 1 1 (-1)

/-- Involutive second matrix $B = \mathrm{diag}(1, \begin{pmatrix} 2x-1 & 2\sqrt{x(1-x)} \\
2\sqrt{x(1-x)} & 1-2x \end{pmatrix})$ at $x = 1/100$ (where $2\sqrt{x(1-x)} = 3\sqrt{11}/50$). -/
noncomputable def closenessSubtletyB :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  block23CLM (-49 / 50) (3 * (Real.sqrt 11 : ℂ) / 50) (3 * (Real.sqrt 11 : ℂ) / 50) (49 / 50)

/-- Literal printed matrix $B_{\mathrm{lit}}$ in lines 329--333 with off-diagonal $\sqrt{x(1-x)}
= 3\sqrt{11}/100$ at $x = 1/100$, which fails $B_{\mathrm{lit}}^2 = I$. -/
noncomputable def closenessSubtletyLiteralB :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  block23CLM (-49 / 50) (3 * (Real.sqrt 11 : ℂ) / 100) (3 * (Real.sqrt 11 : ℂ) / 100) (49 / 50)

/-- The literal printed matrix `closenessSubtletyLiteralB` is not an involution. -/
theorem not_closenessSubtletyLiteralB_mul_self :
    closenessSubtletyLiteralB * closenessSubtletyLiteralB ≠ 1 := by
  intro h
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
    T (vec3 0 1 0) 1) h
  change closenessSubtletyLiteralB (closenessSubtletyLiteralB (vec3 0 1 0)) 1 =
    (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) (vec3 0 1 0) 1 at h1
  simp only [closenessSubtletyLiteralB, block23CLM_one, block23CLM_two, vec3_one, vec3_two,
    one_apply_eq_self] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re,
    Complex.re_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofNat, Complex.neg_im,
    Complex.div_ofNat_im, sub_zero, add_zero, mul_one, mul_zero,
    Complex.one_re] at hre
  have hsq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- `closenessSubtletyA` is an involution ($A^2 = I$). -/
theorem closenessSubtletyA_mul_self : closenessSubtletyA * closenessSubtletyA = 1 := by
  ext v i; fin_cases i
  · change closenessSubtletyA (closenessSubtletyA v) 0 = v 0; simp [closenessSubtletyA]
  · change closenessSubtletyA (closenessSubtletyA v) 1 = v 1; simp [closenessSubtletyA]
  · change closenessSubtletyA (closenessSubtletyA v) 2 = v 2; simp [closenessSubtletyA]

/-- `closenessSubtletyB` is an involution ($B^2 = I$). -/
theorem closenessSubtletyB_mul_self : closenessSubtletyB * closenessSubtletyB = 1 := by
  have hsq : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  ext v i; fin_cases i
  · change closenessSubtletyB (closenessSubtletyB v) 0 = v 0; simp [closenessSubtletyB]
  · change closenessSubtletyB (closenessSubtletyB v) 1 = v 1
    simp only [closenessSubtletyB, block23CLM_one, block23CLM_two]
    linear_combination (9 / 2500 : ℂ) * v 1 * hsq
  · change closenessSubtletyB (closenessSubtletyB v) 2 = v 2
    simp only [closenessSubtletyB, block23CLM_one, block23CLM_two]
    linear_combination (9 / 2500 : ℂ) * v 2 * hsq

/-- For $x = 1/100$, the real spectrum of `closenessSubtletyA + closenessSubtletyB` equals
`{-1 / 5, 1 / 5, 2}`. -/
theorem spectrum_real_closenessSubtlety_add :
    spectrum ℝ (closenessSubtletyA + closenessSubtletyB) = {-1 / 5, 1 / 5, 2} := by
  have hsqR : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hsqC : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by exact_mod_cast hsqR
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hnotUnit
    by_contra! hne
    rcases hne with ⟨h1, h2, h3⟩
    have hc1 : (μ : ℂ) + 1 / 5 ≠ 0 := by
      intro h; apply h1
      have h' : ((μ + 1 / 5 : ℝ) : ℂ) = 0 := by push_cast; exact h
      linarith [Complex.ofReal_eq_zero.mp h']
    have hc2 : (μ : ℂ) - 1 / 5 ≠ 0 := by
      intro h; apply h2
      have h' : ((μ - 1 / 5 : ℝ) : ℂ) = 0 := by push_cast; exact h
      linarith [Complex.ofReal_eq_zero.mp h']
    have hc3 : (μ : ℂ) - 2 ≠ 0 := by
      intro h; apply h3
      have h' : ((μ - 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
      linarith [Complex.ofReal_eq_zero.mp h']
    have hdet : (μ : ℂ) ^ 2 - 1 / 25 ≠ 0 := by
      have hfac : (μ : ℂ) ^ 2 - 1 / 25 = ((μ : ℂ) - 1 / 5) * ((μ : ℂ) + 1 / 5) := by ring
      rw [hfac]; exact mul_ne_zero hc2 hc1
    apply hnotUnit
    rw [isUnit_iff_bijective]
    have hinj : Function.Injective
        ((μ • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
          (closenessSubtletyA + closenessSubtletyB)).toLinearMap) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 0) hv
      have hv1 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 1) hv
      have hv2 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) hv
      change ((μ • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
          (closenessSubtletyA + closenessSubtletyB)) v) 0 = 0 at hv0
      change ((μ • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
          (closenessSubtletyA + closenessSubtletyB)) v) 1 = 0 at hv1
      change ((μ • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
          (closenessSubtletyA + closenessSubtletyB)) v) 2 = 0 at hv2
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, eucl3_sub, eucl3_add,
        eucl3_rsmul, closenessSubtletyA, closenessSubtletyB, diag3CLM_zero, diag3CLM_one,
        diag3CLM_two, block23CLM_zero, block23CLM_one, block23CLM_two] at hv0 hv1 hv2
      have h0 : v 0 = 0 := by
        have h0' : ((μ : ℂ) - 2) * v 0 = 0 := by linear_combination hv0
        exact (mul_eq_zero.mp h0').resolve_left hc3
      have h1' : ((μ : ℂ) ^ 2 - 1 / 25) * v 1 = 0 := by
        linear_combination
          ((μ : ℂ) + 1 / 50) * hv1 + ((3 * (Real.sqrt 11 : ℂ) / 50) * hv2) +
            (9 / 2500 : ℂ) * v 1 * hsqC
      have h2' : ((μ : ℂ) ^ 2 - 1 / 25) * v 2 = 0 := by
        linear_combination
          ((3 * (Real.sqrt 11 : ℂ) / 50) * hv1) + ((μ : ℂ) - 1 / 50) * hv2 +
            (9 / 2500 : ℂ) * v 2 * hsqC
      ext i; fin_cases i
      · exact h0
      · exact (mul_eq_zero.mp h1').resolve_left hdet
      · exact (mul_eq_zero.mp h2').resolve_left hdet
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  · rintro (rfl | rfl | rfl)
    · intro hunit
      let v : EuclideanSpace ℂ (Fin 3) := vec3 0 (-3 * (Real.sqrt 11 : ℂ)) 11
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) h0
        simp [v] at h2
      refine hv_ne ((isUnit_iff_bijective.mp hunit).1 ?_)
      rw [map_zero]
      ext i; fin_cases i
      · change ((-1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 0 = 0
        simp [v, closenessSubtletyA, closenessSubtletyB]
      · change ((-1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 1 = 0
        simp only [eucl3_sub, eucl3_add, eucl3_rsmul, closenessSubtletyA, closenessSubtletyB,
          diag3CLM_one, block23CLM_one, v, vec3_one, vec3_two]
        push_cast; ring
      · change ((-1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 2 = 0
        simp only [eucl3_sub, eucl3_add, eucl3_rsmul, closenessSubtletyA, closenessSubtletyB,
          diag3CLM_two, block23CLM_two, v, vec3_one, vec3_two]
        push_cast; linear_combination (9 / 50 : ℂ) * hsqC
    · intro hunit
      let v : EuclideanSpace ℂ (Fin 3) := vec3 0 (3 * (Real.sqrt 11 : ℂ)) 9
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) h0
        simp [v] at h2
      refine hv_ne ((isUnit_iff_bijective.mp hunit).1 ?_)
      rw [map_zero]
      ext i; fin_cases i
      · change ((1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 0 = 0
        simp [v, closenessSubtletyA, closenessSubtletyB]
      · change ((1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 1 = 0
        simp only [eucl3_sub, eucl3_add, eucl3_rsmul, closenessSubtletyA, closenessSubtletyB,
          diag3CLM_one, block23CLM_one, v, vec3_one, vec3_two]
        push_cast; ring
      · change ((1 / 5 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 2 = 0
        simp only [eucl3_sub, eucl3_add, eucl3_rsmul, closenessSubtletyA, closenessSubtletyB,
          diag3CLM_two, block23CLM_two, v, vec3_one, vec3_two]
        push_cast; linear_combination (-9 / 50 : ℂ) * hsqC
    · intro hunit
      let v : EuclideanSpace ℂ (Fin 3) := vec3 1 0 0
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h0' := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 0) h0
        simp [v] at h0'
      refine hv_ne ((isUnit_iff_bijective.mp hunit).1 ?_)
      rw [map_zero]
      ext i; fin_cases i
      · change ((2 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 0 = 0
        simp only [eucl3_sub, eucl3_add, eucl3_rsmul, closenessSubtletyA, closenessSubtletyB,
          diag3CLM_zero, block23CLM_zero, v, vec3_zero]
        push_cast; ring
      · change ((2 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 1 = 0
        simp [v, closenessSubtletyA, closenessSubtletyB]
      · change ((2 : ℝ) • v - (closenessSubtletyA v + closenessSubtletyB v)) 2 = 0
        simp [v, closenessSubtletyA, closenessSubtletyB]

/-- In the $3 \times 3$ example, $\lambda = 2$ is strictly closer to $\sqrt{2}$ than
$\lambda = \pm 1/5$. -/
theorem closenessSubtlety_two_closer_to_sqrt_two :
    |(2 : ℝ) - Real.sqrt 2| < |(1 / 5 : ℝ) - Real.sqrt 2| ∧
      |(2 : ℝ) - Real.sqrt 2| < |(-1 / 5 : ℝ) - Real.sqrt 2| := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 6 / 5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
  constructor <;> linarith

/-- In the $3 \times 3$ example, $(\pm 1/5)^2$ is strictly closer to $2$ than $2^2$. -/
theorem closenessSubtlety_one_fifth_sq_closer_to_two :
    |(1 / 5 : ℝ) ^ 2 - 2| < |(2 : ℝ) ^ 2 - 2| ∧
      |(-1 / 5 : ℝ) ^ 2 - 2| < |(2 : ℝ) ^ 2 - 2| := by
  norm_num

end ClosenessSubtlety

end Papers.arxiv_2601_09392

end
