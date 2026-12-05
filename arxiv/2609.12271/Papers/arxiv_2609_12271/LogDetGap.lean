module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_12271.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quantitative Log-Determinant Bounds, Jensen Gap, and Gaussian Profile Likelihood

Quantitative log-determinant Lipschitz estimates, two-sided Jensen-gap bounds, and Gaussian block
profile log-likelihood characterization under standard Lean axioms, following Section 2 and
Subsection 4.1 of Hubeyb Gurdogan and Georg Menz, *A Sharp Signal-to-Noise Threshold for
Quasi-Maximum Likelihood Breakpoint Estimation* (`arXiv:2609.12271`).

## Main declarations

- `jensenGapLogDet`, `jensenGapLogDet_def`, `jensenGapLogDet_zero`, `jensenGapLogDet_one`,
  `jensenGapLogDet_symm`, `jensenGapLogDet_nonneg`
- `hasDerivAt_inv_segment`, `hasDerivAt_trace_inv_mul_segment`, `hasDerivAt_deriv_log_det_segment`
- `frobenius_norm_inv_sqrt_sandwich_bounds`
- `jensenGapLogDet_eq_integral`, `jensenGapLogDet_ge`, `jensenGapLogDet_le`,
  `jensenGapLogDet_bounds`, `jensenGapLogDet_ge_of_eigenvalue_bounds`,
  `jensenGapLogDet_le_of_eigenvalue_bounds`, `jensenGapLogDet_bounds_of_eigenvalue_bounds`
- `abs_log_det_sub_le_frobenius`, `abs_log_det_sub_le_spectralNorm`,
  `bddAbove_spectralNorm_inv_segment`, `abs_log_det_sub_le_frobenius_sSup`,
  `abs_log_det_sub_le_spectralNorm_sSup`
- `gaussianBreakLogLik`, `gaussianBreakLogLik_le`, `gaussianBreakLogLik_lt`,
  `gaussianBreakLogLik_at_sampleSecondMoments`, `gaussianBreakLogLik_max_eq_qmlObj`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`rem:interpretation_qml_objective_function`, `lem:lipischitz_log_det`, `equ:lipischitz_log_det`,
`lem:jensen_gap_logdet`, `eq:gp_logdet`, `eq:gpp_logdet`, `eq:jensen_gap_logdet_identity`,
`equ:frobenius_operator_norm_estimate`, `equ:jensen_gap`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2609_12271

/-! ### 1. Jensen Gap Definition and Basic Identities -/

/-- The Jensen gap `log det ((1 - t) • A + t • B) - ((1 - t) * log det A + t * log det B)`. -/
def jensenGapLogDet {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) : ℝ :=
  Real.log ((1 - t) • A + t • B).det - ((1 - t) * Real.log A.det + t * Real.log B.det)

theorem jensenGapLogDet_def {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) :
    jensenGapLogDet A B t = Real.log ((1 - t) • A + t • B).det -
      ((1 - t) * Real.log A.det + t * Real.log B.det) := by rfl

@[simp, grind =] theorem jensenGapLogDet_zero {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    jensenGapLogDet A B 0 = 0 := by simp [jensenGapLogDet_def]
@[simp, grind =] theorem jensenGapLogDet_one {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) :
    jensenGapLogDet A B 1 = 0 := by simp [jensenGapLogDet_def]

/-- Symmetry of `jensenGapLogDet` under swapping `A, B` and `t ↦ 1 - t`. -/
theorem jensenGapLogDet_symm {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) (t : ℝ) :
    jensenGapLogDet A B t = jensenGapLogDet B A (1 - t) := by
  simp only [jensenGapLogDet_def, sub_sub_cancel, add_comm]

/-- Nonnegativity of `jensenGapLogDet` for positive-definite matrices and `t ∈ [0, 1]`. -/
theorem jensenGapLogDet_nonneg {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ jensenGapLogDet A B t := by
  rw [jensenGapLogDet_def, sub_nonneg]
  exact Matrix.log_det_convex_combination_ge hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-! ### 2. First and Second Derivatives Along Affine Segments -/

/-- Derivative of `s ↦ ((1 - s) • A + s • B)⁻¹` at any invertible point `t`. -/
theorem hasDerivAt_inv_segment {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) {t : ℝ}
    (ht : ((1 - t) • A + t • B).det ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ((1 - s) • A + s • B)⁻¹)
      (-((1 - t) • A + t • B)⁻¹ * (B - A) * ((1 - t) • A + t • B)⁻¹) t := by
  have hseg : HasDerivAt (fun s : ℝ ↦ (1 - s) • A + s • B) (B - A) t :=
    ((((hasDerivAt_id t).const_sub 1).smul_const A).add
      ((hasDerivAt_id t).smul_const B)).congr_deriv (by module)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)
  rw [show (fun s : ℝ ↦ ((1 - s) • A + s • B)⁻¹) = fun s : ℝ ↦ Ring.inverse ((1 - s) • A + s • B)
    from funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse _]
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hseg hu).congr_deriv ?_
  have huinv : ((u⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) : Matrix (Fin q) (Fin q) ℝ) =
      ((1 - t) • A + t • B)⁻¹ := by rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp [ContinuousLinearMap.mulLeftRight_apply, huinv, Matrix.mul_assoc]

/-- Derivative of `s ↦ trace (((1 - s) • A + s • B)⁻¹ * (B - A))` at any invertible point `t`. -/
theorem hasDerivAt_trace_inv_mul_segment {q : ℕ} (A B : Matrix (Fin q) (Fin q) ℝ) {t : ℝ}
    (ht : ((1 - t) • A + t • B).det ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (((1 - s) • A + s • B)⁻¹ * (B - A)).trace)
      (-(((1 - t) • A + t • B)⁻¹ * (B - A) * ((1 - t) • A + t • B)⁻¹ * (B - A)).trace) t := by
  let L : Matrix (Fin q) (Fin q) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ (M * (B - A)).trace, map_add' := fun X Y ↦ by rw [Matrix.add_mul,
        Matrix.trace_add], map_smul' := fun r X ↦ by simp
      cont := continuous_id.matrix_trace.comp (continuous_id.mul continuous_const) }
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_inv_segment A B ht)).congr_deriv ?_
  change (-((1 - t) • A + t • B)⁻¹ * (B - A) * ((1 - t) • A + t • B)⁻¹ * (B - A)).trace = _
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]

private lemma frobenius_norm_sq_sqrt_sandwich {q : ℕ} {C : Matrix (Fin q) (Fin q) ℝ}
    (hC : C.PosDef) {D : Matrix (Fin q) (Fin q) ℝ} (hD : D.IsHermitian) :
    ‖CFC.sqrt C⁻¹ * D * CFC.sqrt C⁻¹‖ ^ 2 = (C⁻¹ * D * C⁻¹ * D).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    (Matrix.isHermitian_sqrt_mul_mul_sqrt C⁻¹ hD).eq,
    hC.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self D,
    Matrix.trace_mul_comm (D * C⁻¹ * D) C⁻¹]; simp only [Matrix.mul_assoc]

/-- Second derivative identity for `s ↦ Real.log ((1 - s) • A + s • B).det` on `[0, 1]`. -/
theorem hasDerivAt_deriv_log_det_segment {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (deriv (fun s : ℝ ↦ Real.log ((1 - s) • A + s • B).det))
      (-‖CFC.sqrt ((1 - t) • A + t • B)⁻¹ * (B - A) *
        CFC.sqrt ((1 - t) • A + t • B)⁻¹‖ ^ 2) t := by
  let seg : ℝ → selfAdjoint (Matrix (Fin q) (Fin q) ℝ) := fun s ↦ ⟨(1 - s) • A + s • B,
    Matrix.isHermitian_iff_isSelfAdjoint.mp ((hA.isHermitian.smul (star_trivial (1 - s))).add
      (hB.isHermitian.smul (star_trivial s)))⟩
  have hCt : ((1 - t) • A + t • B).PosDef := hA.one_sub_smul_add_smul hB ht
  have hopen : ∀ᶠ s in 𝓝 t, ((1 - s) • A + s • B).PosDef :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage
      (Continuous.subtype_mk (by fun_prop) _ : Continuous seg)).mem_nhds hCt
  have hd := (hasDerivAt_trace_inv_mul_segment A B hCt.det_pos.ne').congr_of_eventuallyEq
    (hopen.mono fun s hs ↦ (Matrix.hasDerivAt_log_det_segment_at hs).deriv)
  rwa [← frobenius_norm_sq_sqrt_sandwich hCt (hB.isHermitian.sub hA.isHermitian)] at hd

/-! ### 3. Frobenius Sandwich Estimate -/

private lemma spectralNorm_sqrt_sq {q : ℕ} {C : Matrix (Fin q) (Fin q) ℝ} (hC : C.PosDef) :
    Matrix.spectralNorm (CFC.sqrt C) ^ 2 = Matrix.spectralNorm C := by
  have hR : (CFC.sqrt C)ᵀ = CFC.sqrt C := by simpa [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  rw [← Matrix.spectralNorm_transpose_mul_self (CFC.sqrt C), hR,
    CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]

private lemma frobenius_norm_sandwich_le {q : ℕ} (M D : Matrix (Fin q) (Fin q) ℝ) :
    ‖M * D * M‖ ≤ Matrix.spectralNorm M ^ 2 * ‖D‖ :=
  calc ‖M * D * M‖ ≤ ‖M * D‖ * Matrix.spectralNorm M :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
    _ ≤ (Matrix.spectralNorm M * ‖D‖) * Matrix.spectralNorm M := mul_le_mul_of_nonneg_right
        (Matrix.frobenius_norm_mul_le_spectralNorm_mul M D) (Matrix.spectralNorm_nonneg M)
    _ = Matrix.spectralNorm M ^ 2 * ‖D‖ := by ring

/-- Two-sided Frobenius norm sandwich for congruence by `CFC.sqrt C⁻¹` when `C.PosDef`. -/
theorem frobenius_norm_inv_sqrt_sandwich_bounds {q : ℕ} [NeZero q]
    {C : Matrix (Fin q) (Fin q) ℝ} (hC : C.PosDef) (D : Matrix (Fin q) (Fin q) ℝ) :
    hC.isHermitian.maxEigenvalue⁻¹ * ‖D‖ ≤ ‖CFC.sqrt C⁻¹ * D * CFC.sqrt C⁻¹‖ ∧
      ‖CFC.sqrt C⁻¹ * D * CFC.sqrt C⁻¹‖ ≤ hC.isHermitian.minEigenvalue⁻¹ * ‖D‖ := by
  have hmax : 0 < hC.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hC.minEigenvalue_pos hC.isHermitian.minEigenvalue_le_maxEigenvalue
  refine ⟨?_, (frobenius_norm_sandwich_le (CFC.sqrt C⁻¹) D).trans_eq ?_⟩
  · have hRdet : IsUnit (CFC.sqrt C).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hC.isStrictlyPositive.isUnit_cfcSqrt C)
    have hinv : (CFC.sqrt C)⁻¹ = CFC.sqrt C⁻¹ := by rw [Matrix.nonsing_inv_eq_ringInverse,
      ← hC.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
    have hD : CFC.sqrt C * (CFC.sqrt C⁻¹ * D * CFC.sqrt C⁻¹) * CFC.sqrt C = D := by
      rw [← hinv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRdet,
        Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    have hup := frobenius_norm_sandwich_le (CFC.sqrt C) (CFC.sqrt C⁻¹ * D * CFC.sqrt C⁻¹)
    rw [hD, spectralNorm_sqrt_sq hC, Matrix.spectralNorm_eq_l2OpNorm,
      hC.posSemidef.l2_opNorm_eq_maxEigenvalue] at hup
    exact (mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hmax.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hmax.ne', one_mul])
  · rw [spectralNorm_sqrt_sq hC.inv, Matrix.spectralNorm_eq_l2OpNorm,
      hC.l2_opNorm_inv_eq_inv_minEigenvalue]

/-! ### 4. Quantitative Two-Sided Jensen Gap Bounds -/

private lemma continuousOn_weight_sandwich {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (fun s : ℝ ↦ ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
      CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) (Icc 0 1) :=
  ContinuousOn.congr (fun _ hs ↦ by
    have hi := TauCeti.continuousAt_inv_segment
      continuousAt_const continuousAt_const continuousAt_id hA hB hs
    exact (continuous_id.matrix_trace.continuousAt.comp
      (((hi.mul continuousAt_const).mul hi).mul continuousAt_const)).continuousWithinAt)
    fun s hs ↦ frobenius_norm_sq_sqrt_sandwich (hA.one_sub_smul_add_smul hB hs)
      (hB.isHermitian.sub hA.isHermitian)

/-- Exact second-derivative integral representation of `jensenGapLogDet` on `[0, 1]`. -/
theorem jensenGapLogDet_eq_integral {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    jensenGapLogDet A B t =
      (1 - t) * (∫ s in (0 : ℝ)..t, s * ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
          CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) +
        t * (∫ s in t..1, (1 - s) * ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
          CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) := by
  let g : ℝ → ℝ := fun s ↦ Real.log ((1 - s) • A + s • B).det
  let h : ℝ → ℝ := fun s ↦
    ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) * CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2
  have hg_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (deriv g s) s := fun s hs ↦
    (Matrix.hasDerivAt_log_det_segment_at
      (hA.one_sub_smul_add_smul hB hs)).differentiableAt.hasDerivAt
  have hgp_d : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (deriv g) (-h s) s := fun s hs ↦
    hasDerivAt_deriv_log_det_segment hA hB hs
  have hh := continuousOn_weight_sandwich hA hB
  have hL : uIcc 0 t ⊆ Icc 0 1 := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hR : uIcc t 1 ⊆ Icc 0 1 := by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
  have hftc_L : ∫ s in (0 : ℝ)..t, s * h s = g t - g 0 - t * deriv g t := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u : ℝ ↦ u * deriv g u - g u) (s * (-h s)) s :=
      fun s hs ↦ (((hasDerivAt_id s).mul (hgp_d s (hL hs))).sub (hg_d s (hL hs))).congr_deriv
        (by simp)
    rw [show ∫ s in (0 : ℝ)..t, s * h s = -(∫ s in (0 : ℝ)..t, s * (-h s)) by
      rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuousOn_id.mul hh.neg).mono hL).intervalIntegrable]; simp; ring
  have hftc_R : ∫ s in t..1, (1 - s) * h s = g t + (1 - t) * deriv g t - g 1 := by
    have hd : ∀ s ∈ uIcc t 1,
        HasDerivAt (fun u : ℝ ↦ (1 - u) * deriv g u + g u) ((1 - s) * (-h s)) s := fun s hs ↦
      ((((hasDerivAt_id s).const_sub 1).mul (hgp_d s (hR hs))).add
        (hg_d s (hR hs))).congr_deriv (by simp only [id_eq]; ring)
    rw [show ∫ s in t..1, (1 - s) * h s = -(∫ s in t..1, (1 - s) * (-h s)) by
      rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuousOn_const.sub continuousOn_id).mul hh.neg).mono hR).intervalIntegrable]
    simp; ring
  change g t - ((1 - t) * Real.log A.det + t * Real.log B.det) = _
  rw [hftc_L, hftc_R, show g 0 = Real.log A.det by simp [g],
    show g 1 = Real.log B.det by simp [g]]; ring

private lemma eigenvalue_bounds_of_quad_bounds {q : ℕ} [NeZero q]
    {C : Matrix (Fin q) (Fin q) ℝ} (hC : C.PosDef) {μMin μMax : ℝ}
    (hlo : ∀ z : Fin q → ℝ, μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ C *ᵥ z)
    (hup : ∀ z : Fin q → ℝ, z ⬝ᵥ C *ᵥ z ≤ μMax * (z ⬝ᵥ z)) :
    μMin ≤ hC.isHermitian.minEigenvalue ∧ hC.isHermitian.maxEigenvalue ≤ μMax := by
  have hunit : ∀ i : Fin q, (hC.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
      (hC.isHermitian.eigenvectorBasis i).ofLp = 1 := fun i ↦ by
    have h := congrArg (· ^ 2) (hC.isHermitian.eigenvectorBasis.orthonormal.1 i)
    rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
    simp_rw [dotProduct, ← sq]; simpa [RCLike.inner_apply, conj_trivial] using h
  have hval : ∀ i : Fin q, hC.isHermitian.eigenvalues i = (hC.isHermitian.eigenvectorBasis i).ofLp
      ⬝ᵥ C *ᵥ (hC.isHermitian.eigenvectorBasis i).ofLp :=
    fun i ↦ by simpa [RCLike.re_to_real, star_trivial] using hC.isHermitian.eigenvalues_eq i
  obtain ⟨i0, hi0⟩ := hC.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨i1, hi1⟩ := hC.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact ⟨by simpa [hunit i0, ← hval i0, hi0] using hlo (hC.isHermitian.eigenvectorBasis i0).ofLp,
    by simpa [hunit i1, ← hval i1, hi1] using hup (hC.isHermitian.eigenvectorBasis i1).ofLp⟩

private lemma quad_bounds_of_eigenvalue_bounds {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef) {μMin μMax : ℝ}
    (hAmin : μMin ≤ hA.isHermitian.minEigenvalue) (hBmin : μMin ≤ hB.isHermitian.minEigenvalue)
    (hAmax : hA.isHermitian.maxEigenvalue ≤ μMax) (hBmax : hB.isHermitian.maxEigenvalue ≤ μMax) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : Fin q → ℝ,
      μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z ∧
        z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z ≤ μMax * (z ⬝ᵥ z) := fun s hs z ↦ by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le; have hs0 : 0 ≤ s := hs.1.le
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  have hAq : hA.isHermitian.minEigenvalue * (z ⬝ᵥ z) ≤ z ⬝ᵥ A *ᵥ z ∧
      z ⬝ᵥ A *ᵥ z ≤ hA.isHermitian.maxEigenvalue * (z ⬝ᵥ z) := by
    have hray := hA.isHermitian.rayleigh_sandwich_toEuclideanLin (WithLp.toLp 2 z)
    have hi : ⟪WithLp.toLp 2 z, A.toEuclideanLin (WithLp.toLp 2 z)⟫_ℝ = z ⬝ᵥ A *ᵥ z := by
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]
    have hn : ∑ x : Fin q, ‖(WithLp.toLp 2 z) x‖ ^ 2 = z ⬝ᵥ z := by simp [dotProduct, sq]
    rwa [← hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last, ← hA.isHermitian.maxEigenvalue_def,
      EuclideanSpace.norm_sq_eq, hi, hn] at hray
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hA1 := (mul_le_mul_of_nonneg_right hAmin hzz).trans hAq.1
  have hB1 := (mul_le_mul_of_nonneg_right hBmin hzz).trans
    (hB.isHermitian.minEigenvalue_mul_dotProduct_le z)
  have hA2 := hAq.2.trans (mul_le_mul_of_nonneg_right hAmax hzz)
  have hB2 := (hB.isHermitian.dotProduct_le_maxEigenvalue_mul z).trans
    (mul_le_mul_of_nonneg_right hBmax hzz)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma weighted_integral_const (t c : ℝ) :
    (1 - t) * (∫ s in (0 : ℝ)..t, s * c) + t * (∫ s in t..1, (1 - s) * c) =
      t * (1 - t) / 2 * c := by
  have h1 : ∫ s in (0 : ℝ)..t, s * c = t ^ 2 / 2 * c := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      (((hasDerivAt_pow 2 s).div_const 2).mul_const c).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ s * c).intervalIntegrable 0 t)
  have h2 : ∫ s in t..1, (1 - s) * c = (1 - t) ^ 2 / 2 * c := by
    simpa [sub_neg_eq_add] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      (((((hasDerivAt_id s).const_sub 1).pow 2).div_const 2).mul_const c).neg.congr_deriv
        (by simp only [id_eq]; ring))
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * c).intervalIntegrable t 1)
  rw [h1, h2]; ring

private lemma intervalIntegrable_weight_sandwich {q : ℕ}
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ ↦ s * ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
        CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) MeasureTheory.volume 0 t ∧
      IntervalIntegrable (fun s : ℝ ↦ (1 - s) * ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
        CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) MeasureTheory.volume t 1 :=
  ⟨((continuousOn_id.mul (continuousOn_weight_sandwich hA hB)).mono
      (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable,
    (((continuousOn_const.sub continuousOn_id).mul (continuousOn_weight_sandwich hA hB)).mono
      (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)).intervalIntegrable⟩

private lemma jensenGapLogDet_ge_const {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hpt : ∀ s ∈ Ioo (0 : ℝ) 1, c ≤ ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
      CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2) : t * (1 - t) / 2 * c ≤ jensenGapLogDet A B t := by
  obtain ⟨hL, hR⟩ := intervalIntegrable_weight_sandwich hA hB ht
  rw [← weighted_integral_const t c, jensenGapLogDet_eq_integral hA hB ht]
  exact add_le_add (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo ht.1
    ((by fun_prop : Continuous fun s : ℝ ↦ s * c).intervalIntegrable 0 t) hL fun s hs ↦
      mul_le_mul_of_nonneg_left (hpt s ⟨hs.1, hs.2.trans_le ht.2⟩) hs.1.le) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo ht.2
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * c).intervalIntegrable t 1) hR fun s hs ↦
        mul_le_mul_of_nonneg_left (hpt s ⟨ht.1.trans_lt hs.1, hs.2⟩) (sub_nonneg.mpr hs.2.le))
      ht.1)

private lemma jensenGapLogDet_le_const {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hpt : ∀ s ∈ Ioo (0 : ℝ) 1, ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
      CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ^ 2 ≤ c) : jensenGapLogDet A B t ≤ t * (1 - t) / 2 * c := by
  obtain ⟨hL, hR⟩ := intervalIntegrable_weight_sandwich hA hB ht
  rw [← weighted_integral_const t c, jensenGapLogDet_eq_integral hA hB ht]
  exact add_le_add (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hL
    ((by fun_prop : Continuous fun s : ℝ ↦ s * c).intervalIntegrable 0 t) fun s hs ↦
      mul_le_mul_of_nonneg_left (hpt s ⟨hs.1, hs.2.trans_le ht.2⟩) hs.1.le) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo ht.2 hR
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * c).intervalIntegrable t 1) fun s hs ↦
        mul_le_mul_of_nonneg_left (hpt s ⟨ht.1.trans_lt hs.1, hs.2⟩) (sub_nonneg.mpr hs.2.le))
      ht.1)

/-- Quantitative lower bound for the Jensen gap of `log det` along `(1 - s) • A + s • B`. -/
theorem jensenGapLogDet_ge {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μMax : ℝ} (hμMax : 0 < μMax) (hup : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : Fin q → ℝ,
      z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z ≤ μMax * (z ⬝ᵥ z)) :
    t * (1 - t) / (2 * μMax ^ 2) * ‖A - B‖ ^ 2 ≤ jensenGapLogDet A B t := by
  by_cases hq : q = 0
  · subst hq; simp [jensenGapLogDet_def, Subsingleton.elim A B]
  have hne : NeZero q := ⟨hq⟩
  have hmain := jensenGapLogDet_ge_const hA hB ht (c := 1 / μMax ^ 2 * ‖A - B‖ ^ 2) fun s hs ↦ by
    have hCs := hA.one_sub_smul_add_smul hB ⟨hs.1.le, hs.2.le⟩
    have hmax := (eigenvalue_bounds_of_quad_bounds hCs (μMin := 0)
      (fun z ↦ by simpa using hCs.posSemidef.dotProduct_mulVec_nonneg z) (hup s hs)).2
    have hnorm : μMax⁻¹ * ‖A - B‖ ≤ ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
        CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ := by
      rw [← norm_sub_rev B A]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ (lt_of_lt_of_le hCs.minEigenvalue_pos
        hCs.isHermitian.minEigenvalue_le_maxEigenvalue) hmax) (norm_nonneg _)).trans
        (frobenius_norm_inv_sqrt_sandwich_bounds hCs (B - A)).1
    convert pow_le_pow_left₀ (by positivity) hnorm 2 using 1; ring
  convert hmain using 1; ring

/-- Quantitative upper bound for the Jensen gap of `log det` along `(1 - s) • A + s • B`. -/
theorem jensenGapLogDet_le {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μMin : ℝ} (hμMin : 0 < μMin) (hlo : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : Fin q → ℝ,
      μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z) :
    jensenGapLogDet A B t ≤ t * (1 - t) / (2 * μMin ^ 2) * ‖A - B‖ ^ 2 := by
  by_cases hq : q = 0
  · subst hq; simp [jensenGapLogDet_def, Subsingleton.elim A B]
  have hne : NeZero q := ⟨hq⟩
  have hmain := jensenGapLogDet_le_const hA hB ht (c := 1 / μMin ^ 2 * ‖A - B‖ ^ 2) fun s hs ↦ by
    have hCs := hA.one_sub_smul_add_smul hB ⟨hs.1.le, hs.2.le⟩
    have hmin := (eigenvalue_bounds_of_quad_bounds hCs (μMax := hCs.isHermitian.maxEigenvalue)
      (hlo s hs) (fun z ↦ hCs.isHermitian.dotProduct_le_maxEigenvalue_mul z)).1
    have hnorm : ‖CFC.sqrt ((1 - s) • A + s • B)⁻¹ * (B - A) *
        CFC.sqrt ((1 - s) • A + s • B)⁻¹‖ ≤ μMin⁻¹ * ‖A - B‖ := by
      rw [← norm_sub_rev B A]
      exact (frobenius_norm_inv_sqrt_sandwich_bounds hCs (B - A)).2.trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hμMin hmin) (norm_nonneg _))
    convert pow_le_pow_left₀ (norm_nonneg _) hnorm 2 using 1; ring
  convert hmain using 1; ring

/-- Two-sided quantitative Jensen gap bounds under uniform quadratic-form bounds. -/
theorem jensenGapLogDet_bounds {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {μMin μMax : ℝ} (hμMin : 0 < μMin) (hμMax : 0 < μMax)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : Fin q → ℝ,
      μMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z ∧
        z ⬝ᵥ ((1 - s) • A + s • B) *ᵥ z ≤ μMax * (z ⬝ᵥ z)) :
    t * (1 - t) / (2 * μMax ^ 2) * ‖A - B‖ ^ 2 ≤ jensenGapLogDet A B t ∧
      jensenGapLogDet A B t ≤ t * (1 - t) / (2 * μMin ^ 2) * ‖A - B‖ ^ 2 :=
  ⟨jensenGapLogDet_ge hA hB ht hμMax (fun s hs z ↦ (hbound s hs z).2),
    jensenGapLogDet_le hA hB ht hμMin (fun s hs z ↦ (hbound s hs z).1)⟩

/-- Lower Jensen gap bound from endpoint maximum-eigenvalue bounds. -/
theorem jensenGapLogDet_ge_of_eigenvalue_bounds {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μMax : ℝ} (hμMax : 0 < μMax)
    (hAmax : hA.isHermitian.maxEigenvalue ≤ μMax) (hBmax : hB.isHermitian.maxEigenvalue ≤ μMax) :
    t * (1 - t) / (2 * μMax ^ 2) * ‖A - B‖ ^ 2 ≤ jensenGapLogDet A B t :=
  jensenGapLogDet_ge hA hB ht hμMax fun s hs z ↦ (quad_bounds_of_eigenvalue_bounds hA hB
    (min_le_left hA.isHermitian.minEigenvalue hB.isHermitian.minEigenvalue)
    (min_le_right hA.isHermitian.minEigenvalue hB.isHermitian.minEigenvalue)
    hAmax hBmax s hs z).2

/-- Upper Jensen gap bound from endpoint minimum-eigenvalue bounds. -/
theorem jensenGapLogDet_le_of_eigenvalue_bounds {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μMin : ℝ} (hμMin : 0 < μMin)
    (hAmin : μMin ≤ hA.isHermitian.minEigenvalue) (hBmin : μMin ≤ hB.isHermitian.minEigenvalue) :
    jensenGapLogDet A B t ≤ t * (1 - t) / (2 * μMin ^ 2) * ‖A - B‖ ^ 2 :=
  jensenGapLogDet_le hA hB ht hμMin fun s hs z ↦ (quad_bounds_of_eigenvalue_bounds hA hB
    hAmin hBmin (le_max_left hA.isHermitian.maxEigenvalue hB.isHermitian.maxEigenvalue)
    (le_max_right hA.isHermitian.maxEigenvalue hB.isHermitian.maxEigenvalue) s hs z).1

/-- Two-sided Jensen gap bounds from endpoint Hermitian eigenvalue bounds. -/
theorem jensenGapLogDet_bounds_of_eigenvalue_bounds {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hAmin : μMin ≤ hA.isHermitian.minEigenvalue) (hBmin : μMin ≤ hB.isHermitian.minEigenvalue)
    (hAmax : hA.isHermitian.maxEigenvalue ≤ μMax) (hBmax : hB.isHermitian.maxEigenvalue ≤ μMax) :
    t * (1 - t) / (2 * μMax ^ 2) * ‖A - B‖ ^ 2 ≤ jensenGapLogDet A B t ∧
      jensenGapLogDet A B t ≤ t * (1 - t) / (2 * μMin ^ 2) * ‖A - B‖ ^ 2 :=
  jensenGapLogDet_bounds hA hB ht hμMin (lt_of_lt_of_le (lt_of_lt_of_le hμMin
    (hAmin.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue)) hAmax)
    (quad_bounds_of_eigenvalue_bounds hA hB hAmin hBmin hAmax hBmax)

/-! ### 5. Lipschitz Continuity of `log det` -/

/-- Quantitative Lipschitz estimate for `log det` in the Frobenius norm. -/
theorem abs_log_det_sub_le_frobenius {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹ ≤ K) :
    |Real.log A.det - Real.log B.det| ≤ Real.sqrt q * K * ‖A - B‖ := by
  have hsub := Matrix.log_det_sub_eq_integral_trace_of_posDef hA hB
  simp_rw [show ∀ t : ℝ, A + t • (B - A) = (1 - t) • A + t • B from fun t ↦ by module] at hsub
  rw [abs_sub_comm, hsub]
  have hcont : ContinuousOn (fun t : ℝ ↦ (((1 - t) • A + t • B)⁻¹ * (B - A)).trace) (Icc 0 1) :=
    fun _ ht ↦ (continuous_id.matrix_trace.continuousAt.comp
      ((TauCeti.continuousAt_inv_segment continuousAt_const continuousAt_const continuousAt_id
        hA hB ht).mul continuousAt_const)).continuousWithinAt
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
    (intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const (g := fun _ ↦ Real.sqrt q * K * ‖A - B‖) fun t ht ↦ ?_).trans_eq
      (by simp)
  have hfrob : ‖((1 - t) • A + t • B)⁻¹‖ ≤ Real.sqrt q *
      Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹ := by
    simpa only [Fintype.card_fin, Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm ((1 - t) • A + t • B)⁻¹
  calc |(((1 - t) • A + t • B)⁻¹ * (B - A)).trace| = |⟪((1 - t) • A + t • B)⁻¹, B - A⟫_ℝ| := by
        rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
          (hA.one_sub_smul_add_smul hB ht).inv.isHermitian.eq]
    _ ≤ ‖((1 - t) • A + t • B)⁻¹‖ * ‖B - A‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt q * K * ‖A - B‖ := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hfrob.trans
          (mul_le_mul_of_nonneg_left (hK t ht) (Real.sqrt_nonneg _))) (norm_nonneg _)

/-- Quantitative Lipschitz estimate for `log det` in the spectral norm. -/
theorem abs_log_det_sub_le_spectralNorm {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹ ≤ K) :
    |Real.log A.det - Real.log B.det| ≤ (q : ℝ) * K * Matrix.spectralNorm (A - B) := by
  have hK0 : 0 ≤ K :=
    (Matrix.spectralNorm_nonneg _).trans (by simpa using hK 0 ⟨le_refl 0, zero_le_one⟩)
  have hfrob : ‖A - B‖ ≤ Real.sqrt q * Matrix.spectralNorm (A - B) := by
    simpa only [Fintype.card_fin, Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (A - B)
  exact ((abs_log_det_sub_le_frobenius hA hB hK).trans (mul_le_mul_of_nonneg_left hfrob
    (mul_nonneg (Real.sqrt_nonneg _) hK0))).trans_eq (by rw [← mul_assoc, mul_assoc (Real.sqrt q) K,
      mul_comm K (Real.sqrt q), ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg q)])

/-- Upper boundedness of `t ↦ Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹` on `[0, 1]`. -/
theorem bddAbove_spectralNorm_inv_segment {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    BddAbove ((fun t : ℝ ↦ Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹) '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn <| (by
    simp_rw [Matrix.spectralNorm_def]
    exact (Matrix.continuous_toEuclideanCLM (ι := Fin q) (𝕜 := ℝ)).norm :
    Continuous (fun M : Matrix (Fin q) (Fin q) ℝ ↦ Matrix.spectralNorm M)).comp_continuousOn
    fun _ ht ↦ (TauCeti.continuousAt_inv_segment continuousAt_const continuousAt_const
      continuousAt_id hA hB ht).continuousWithinAt).bddAbove

/-- `sSup` form of `abs_log_det_sub_le_frobenius`. -/
theorem abs_log_det_sub_le_frobenius_sSup {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : |Real.log A.det - Real.log B.det| ≤ Real.sqrt q *
      sSup ((fun t : ℝ ↦ Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹) '' Icc 0 1) * ‖A - B‖ :=
  abs_log_det_sub_le_frobenius hA hB fun t ht ↦ le_csSup (bddAbove_spectralNorm_inv_segment hA hB)
    ⟨t, ht, rfl⟩

/-- `sSup` form of `abs_log_det_sub_le_spectralNorm`. -/
theorem abs_log_det_sub_le_spectralNorm_sSup {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : |Real.log A.det - Real.log B.det| ≤ (q : ℝ) *
      sSup ((fun t : ℝ ↦ Matrix.spectralNorm ((1 - t) • A + t • B)⁻¹) '' Icc 0 1) *
      Matrix.spectralNorm (A - B) :=
  abs_log_det_sub_le_spectralNorm hA hB fun t ht ↦
    le_csSup (bddAbove_spectralNorm_inv_segment hA hB) ⟨t, ht, rfl⟩

/-! ### 6. Gaussian Profile Log-Likelihood -/

/-- Gaussian block-model log-likelihood of `y : Fin n → Fin q → ℝ` at split `t`. -/
def gaussianBreakLogLik {q n : ℕ} (y : Fin n → Fin q → ℝ) (t : ℕ)
    (sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ s : Fin n, ((q : ℝ) * Real.log (2 * Real.pi) +
    Real.log (if (s : ℕ) < t then sigmaLe else sigmaGt).det +
    (y s) ⬝ᵥ (if (s : ℕ) < t then sigmaLe else sigmaGt)⁻¹ *ᵥ (y s))

theorem gaussianBreakLogLik_def {q n : ℕ} (y : Fin n → Fin q → ℝ) (t : ℕ)
    (sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ) : gaussianBreakLogLik y t sigmaLe sigmaGt =
      -(1 / 2 : ℝ) * ∑ s : Fin n, ((q : ℝ) * Real.log (2 * Real.pi) +
        Real.log (if (s : ℕ) < t then sigmaLe else sigmaGt).det +
        (y s) ⬝ᵥ (if (s : ℕ) < t then sigmaLe else sigmaGt)⁻¹ *ᵥ (y s)) := by rfl

@[simp, grind =] theorem gaussianBreakLogLik_zero_len {q : ℕ} (y : Fin 0 → Fin q → ℝ) (t : ℕ)
    (sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ) :
    gaussianBreakLogLik y t sigmaLe sigmaGt = 0 := by simp [gaussianBreakLogLik_def]

@[simp, grind =] theorem gaussianBreakLogLik_zero_dim {n : ℕ} (y : Fin n → Fin 0 → ℝ) (t : ℕ)
    (sigmaLe sigmaGt : Matrix (Fin 0) (Fin 0) ℝ) :
    gaussianBreakLogLik y t sigmaLe sigmaGt = 0 := by simp [gaussianBreakLogLik_def]

private lemma card_subtype_lt {n t : ℕ} (ht : t ≤ n) :
    Fintype.card {s : Fin n // (s : ℕ) < t} = t := (Fintype.card_congr (⟨fun s ↦ ⟨s.1.1, s.2⟩,
  fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 ht⟩, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    {s : Fin n // (s : ℕ) < t} ≃ Fin t)).trans (Fintype.card_fin t)

private lemma card_subtype_ge {n t : ℕ} (ht : t ≤ n) :
    Fintype.card {s : Fin n // t ≤ (s : ℕ)} = n - t :=
  (Fintype.card_congr (⟨fun s ↦ ⟨s.1.1 - t, by have := s.1.2; have := s.2; omega⟩,
    fun k ↦ ⟨⟨t + k.1, by have := k.2; omega⟩, Nat.le_add_right t k.1⟩,
    fun s ↦ Subtype.ext (Fin.ext (by simp; have := s.2; omega)), fun k ↦ Fin.ext (by simp)⟩ :
      {s : Fin n // t ≤ (s : ℕ)} ≃ Fin (n - t))).trans (Fintype.card_fin (n - t))

private lemma sum_dotProduct_eq_card_mul_trace {q : ℕ} {κ : Type*} [Fintype κ]
    (v : κ → Fin q → ℝ) (M : Matrix (Fin q) (Fin q) ℝ) :
    ∑ i : κ, v i ⬝ᵥ M *ᵥ v i = (Fintype.card κ : ℝ) * (M * TauCeti.sampleSecondMoment v).trace := by
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  have hsm : (Fintype.card κ : ℝ) • TauCeti.sampleSecondMoment v =
      ∑ i : κ, Matrix.vecMulVec (v i) (v i) := by
    rw [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]; rfl
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hsm, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma gaussianBreakLogLik_eq_block_trace {q n : ℕ} (y : Fin n → Fin q → ℝ)
    {t : ℕ} (ht : t ≤ n) (sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ) :
    let sLe := TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)
    let sGt := TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)
    gaussianBreakLogLik y t sigmaLe sigmaGt = -(1 / 2 : ℝ) *
      ((n : ℝ) * (q : ℝ) * Real.log (2 * Real.pi) + (t : ℝ) * (Real.log sigmaLe.det +
        (sigmaLe⁻¹ * sLe).trace) + ((n - t : ℕ) : ℝ) * (Real.log sigmaGt.det +
        (sigmaGt⁻¹ * sGt).trace)) := by
  classical
  dsimp only; rw [gaussianBreakLogLik_def]
  let f : Fin n → ℝ := fun s ↦ Real.log (if (s : ℕ) < t then sigmaLe else sigmaGt).det +
    (y s) ⬝ᵥ (if (s : ℕ) < t then sigmaLe else sigmaGt)⁻¹ *ᵥ (y s)
  have hsplit : ∑ s : Fin n, f s =
      (∑ s : {s : Fin n // (s : ℕ) < t}, (Real.log sigmaLe.det + y s.1 ⬝ᵥ sigmaLe⁻¹ *ᵥ y s.1)) +
        (∑ s : {s : Fin n // t ≤ (s : ℕ)},
          (Real.log sigmaGt.det + y s.1 ⬝ᵥ sigmaGt⁻¹ *ᵥ y s.1)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun s : Fin n ↦ (s : ℕ) < t) f]; congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by simp [f, s.2]
    · exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Nat.not_lt) _ _ fun s ↦ by
        simp [f, Nat.not_lt.mpr (Nat.not_lt.mp s.2)]
  simp_rw [add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ∑ s : Fin n, (Real.log (if (s : ℕ) < t then sigmaLe else sigmaGt).det +
      y s ⬝ᵥ (if (s : ℕ) < t then sigmaLe else sigmaGt)⁻¹ *ᵥ y s) = ∑ s : Fin n, f s from rfl,
    hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    sum_dotProduct_eq_card_mul_trace, sum_dotProduct_eq_card_mul_trace,
    card_subtype_lt ht, card_subtype_ge ht]; ring

private lemma log_det_add_trace_inv_mul_ge {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det + (B⁻¹ * B).trace ≤ Real.log A.det + (A⁻¹ * B).trace := by
  have h := Matrix.log_det_le_add_trace_mul_sub hA hB
  rw [Matrix.trace_inv_mul_sub_self hA.det_pos.ne', Fintype.card_fin] at h
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.trace_one,
    Fintype.card_fin]; linarith

private lemma log_det_add_trace_inv_mul_lt {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hne : A ≠ B) :
    Real.log B.det + (B⁻¹ * B).trace < Real.log A.det + (A⁻¹ * B).trace := by
  have h := Matrix.log_det_lt_add_trace_mul_sub hA hB hne
  rw [Matrix.trace_inv_mul_sub_self hA.det_pos.ne', Fintype.card_fin] at h
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.trace_one,
    Fintype.card_fin]; linarith

/-- The block sample second moments maximize `gaussianBreakLogLik y t` among positive-definite
covariances. -/
theorem gaussianBreakLogLik_le {q n : ℕ} (y : Fin n → Fin q → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hHatLe : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)).PosDef)
    (hHatGt : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)).PosDef)
    {sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ} (hLe : sigmaLe.PosDef) (hGt : sigmaGt.PosDef) :
    gaussianBreakLogLik y t sigmaLe sigmaGt ≤ gaussianBreakLogLik y t
      (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1))
      (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)) := by
  have h1 := log_det_add_trace_inv_mul_ge hLe hHatLe
  have h2 := log_det_add_trace_inv_mul_ge hGt hHatGt
  rw [gaussianBreakLogLik_eq_block_trace y htn.le sigmaLe sigmaGt,
    gaussianBreakLogLik_eq_block_trace y htn.le _ _]
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hnt_nonneg : (0 : ℝ) ≤ (n - t : ℕ) := Nat.cast_nonneg _; nlinarith

/-- Strict maximality of the block sample second moments for `gaussianBreakLogLik y t`. -/
theorem gaussianBreakLogLik_lt {q n : ℕ} (y : Fin n → Fin q → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hHatLe : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)).PosDef)
    (hHatGt : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)).PosDef)
    {sigmaLe sigmaGt : Matrix (Fin q) (Fin q) ℝ} (hLe : sigmaLe.PosDef) (hGt : sigmaGt.PosDef)
    (hne : (sigmaLe, sigmaGt) ≠
      (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1),
       TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1))) :
    gaussianBreakLogLik y t sigmaLe sigmaGt < gaussianBreakLogLik y t
      (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1))
      (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)) := by
  let sLe := TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)
  let sGt := TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hnt_pos : (0 : ℝ) < (n - t : ℕ) := by exact_mod_cast (by omega : 0 < n - t)
  have hle1 := log_det_add_trace_inv_mul_ge hLe hHatLe
  have hle2 := log_det_add_trace_inv_mul_ge hGt hHatGt
  rw [gaussianBreakLogLik_eq_block_trace y htn.le sigmaLe sigmaGt,
    gaussianBreakLogLik_eq_block_trace y htn.le sLe sGt]
  rcases not_and_or.mp (fun h : sigmaLe = sLe ∧ sigmaGt = sGt ↦ hne (Prod.ext h.1 h.2)) with hL | hR
  · have := log_det_add_trace_inv_mul_lt hLe hHatLe hL; nlinarith
  · have := log_det_add_trace_inv_mul_lt hGt hHatGt hR; nlinarith

/-- Exact value of the Gaussian block log-likelihood at the block sample second moments. -/
theorem gaussianBreakLogLik_at_sampleSecondMoments {q n : ℕ} (y : Fin n → Fin q → ℝ)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hHatLe : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)).PosDef)
    (hHatGt : (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)).PosDef) :
    gaussianBreakLogLik y t
        (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1))
        (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)) =
      -(n / 2 : ℝ) * ((t / n : ℝ) * Real.log
            (TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y s.1)).det +
          (1 - t / n : ℝ) * Real.log
            (TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y s.1)).det) -
        (n * q / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  rw [gaussianBreakLogLik_eq_block_trace y htn.le _ _, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hHatLe.det_pos.ne'), Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hHatGt.det_pos.ne'), Matrix.trace_one, Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le ht1 htn.le).ne'
  rw [Nat.cast_sub htn.le]; field_simp [hn0]; ring

private lemma sampleSecondMoment_congr_equiv {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (e : α ≃ β) {f : α → Fin q → ℝ} {g : β → Fin q → ℝ} (hfg : ∀ a, f a = g (e a)) :
    TauCeti.sampleSecondMoment f = TauCeti.sampleSecondMoment g := by
  simp only [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum, star_trivial,
    Fintype.card_congr e]
  exact congrArg _ (Fintype.sum_equiv e _ _ fun a ↦ by simp [hfg a])

/-- Profile Gaussian log-likelihood identity linking `gaussianBreakLogLik` directly to the
unregularized QML objective `qmlObj y 0 n (t / n)` at every grid index `1 ≤ t < n`. -/
theorem gaussianBreakLogLik_max_eq_qmlObj {q : ℕ} (y : ∀ m : ℕ, Fin m → Fin q → ℝ)
    {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hHatLe : (empSecondMoment y n 0 ((t : ℝ) / n)).PosDef)
    (hHatGt : (empSecondMoment y n ((t : ℝ) / n) 1).PosDef) :
    gaussianBreakLogLik (y n) t
        (empSecondMoment y n 0 ((t : ℝ) / n)) (empSecondMoment y n ((t : ℝ) / n) 1) =
      -(n / 2 : ℝ) * qmlObj y 0 n ((t : ℝ) / n) -
        (n * q / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le ht1 htn.le).ne'
  have hfl : Nat.floor ((t : ℝ) / n * n) = t := by
    rw [div_mul_cancel₀ _ hn0, Nat.floor_natCast]
  have hLe_eq : empSecondMoment y n 0 ((t : ℝ) / n) =
      TauCeti.sampleSecondMoment (fun s : {s : Fin n // (s : ℕ) < t} ↦ y n s.1) := by
    rw [empSecondMoment_def]
    refine sampleSecondMoment_congr_equiv
      { toFun := fun s ↦ ⟨s.1, by
          have := (mem_macroBlock_iff n 0 ((t : ℝ) / n) s.1).mp s.2; simpa [hfl] using this.2⟩
        invFun := fun s ↦ ⟨s.1, (mem_macroBlock_iff n 0 ((t : ℝ) / n) s.1).mpr
          ⟨by simp, by simpa [hfl] using s.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } (fun _ ↦ rfl)
  have hGt_eq : empSecondMoment y n ((t : ℝ) / n) 1 =
      TauCeti.sampleSecondMoment (fun s : {s : Fin n // t ≤ (s : ℕ)} ↦ y n s.1) := by
    rw [empSecondMoment_def]
    refine sampleSecondMoment_congr_equiv
      { toFun := fun s ↦ ⟨s.1, by
          have := (mem_macroBlock_iff n ((t : ℝ) / n) 1 s.1).mp s.2; simpa [hfl] using this.1⟩
        invFun := fun s ↦ ⟨s.1, (mem_macroBlock_iff n ((t : ℝ) / n) 1 s.1).mpr
          ⟨by simpa [hfl] using s.2, by simp⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl } (fun _ ↦ rfl)
  rw [hLe_eq, hGt_eq, gaussianBreakLogLik_at_sampleSecondMoments (y n) ht1 htn
    (hLe_eq ▸ hHatLe) (hGt_eq ▸ hHatGt), qmlObj_def, zero_smul, add_zero, add_zero, hLe_eq, hGt_eq]

end Papers.arxiv_2609_12271
