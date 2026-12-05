module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.ZoneTransition

/-!
# Primal `8 × 8` Modal Eigenfunction System

Formalization of the primal `8 × 8` homogeneous boundary-condition system `M(λ) C = 0`
characterizing modal eigenfunction coefficients `(C_{1,1}, C_{1,2}, ..., C_{4,2})` when the zone
spatial eigenvalues are simple, together with equivalence to operator eigenvalues and to
`charDelta v R P λ = 0` (`arXiv:2605.15973`, Appendix A.2).

## Main declarations

* `primalModalMatrix`, `modalZoneCoeff1`, `modalZoneCoeff2`, `modalCandidate`.
* `mem_tmbDomainComplex_modalCandidate_iff`, `tmbOperatorComplex_modalCandidate`,
  `modalCandidate_eq_zero_iff`.
* `hasEigenvalue_iff_exists_primalModalMatrix_mulVec_eq_zero`,
  `det_primalModalMatrix_eq_zero_iff_charDelta_eq_zero`.

## Source correspondence

* Appendix A.2 (primal system), `\eqref{eq:sistCij}`: `primalModalMatrix`, `modalCandidate`,
  `mem_tmbDomainComplex_modalCandidate_iff`,
  `hasEigenvalue_iff_exists_primalModalMatrix_mulVec_eq_zero`,
  `det_primalModalMatrix_eq_zero_iff_charDelta_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator Topology

private lemma zoneEigenvector1_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector1 v R P i lam 0 = zonePhi1 v R P i lam := rfl

private lemma zoneEigenvector1_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector1 v R P i lam 1 = ((R * P : ℝ) : ℂ) := rfl

private lemma zoneEigenvector2_zero (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector2 v R P i lam 0 = zonePhi2 v R P i lam := rfl

private lemma zoneEigenvector2_one (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) (lam : ℂ) :
    zoneEigenvector2 v R P i lam 1 = ((R * P : ℝ) : ℂ) := rfl

/-! ### 4. Primal `8 × 8` Modal Eigenfunction System `M(λ) C = 0` -/

/-- The `8 × 8` homogeneous boundary-condition matrix `M(λ)` governing the eight modal constants
`(C_{1,1}, C_{1,2}, C_{2,1}, C_{2,2}, C_{3,1}, C_{3,2}, C_{4,1}, C_{4,2})` of a primal
eigenfunction. -/
noncomputable def primalModalMatrix (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  let ν1 := fun i : Fin 4 ↦ zoneEigenvalue1 v R P i lam
  let ν2 := fun i : Fin 4 ↦ zoneEigenvalue2 v R P i lam
  let φ1 := fun i : Fin 4 ↦ zonePhi1 v R P i lam
  let φ2 := fun i : Fin 4 ↦ zonePhi2 v R P i lam
  Matrix.of
    ![![Complex.exp (-ν1 0), Complex.exp (-ν2 0), -Complex.exp (-ν1 1), -Complex.exp (-ν2 1),
        0, 0, 0, 0],
      ![0, 0, 1, 1, -1, -1, 0, 0],
      ![0, 0, 0, 0, Complex.exp (ν1 2), Complex.exp (ν2 2), -Complex.exp (ν1 3),
        -Complex.exp (ν2 3)],
      ![-Complex.exp (-2 * ν1 0), -Complex.exp (-2 * ν2 0), 0, 0, 0, 0,
        Complex.exp (2 * ν1 3), Complex.exp (2 * ν2 3)],
      ![φ1 0 * Complex.exp (-ν1 0), φ2 0 * Complex.exp (-ν2 0),
        -φ1 1 * Complex.exp (-ν1 1), -φ2 1 * Complex.exp (-ν2 1), 0, 0, 0, 0],
      ![0, 0, 0, 0, φ1 2 * Complex.exp (ν1 2), φ2 2 * Complex.exp (ν2 2),
        -φ1 3 * Complex.exp (ν1 3), -φ2 3 * Complex.exp (ν2 3)],
      ![(v 0 : ℂ) * φ1 0 * Complex.exp (-2 * ν1 0),
        (v 0 : ℂ) * φ2 0 * Complex.exp (-2 * ν2 0), 0, 0, 0, 0,
        -(v 3 : ℂ) * φ1 3 * Complex.exp (2 * ν1 3),
        -(v 3 : ℂ) * φ2 3 * Complex.exp (2 * ν2 3)],
      ![0, 0, (v 1 : ℂ) * φ1 1, (v 1 : ℂ) * φ2 1,
        -(v 2 : ℂ) * φ1 2, -(v 2 : ℂ) * φ2 2, 0, 0] ]

/-- First modal coefficient `C_{i,1}` on zone `i` extracted from `coeff : Fin 8 → ℂ`. -/
def modalZoneCoeff1 (coeff : Fin 8 → ℂ) : Fin 4 → ℂ
  | 0 => coeff 0
  | 1 => coeff 2
  | 2 => coeff 4
  | 3 => coeff 6

/-- Second modal coefficient `C_{i,2}` on zone `i` extracted from `coeff : Fin 8 → ℂ`. -/
def modalZoneCoeff2 (coeff : Fin 8 → ℂ) : Fin 4 → ℂ
  | 0 => coeff 1
  | 1 => coeff 3
  | 2 => coeff 5
  | 3 => coeff 7

/-- Every component of `zoneModalSolution` belongs to `TauCeti.IsInH1Interval (zoneLeft i)
(zoneRight i)` for arbitrary parameters. -/
theorem zoneModalSolution_isInH1_all (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4)
    (lam c1 c2 : ℂ) (r : Fin 2) :
    TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i)
      (fun x ↦ zoneModalSolution v R P i lam c1 c2 x r) := by
  let ν1 := zoneEigenvalue1 v R P i lam
  let ν2 := zoneEigenvalue2 v R P i lam
  let e1 := zoneEigenvector1 v R P i lam r
  let e2 := zoneEigenvector2 v R P i lam r
  let f' : ℝ → ℂ := fun x ↦
    c1 * (Complex.exp (ν1 * (x : ℂ)) * ν1) * e1 +
      c2 * (Complex.exp (ν2 * (x : ℂ)) * ν2) * e2
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ zoneModalSolution v R P i lam c1 c2 t r) (f' x) x :=
    fun x ↦ by
      have hofR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)
      have hd1 : HasDerivAt (fun t : ℝ ↦ c1 * Complex.exp (ν1 * (t : ℂ)) * e1)
          (c1 * (Complex.exp (ν1 * (x : ℂ)) * ν1) * e1) x := by
        simpa using ((hofR.const_mul ν1).cexp.const_mul c1).mul_const e1
      have hd2 : HasDerivAt (fun t : ℝ ↦ c2 * Complex.exp (ν2 * (t : ℂ)) * e2)
          (c2 * (Complex.exp (ν2 * (x : ℂ)) * ν2) * e2) x := by
        simpa using ((hofR.const_mul ν2).cexp.const_mul c2).mul_const e2
      exact (hd1.add hd2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by dsimp; rw [zoneModalSolution_def]; rfl)
  have hfc : Continuous (fun t ↦ zoneModalSolution v R P i lam c1 c2 t r) :=
    Differentiable.continuous fun x : ℝ ↦ (hd x).differentiableAt
  have hf'c : Continuous f' :=
    (((continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)).mul
      continuous_const).add
    ((continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)).mul
      continuous_const))
  have hlp : MemLp f' 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) := by
    rw [memLp_two_iff_integrable_sq_norm
      (hf'c.continuousOn.mono Set.Ioo_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioo)]
    exact ((hf'c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  exact TauCeti.isInH1Interval_of_hasDerivAt_off_countable (s := ∅)
    hfc.continuousOn Set.countable_empty (fun x _ ↦ hd x) hlp

/-- Candidate state in `TMBComplexSpace` glued from the two-mode solutions
`zoneModalSolution v R P i λ (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i)` across the four
zones. -/
noncomputable def modalCandidate (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) (coeff : Fin 8 → ℂ) :
    TMBComplexSpace :=
  WithLp.toLp 2
    (glueZoneLp ℂ (fun i ↦
      (TauCeti.isInL2Interval_iff.mp
        (zoneModalSolution_isInH1_all v R P i lam (modalZoneCoeff1 coeff i)
          (modalZoneCoeff2 coeff i) 0).isInL2Interval).toLp
        (fun x ↦ zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i)
          (modalZoneCoeff2 coeff i) x 0)),
     glueZoneLp ℂ (fun i ↦
      (TauCeti.isInL2Interval_iff.mp
        (zoneModalSolution_isInH1_all v R P i lam (modalZoneCoeff1 coeff i)
          (modalZoneCoeff2 coeff i) 1).isInL2Interval).toLp
        (fun x ↦ zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i)
          (modalZoneCoeff2 coeff i) x 1)))

private lemma modalCandidate_c_ae (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) :
    ((modalCandidate v R P lam coeff).fst : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i)
        (modalZoneCoeff2 coeff i) x 0 :=
  (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)

private lemma modalCandidate_q_ae (v : Fin 4 → ℝ) (R P : ℝ) (lam : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) :
    ((modalCandidate v R P lam coeff).snd : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i)
        (modalZoneCoeff2 coeff i) x 1 :=
  (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)

private lemma lp_ext_zones {g₁ g₂ : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))}
    (hg : ∀ i : Fin 4, (g₁ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      (g₂ : ℝ → ℂ)) : g₁ = g₂ := by
  apply Lp.ext
  have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
      x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g₁ : ℝ → ℂ) x = (g₂ : ℝ → ℂ) x := fun i ↦ by
    have hi := hg i
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hi
    exact ae_restrict_of_ae hi
  filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
  exact hx i hi

/-- The glued two-mode state `modalCandidate v R P λ coeff` belongs to `tmbDomainComplex v` if and
only if its eight modal coefficients satisfy `primalModalMatrix v R P λ *ᵥ coeff = 0`. -/
theorem mem_tmbDomainComplex_modalCandidate_iff (v : Fin 4 → ℝ) {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P) (lam : ℂ) (coeff : Fin 8 → ℂ) :
    modalCandidate v R P lam coeff ∈ tmbDomainComplex v ↔
      primalModalMatrix v R P lam *ᵥ coeff = 0 := by
  let wc : Fin 4 → ℝ → ℂ := fun i x ↦
    zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 0
  let wq : Fin 4 → ℝ → ℂ := fun i x ↦
    zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 1
  have hwc : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wc i) :=
    fun i ↦ zoneModalSolution_isInH1_all v R P i lam _ _ 0
  have hwq : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wq i) :=
    fun i ↦ zoneModalSolution_isInH1_all v R P i lam _ _ 1
  have hc_mem : (modalCandidate v R P lam coeff).fst ∈ piecewiseH1SubmoduleComplex :=
    fun i ↦ ⟨wc i, hwc i, modalCandidate_c_ae v R P lam coeff i⟩
  have hq_mem : (modalCandidate v R P lam coeff).snd ∈ piecewiseH1SubmoduleComplex :=
    fun i ↦ ⟨wq i, hwq i, modalCandidate_q_ae v R P lam coeff i⟩
  have htrcL : ∀ i, traceLeftComplex ⟨(modalCandidate v R P lam coeff).fst, hc_mem⟩ i =
      wc i (zoneLeft i) := fun i ↦
    traceLeftComplex_eq_of_isInH1 _ i (hwc i) (modalCandidate_c_ae v R P lam coeff i)
  have htrcR : ∀ i, traceRightComplex ⟨(modalCandidate v R P lam coeff).fst, hc_mem⟩ i =
      wc i (zoneRight i) := fun i ↦
    traceRightComplex_eq_of_isInH1 _ i (hwc i) (modalCandidate_c_ae v R P lam coeff i)
  have htrqL : ∀ i, traceLeftComplex ⟨(modalCandidate v R P lam coeff).snd, hq_mem⟩ i =
      wq i (zoneLeft i) := fun i ↦
    traceLeftComplex_eq_of_isInH1 _ i (hwq i) (modalCandidate_q_ae v R P lam coeff i)
  have htrqR : ∀ i, traceRightComplex ⟨(modalCandidate v R P lam coeff).snd, hq_mem⟩ i =
      wq i (zoneRight i) := fun i ↦
    traceRightComplex_eq_of_isInH1 _ i (hwq i) (modalCandidate_q_ae v R P lam coeff i)
  let rp : ℂ := ((R * P : ℝ) : ℂ)
  have hrp : rp ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  let Mv := primalModalMatrix v R P lam *ᵥ coeff
  have hrow0 : (wq 0 (-1) = wq 1 (-1)) ↔ Mv 0 = 0 := by
    simp only [wq, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_one,
      zoneEigenvector2_one, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one]
    have h : coeff 0 * Complex.exp (zoneEigenvalue1 v R P 0 lam * -1) * rp +
          coeff 1 * Complex.exp (zoneEigenvalue2 v R P 0 lam * -1) * rp -
        (coeff 2 * Complex.exp (zoneEigenvalue1 v R P 1 lam * -1) * rp +
          coeff 3 * Complex.exp (zoneEigenvalue2 v R P 1 lam * -1) * rp) =
        rp * (Complex.exp (-zoneEigenvalue1 v R P 0 lam) * coeff 0 +
          Complex.exp (-zoneEigenvalue2 v R P 0 lam) * coeff 1 +
          -Complex.exp (-zoneEigenvalue1 v R P 1 lam) * coeff 2 +
          -Complex.exp (-zoneEigenvalue2 v R P 1 lam) * coeff 3 +
          0 * coeff 4 + 0 * coeff 5 + 0 * coeff 6 + 0 * coeff 7) := by
      simp only [mul_neg, mul_one]; ring
    rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hrp]
  have hrow1 : (wq 1 0 = wq 2 0) ↔ Mv 1 = 0 := by
    simp only [wq, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_one,
      zoneEigenvector2_one, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have h : coeff 2 * rp + coeff 3 * rp - (coeff 4 * rp + coeff 5 * rp) =
        rp * (0 * coeff 0 + 0 * coeff 1 + 1 * coeff 2 + 1 * coeff 3 +
          -1 * coeff 4 + -1 * coeff 5 + 0 * coeff 6 + 0 * coeff 7) := by ring
    rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hrp]
  have hrow2 : (wq 2 1 = wq 3 1) ↔ Mv 2 = 0 := by
    simp only [wq, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_one,
      zoneEigenvector2_one, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_one, mul_one]
    have h : coeff 4 * Complex.exp (zoneEigenvalue1 v R P 2 lam) * rp +
          coeff 5 * Complex.exp (zoneEigenvalue2 v R P 2 lam) * rp -
        (coeff 6 * Complex.exp (zoneEigenvalue1 v R P 3 lam) * rp +
          coeff 7 * Complex.exp (zoneEigenvalue2 v R P 3 lam) * rp) =
        rp * (0 * coeff 0 + 0 * coeff 1 + 0 * coeff 2 + 0 * coeff 3 +
          Complex.exp (zoneEigenvalue1 v R P 2 lam) * coeff 4 +
          Complex.exp (zoneEigenvalue2 v R P 2 lam) * coeff 5 +
          -Complex.exp (zoneEigenvalue1 v R P 3 lam) * coeff 6 +
          -Complex.exp (zoneEigenvalue2 v R P 3 lam) * coeff 7) := by ring
    rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hrp]
  have hrow3 : (wq 3 2 = wq 0 (-2)) ↔ Mv 3 = 0 := by
    simp only [wq, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_one,
      zoneEigenvector2_one, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have he01 : zoneEigenvalue1 v R P 0 lam * -2 = -2 * zoneEigenvalue1 v R P 0 lam := by ring
    have he02 : zoneEigenvalue2 v R P 0 lam * -2 = -2 * zoneEigenvalue2 v R P 0 lam := by ring
    have he31 : zoneEigenvalue1 v R P 3 lam * 2 = 2 * zoneEigenvalue1 v R P 3 lam := by ring
    have he32 : zoneEigenvalue2 v R P 3 lam * 2 = 2 * zoneEigenvalue2 v R P 3 lam := by ring
    rw [he01, he02, he31, he32]
    have h : coeff 6 * Complex.exp (2 * zoneEigenvalue1 v R P 3 lam) * rp +
          coeff 7 * Complex.exp (2 * zoneEigenvalue2 v R P 3 lam) * rp -
        (coeff 0 * Complex.exp (-2 * zoneEigenvalue1 v R P 0 lam) * rp +
          coeff 1 * Complex.exp (-2 * zoneEigenvalue2 v R P 0 lam) * rp) =
        rp * (-Complex.exp (-2 * zoneEigenvalue1 v R P 0 lam) * coeff 0 +
          -Complex.exp (-2 * zoneEigenvalue2 v R P 0 lam) * coeff 1 +
          0 * coeff 2 + 0 * coeff 3 + 0 * coeff 4 + 0 * coeff 5 +
          Complex.exp (2 * zoneEigenvalue1 v R P 3 lam) * coeff 6 +
          Complex.exp (2 * zoneEigenvalue2 v R P 3 lam) * coeff 7) := by ring
    rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hrp]
  have hrow4 : (wc 0 (-1) = wc 1 (-1)) ↔ Mv 4 = 0 := by
    simp only [wc, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_zero,
      zoneEigenvector2_zero, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
    rw [← sub_eq_zero]; exact eq_iff_eq_cancel_right.mpr (by ring)
  have hrow5 : (wc 2 1 = wc 3 1) ↔ Mv 5 = 0 := by
    simp only [wc, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_zero,
      zoneEigenvector2_zero, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_one, mul_one]
    rw [← sub_eq_zero]; exact eq_iff_eq_cancel_right.mpr (by ring)
  have hrow6 : ((v 0 : ℂ) * wc 0 (-2) = (v 3 : ℂ) * wc 3 2) ↔ Mv 6 = 0 := by
    simp only [wc, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_zero,
      zoneEigenvector2_zero, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have he01 : zoneEigenvalue1 v R P 0 lam * -2 = -2 * zoneEigenvalue1 v R P 0 lam := by ring
    have he02 : zoneEigenvalue2 v R P 0 lam * -2 = -2 * zoneEigenvalue2 v R P 0 lam := by ring
    have he31 : zoneEigenvalue1 v R P 3 lam * 2 = 2 * zoneEigenvalue1 v R P 3 lam := by ring
    have he32 : zoneEigenvalue2 v R P 3 lam * 2 = 2 * zoneEigenvalue2 v R P 3 lam := by ring
    rw [he01, he02, he31, he32, ← sub_eq_zero]
    exact eq_iff_eq_cancel_right.mpr (by ring)
  have hrow7 : ((v 2 : ℂ) * wc 2 0 = (v 1 : ℂ) * wc 1 0) ↔ Mv 7 = 0 := by
    simp only [wc, Mv, primalModalMatrix, zoneModalSolution_def, zoneEigenvector1_zero,
      zoneEigenvector2_zero, modalZoneCoeff1, modalZoneCoeff2, Fin.isValue, Matrix.mulVec,
      dotProduct, Fin.sum_univ_eight, Matrix.of_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [eq_comm, ← sub_eq_zero]; exact eq_iff_eq_cancel_right.mpr (by ring)
  rw [mem_tmbDomainComplex_iff]
  constructor
  · rintro ⟨hc', hq', b1, b2, b3, b4, bq⟩
    have hc_sub : (⟨(modalCandidate v R P lam coeff).fst, hc'⟩ : piecewiseH1SubmoduleComplex) =
        ⟨(modalCandidate v R P lam coeff).fst, hc_mem⟩ := rfl
    have hq_sub : (⟨(modalCandidate v R P lam coeff).snd, hq'⟩ : piecewiseH1SubmoduleComplex) =
        ⟨(modalCandidate v R P lam coeff).snd, hq_mem⟩ := rfl
    rw [hc_sub] at b1 b2 b3 b4
    have bq0 := bq 0; have bq1 := bq 1; have bq2 := bq 2; have bq3 := bq 3
    rw [hq_sub] at bq0 bq1 bq2 bq3
    rw [htrcR 0, htrcL 1, zoneRight_zero, zoneLeft_one] at b1
    rw [htrcR 2, htrcL 3, zoneRight_two, zoneLeft_three] at b2
    rw [htrcL 0, htrcR 3, zoneLeft_zero, zoneRight_three] at b3
    rw [htrcL 2, htrcR 1, zoneLeft_two, zoneRight_one] at b4
    change traceRightComplex _ 0 = traceLeftComplex _ 1 at bq0
    change traceRightComplex _ 1 = traceLeftComplex _ 2 at bq1
    change traceRightComplex _ 2 = traceLeftComplex _ 3 at bq2
    change traceRightComplex _ 3 = traceLeftComplex _ 0 at bq3
    rw [htrqR 0, htrqL 1, zoneRight_zero, zoneLeft_one] at bq0
    rw [htrqR 1, htrqL 2, zoneRight_one, zoneLeft_two] at bq1
    rw [htrqR 2, htrqL 3, zoneRight_two, zoneLeft_three] at bq2
    rw [htrqR 3, htrqL 0, zoneRight_three, zoneLeft_zero] at bq3
    ext r; fin_cases r
    · exact hrow0.mp bq0
    · exact hrow1.mp bq1
    · exact hrow2.mp bq2
    · exact hrow3.mp bq3
    · exact hrow4.mp b1
    · exact hrow5.mp b2
    · exact hrow6.mp b3
    · exact hrow7.mp b4
  · intro hMv
    have hm : ∀ r : Fin 8, Mv r = 0 := fun r ↦ congrFun hMv r
    refine ⟨hc_mem, hq_mem, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htrcR 0, htrcL 1, zoneRight_zero, zoneLeft_one]; exact hrow4.mpr (hm 4)
    · rw [htrcR 2, htrcL 3, zoneRight_two, zoneLeft_three]; exact hrow5.mpr (hm 5)
    · rw [htrcL 0, htrcR 3, zoneLeft_zero, zoneRight_three]; exact hrow6.mpr (hm 6)
    · rw [htrcL 2, htrcR 1, zoneLeft_two, zoneRight_one]; exact hrow7.mpr (hm 7)
    · intro i; fin_cases i
      · change traceRightComplex _ 0 = traceLeftComplex _ 1
        rw [htrqR 0, htrqL 1, zoneRight_zero, zoneLeft_one]; exact hrow0.mpr (hm 0)
      · change traceRightComplex _ 1 = traceLeftComplex _ 2
        rw [htrqR 1, htrqL 2, zoneRight_one, zoneLeft_two]; exact hrow1.mpr (hm 1)
      · change traceRightComplex _ 2 = traceLeftComplex _ 3
        rw [htrqR 2, htrqL 3, zoneRight_two, zoneLeft_three]; exact hrow2.mpr (hm 2)
      · change traceRightComplex _ 3 = traceLeftComplex _ 0
        rw [htrqR 3, htrqL 0, zoneRight_three, zoneLeft_zero]; exact hrow3.mpr (hm 3)

/-- When `modalCandidate v R P λ coeff` lies in `tmbDomainComplex v`, applying `tmbOperatorComplex`
yields `λ • modalCandidate v R P λ coeff`. -/
theorem tmbOperatorComplex_modalCandidate {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) (lam : ℂ) (coeff : Fin 8 → ℂ)
    (hmem : modalCandidate v R P lam coeff ∈ tmbDomainComplex v) :
    tmbOperatorComplex v R P ⟨modalCandidate v R P lam coeff, hmem⟩ =
      lam • modalCandidate v R P lam coeff := by
  let u : (tmbOperatorComplex v R P).domain := ⟨modalCandidate v R P lam coeff, hmem⟩
  let wc : Fin 4 → ℝ → ℂ := fun i x ↦
    zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 0
  let wq : Fin 4 → ℝ → ℂ := fun i x ↦
    zoneModalSolution v R P i lam (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 1
  have hwc : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wc i) :=
    fun i ↦ zoneModalSolution_isInH1_all v R P i lam _ _ 0
  have hwq : ∀ i, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (wq i) :=
    fun i ↦ zoneModalSolution_isInH1_all v R P i lam _ _ 1
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · change (tmbOperatorComplex v R P u).fst = (lam • modalCandidate v R P lam coeff).fst
    refine lp_ext_zones fun i ↦ ?_
    have hce := zonePieceComplex_eqOn (cPieceComplex u) i (hwc i)
      (modalCandidate_c_ae v R P lam coeff i)
    have hqe := zonePieceComplex_eqOn (qPieceComplex u) i (hwq i)
      (modalCandidate_q_ae v R P lam coeff i)
    have hdc : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
        deriv (zonePieceComplex (cPieceComplex u) i) x =
          zoneMatrix v R P i lam 0 0 * wc i x + zoneMatrix v R P i lam 0 1 * wq i x :=
      fun x hx ↦ by
        have hd0 := Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
            fun y hy ↦ hce (Set.Ioo_subset_Icc_self hy))
        rw [hd0, (hasDerivAt_zoneModalSolution (hv i).ne' R P lam
          (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 0).deriv]
        simp [wc, wq, Matrix.mulVec, dotProduct]
    filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P u i,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (Lp.coeFn_smul lam (modalCandidate v R P lam coeff).fst),
      modalCandidate_c_ae v R P lam coeff i, ae_restrict_mem measurableSet_Ioo]
      with x p1 p2 pc hxi
    have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
    rw [p1, hdc x hxi, hce (Set.Ioo_subset_Icc_self hxi), hqe (Set.Ioo_subset_Icc_self hxi),
      WithLp.smul_fst, p2, Pi.smul_apply, smul_eq_mul, pc]
    simp only [zoneMatrix_zero_zero, zoneMatrix_zero_one]
    field_simp [hvi]; ring
  · change (tmbOperatorComplex v R P u).snd = (lam • modalCandidate v R P lam coeff).snd
    refine lp_ext_zones fun i ↦ ?_
    have hce := zonePieceComplex_eqOn (cPieceComplex u) i (hwc i)
      (modalCandidate_c_ae v R P lam coeff i)
    have hqe := zonePieceComplex_eqOn (qPieceComplex u) i (hwq i)
      (modalCandidate_q_ae v R P lam coeff i)
    have hdq : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
        deriv (zonePieceComplex (qPieceComplex u) i) x =
          zoneMatrix v R P i lam 1 0 * wc i x + zoneMatrix v R P i lam 1 1 * wq i x :=
      fun x hx ↦ by
        have hd0 := Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
            fun y hy ↦ hqe (Set.Ioo_subset_Icc_self hy))
        rw [hd0, (hasDerivAt_zoneModalSolution (hv i).ne' R P lam
          (modalZoneCoeff1 coeff i) (modalZoneCoeff2 coeff i) x 1).deriv]
        simp [wc, wq, Matrix.mulVec, dotProduct]
    filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P u i,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (Lp.coeFn_smul lam (modalCandidate v R P lam coeff).snd),
      modalCandidate_q_ae v R P lam coeff i, ae_restrict_mem measurableSet_Ioo]
      with x p1 p2 pq hxi
    rw [p1, hdq x hxi, hce (Set.Ioo_subset_Icc_self hxi), hqe (Set.Ioo_subset_Icc_self hxi),
      WithLp.smul_snd, p2, Pi.smul_apply, smul_eq_mul, pq]
    simp only [zoneMatrix_one_zero, zoneMatrix_one_one]; ring

/-- When `ν_{i,1}(λ) ≠ ν_{i,2}(λ)` on every zone, `modalCandidate v R P λ coeff` vanishes in
`TMBComplexSpace` if and only if all eight modal coefficients vanish. -/
theorem modalCandidate_eq_zero_iff {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam : ℂ}
    (hne : ∀ i, zoneEigenvalue1 v R P i lam ≠ zoneEigenvalue2 v R P i lam)
    (coeff : Fin 8 → ℂ) :
    modalCandidate v R P lam coeff = 0 ↔ coeff = 0 := by
  constructor
  · intro h0
    have hfst0 : (modalCandidate v R P lam coeff).fst = 0 :=
      congrArg (fun z : TMBComplexSpace ↦ z.fst) h0
    have hsnd0 : (modalCandidate v R P lam coeff).snd = 0 :=
      congrArg (fun z : TMBComplexSpace ↦ z.snd) h0
    have hzone_zero : ∀ i : Fin 4,
        modalZoneCoeff1 coeff i = 0 ∧ modalZoneCoeff2 coeff i = 0 := fun i ↦ by
      let c1 := modalZoneCoeff1 coeff i
      let c2 := modalZoneCoeff2 coeff i
      have hwc := zoneModalSolution_isInH1_all v R P i lam c1 c2 0
      have hwq := zoneModalSolution_isInH1_all v R P i lam c1 c2 1
      have hz0 := zonePieceComplex_eqOn 0 i (TauCeti.isInH1Interval_zero _ _)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _))
      have hce := (zonePieceComplex_eqOn 0 i hwc
        (by rw [Submodule.coe_zero, ← hfst0]; exact modalCandidate_c_ae v R P lam coeff i)
        ).symm.trans hz0
      have hqe := (zonePieceComplex_eqOn 0 i hwq
        (by rw [Submodule.coe_zero, ← hsnd0]; exact modalCandidate_q_ae v R P lam coeff i)
        ).symm.trans hz0
      have hex := existsUnique_zoneModalSolution_of_ne hv hR hP i (hne i)
        (TauCeti.isInH1Interval_zero _ _) (TauCeti.isInH1Interval_zero _ _)
        (Filter.Eventually.of_forall fun x ↦ by simp)
        (Filter.Eventually.of_forall fun x ↦ by simp)
      have hpair : (c1, c2) = (0, 0) := hex.unique
        (fun x hx ↦ by
          ext r; fin_cases r
          · exact (hce hx).symm
          · exact (hqe hx).symm)
        (fun x _ ↦ by ext r; fin_cases r <;> simp [zoneModalSolution_def])
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    ext k; fin_cases k <;>
      [exact (hzone_zero 0).1; exact (hzone_zero 0).2; exact (hzone_zero 1).1;
       exact (hzone_zero 1).2; exact (hzone_zero 2).1; exact (hzone_zero 2).2;
       exact (hzone_zero 3).1; exact (hzone_zero 3).2]
  · rintro rfl
    have hz1 : ∀ i, modalZoneCoeff1 (0 : Fin 8 → ℂ) i = 0 := by intro i; fin_cases i <;> rfl
    have hz2 : ∀ i, modalZoneCoeff2 (0 : Fin 8 → ℂ) i = 0 := by intro i; fin_cases i <;> rfl
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change (modalCandidate v R P lam 0).fst = 0
      refine lp_ext_zones fun i ↦ ?_
      filter_upwards [modalCandidate_c_ae v R P lam 0 i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _)]
        with x hx hz
      rw [hx, hz]; simp [zoneModalSolution_def, hz1 i, hz2 i]
    · change (modalCandidate v R P lam 0).snd = 0
      refine lp_ext_zones fun i ↦ ?_
      filter_upwards [modalCandidate_q_ae v R P lam 0 i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _)]
        with x hx hz
      rw [hx, hz]; simp [zoneModalSolution_def, hz1 i, hz2 i]

/-- When `ν_{i,1}(λ) ≠ ν_{i,2}(λ)` on every zone, `λ` is an eigenvalue of `tmbOperatorComplex v R P`
if and only if the `8 × 8` modal system `primalModalMatrix v R P λ *ᵥ coeff = 0` admits a nontrivial
solution `coeff ≠ 0`. -/
theorem hasEigenvalue_iff_exists_primalModalMatrix_mulVec_eq_zero
    {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam : ℂ}
    (hne : ∀ i, zoneEigenvalue1 v R P i lam ≠ zoneEigenvalue2 v R P i lam) :
    (∃ u : (tmbOperatorComplex v R P).domain,
      (u : TMBComplexSpace) ≠ 0 ∧ tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace)) ↔
    ∃ coeff : Fin 8 → ℂ, coeff ≠ 0 ∧ primalModalMatrix v R P lam *ᵥ coeff = 0 := by
  constructor
  · rintro ⟨u, hu, heig⟩
    have hex : ∀ i : Fin 4, ∃ coeff_i : ℂ × ℂ,
        ∀ x ∈ Set.Icc (zoneLeft i) (zoneRight i),
          ![zonePieceComplex (cPieceComplex u) i x, zonePieceComplex (qPieceComplex u) i x] =
            zoneModalSolution v R P i lam coeff_i.1 coeff_i.2 x := fun i ↦ by
      let c := zonePieceComplex (cPieceComplex u) i
      let q := zonePieceComplex (qPieceComplex u) i
      have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
      have heig_fst : ((tmbOperatorComplex v R P u).fst : ℝ → ℂ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] fun x ↦ lam * c x := by
        have h := congrArg (fun z : TMBComplexSpace ↦ z.fst) heig
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul lam (u : TMBComplexSpace).fst), zonePieceComplex_ae (cPieceComplex u) i]
          with x hx hpc
        rw [h, WithLp.smul_fst, hx, Pi.smul_apply, smul_eq_mul]
        exact congrArg (lam * ·) hpc
      have heig_snd : ((tmbOperatorComplex v R P u).snd : ℝ → ℂ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] fun x ↦ lam * q x := by
        have h := congrArg (fun z : TMBComplexSpace ↦ z.snd) heig
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul lam (u : TMBComplexSpace).snd), zonePieceComplex_ae (qPieceComplex u) i]
          with x hx hpq
        rw [h, WithLp.smul_snd, hx, Pi.smul_apply, smul_eq_mul]
        exact congrArg (lam * ·) hpq
      have hc_ode : deriv c =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
          fun x ↦ zoneMatrix v R P i lam 0 0 * c x + zoneMatrix v R P i lam 0 1 * q x := by
        filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P u i, heig_fst] with x p1 p2
        have h1 := p1.symm.trans p2
        simp only [zoneMatrix_zero_zero, zoneMatrix_zero_one]
        field_simp [hvi]; linear_combination -h1
      have hq_ode : deriv q =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
          fun x ↦ zoneMatrix v R P i lam 1 0 * c x + zoneMatrix v R P i lam 1 1 * q x := by
        filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P u i, heig_snd] with x p1 p2
        have h1 := p1.symm.trans p2
        simp only [zoneMatrix_one_zero, zoneMatrix_one_one]
        linear_combination h1
      exact (existsUnique_zoneModalSolution_of_ne hv hR hP i (hne i)
        (zonePieceComplex_isInH1 (cPieceComplex u) i)
        (zonePieceComplex_isInH1 (qPieceComplex u) i) hc_ode hq_ode).exists
    choose cf hcf using hex
    let coeff : Fin 8 → ℂ :=
      ![(cf 0).1, (cf 0).2, (cf 1).1, (cf 1).2, (cf 2).1, (cf 2).2, (cf 3).1, (cf 3).2]
    have hc1 : ∀ i, modalZoneCoeff1 coeff i = (cf i).1 := by intro i; fin_cases i <;> rfl
    have hc2 : ∀ i, modalZoneCoeff2 coeff i = (cf i).2 := by intro i; fin_cases i <;> rfl
    have hu_eq : (u : TMBComplexSpace) = modalCandidate v R P lam coeff := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (u : TMBComplexSpace).fst = (modalCandidate v R P lam coeff).fst
        refine lp_ext_zones fun i ↦ ?_
        filter_upwards [zonePieceComplex_ae (cPieceComplex u) i,
          modalCandidate_c_ae v R P lam coeff i, ae_restrict_mem measurableSet_Ioo]
          with x p1 p2 hxi
        have huf : (cPieceComplex u : Lp ℂ 2 _) = (u : TMBComplexSpace).fst := rfl
        rw [huf] at p1
        rw [p1, p2, hc1 i, hc2 i]
        exact congrFun (hcf i x (Set.Ioo_subset_Icc_self hxi)) 0
      · change (u : TMBComplexSpace).snd = (modalCandidate v R P lam coeff).snd
        refine lp_ext_zones fun i ↦ ?_
        filter_upwards [zonePieceComplex_ae (qPieceComplex u) i,
          modalCandidate_q_ae v R P lam coeff i, ae_restrict_mem measurableSet_Ioo]
          with x p1 p2 hxi
        have hus : (qPieceComplex u : Lp ℂ 2 _) = (u : TMBComplexSpace).snd := rfl
        rw [hus] at p1
        rw [p1, p2, hc1 i, hc2 i]
        exact congrFun (hcf i x (Set.Ioo_subset_Icc_self hxi)) 1
    have hmem : modalCandidate v R P lam coeff ∈ tmbDomainComplex v := hu_eq ▸ u.2
    have hne_c : coeff ≠ 0 := by
      intro hc0
      apply hu
      rw [hu_eq, (modalCandidate_eq_zero_iff hv hR hP hne coeff).mpr hc0]
    exact ⟨coeff, hne_c, (mem_tmbDomainComplex_modalCandidate_iff v hR hP lam coeff).mp hmem⟩
  · rintro ⟨coeff, hne_c, hMv⟩
    have hmem := (mem_tmbDomainComplex_modalCandidate_iff v hR hP lam coeff).mpr hMv
    refine ⟨⟨modalCandidate v R P lam coeff, hmem⟩, ?_,
      tmbOperatorComplex_modalCandidate hv R P lam coeff hmem⟩
    exact mt (modalCandidate_eq_zero_iff hv hR hP hne coeff).mp hne_c

/-- When `ν_{i,1}(λ) ≠ ν_{i,2}(λ)` on every zone, `det(primalModalMatrix v R P λ) = 0` holds if
and only if `charDelta v R P λ = 0`. -/
theorem det_primalModalMatrix_eq_zero_iff_charDelta_eq_zero
    {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {R P : ℝ} (hR : 0 < R) (hP : 0 < P) {lam : ℂ}
    (hne : ∀ i, zoneEigenvalue1 v R P i lam ≠ zoneEigenvalue2 v R P i lam) :
    Matrix.det (primalModalMatrix v R P lam) = 0 ↔ charDelta v R P lam = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff,
    ← hasEigenvalue_iff_exists_primalModalMatrix_mulVec_eq_zero hv hR hP hne,
    hasEigenvalue_iff_charDelta_eq_zero hv R P lam]

end Papers.arxiv_2605_15973

