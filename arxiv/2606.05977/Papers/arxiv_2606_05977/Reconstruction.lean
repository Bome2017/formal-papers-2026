module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuutti Hyvönen, Lisa Schätzle, "Direct
   reconstruction for acoustic inverse Born scattering", arXiv:2606.05977 (v2),
   https://arxiv.org/abs/2606.05977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05977.BornDataMatrix
public import Papers.arxiv_2606_05977.RadialGramSchmidt

import PaperLib.Analysis.Fourier.LommelIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Polar Contrast Bases, Angularly Decoupled Systems, and Forward-Substitution Reconstruction

Formalizes the action of the Born data matrix on separated polar modes, span density of the radial
Bessel-product families in `Lp ℂ 2 MeasureTheory.radialDiskMeasure`, the radial and unit-disk
Hilbert bases, the infinite system-matrix representation and its angular decoupling and reciprocity
reductions, the exact forward-substitution reconstruction formula for contrast expansion
coefficients, and the analytic concentric-disk indicator benchmark under standard Lean axioms.

## Main declarations

- `bornDataMatrix_unshift_polarDiskMode`, `bornDataMatrix_unshift_bornPolarMode`
- `radialBesselProdLp_comp_halfIntGeEquivNat_neg`, `radialBesselProdLp_comp_halfIntGeEquivNat_abs`,
  `dense_span_radialBesselProdLp`, `linearIndependent_and_dense_span_radialBesselProdLp`,
  `dense_span_radialInitSeq`, `dense_span_radialBasisNormed`
- `orthonormal_dense_polarDiskMode_abs_iff`, `radialHilbertBasis`, `bornPolarBasis`
- `contrastCoeff`, `contrastAngularMode`, `hasSum_contrastCoeff_bornPolarMode`,
  `hasSum_contrastCoeff_bornPolarMode_fiber`, `hasSum_contrastAngularMode`
- `hasSum_systemMatrixEntry_mul_contrastCoeff`, `hasSum_tsum_systemMatrixEntry_mul_contrastCoeff`,
  `hasSum_diag_systemMatrixEntry_mul_contrastCoeff`, `bornDataMatrix_unshift_contrastAngularMode`,
  `forall_diag_hasSum_iff_halfIntGe`, `hasSum_diag_iff_noiseFilteredData`
- `contrastModeVec`, `dataDiagVec`, `bornDataMatrix_diag_eq_sum_contrastCoeff`,
  `sum_triangularSystemEntry_mul_contrastCoeff`, `hasSum_triangularSystemEntry_mul_contrastModeVec`,
  `contrastCoeff_eq_forwardSubstCoeff`, `contrastCoeff_rec`, `contrastCoeff_zero`,
  `hasSum_forwardSubstCoeff_unshift_bornPolarMode`
- `originDiscContrast`, `bornDataMatrix_originDiscContrast_eq_setIntegral`,
  `bornDataMatrix_originDiscContrast_eq_rescaled_setIntegral`, `bornDataMatrix_originDiscContrast`,
  `dataDiagVec_originDiscContrast`, `contrastCoeff_originDiscContrast_of_ne_zero`,
  `originDiscContrast_ne_zero_and_exists_coeff_ne_zero`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Subsection 2.1, Eqs. `(2.3)`–`(2.10)` and Remark 2.1 (`\label{eq:def_Psi}`,
    `\label{eq:exp_qc}`, `\label{eq:LS}`, `\label{eq:matrix_coeff}`, `\label{rem:propertiesLS}`,
    `\label{eq:LSj}`, `\label{eq:LSj_reciprocity}`, `\label{eq:noise_filt}`):
    `orthonormal_dense_polarDiskMode_abs_iff`, `bornPolarBasis`, `contrastCoeff`,
    `contrastAngularMode`, `hasSum_contrastCoeff_bornPolarMode`, `hasSum_contrastAngularMode`,
    `bornDataMatrix_unshift_polarDiskMode`, `bornDataMatrix_unshift_bornPolarMode`,
    `hasSum_systemMatrixEntry_mul_contrastCoeff`,
    `hasSum_tsum_systemMatrixEntry_mul_contrastCoeff`,
    `hasSum_diag_systemMatrixEntry_mul_contrastCoeff`,
    `bornDataMatrix_unshift_contrastAngularMode`, `forall_diag_hasSum_iff_halfIntGe`,
    `hasSum_diag_iff_noiseFilteredData`.
  - Subsection 2.2, Proposition 2.2, Eq. `(2.16)`, and Definition 2.3 (`\label{prop:bases}`,
    `\label{eq:P_jm}`, `\label{eq:def_radial_basis}`): `dense_span_radialBesselProdLp`,
    `linearIndependent_and_dense_span_radialBesselProdLp`,
    `radialBesselProdLp_comp_halfIntGeEquivNat_neg`,
    `radialBesselProdLp_comp_halfIntGeEquivNat_abs`, `dense_span_radialInitSeq`,
    `dense_span_radialBasisNormed`, `radialHilbertBasis`.
  - Section 2, Eqs. `(2.21)`–`(2.25)` and Theorem 2.4 (`\label{eq:triangular0}`,
    `\label{eq:full_vectors}`, `\label{eq:infinite_system}`, `\label{Theorem:main}`,
    `\label{eq:forward_substitution}`): `contrastModeVec`, `dataDiagVec`,
    `bornDataMatrix_diag_eq_sum_contrastCoeff`, `sum_triangularSystemEntry_mul_contrastCoeff`,
    `hasSum_triangularSystemEntry_mul_contrastModeVec`, `contrastCoeff_eq_forwardSubstCoeff`,
    `contrastCoeff_rec`, `contrastCoeff_zero`, `hasSum_forwardSubstCoeff_unshift_bornPolarMode`.
  - Section 2, Example 2.5 (`\label{exa:analytic_example}`):
    `originDiscContrast`, `bornDataMatrix_originDiscContrast_eq_setIntegral`,
    `bornDataMatrix_originDiscContrast_eq_rescaled_setIntegral`,
    `bornDataMatrix_originDiscContrast`, `dataDiagVec_originDiscContrast`,
    `contrastCoeff_originDiscContrast_of_ne_zero`,
    `originDiscContrast_ne_zero_and_exists_coeff_ne_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_05977

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### 1. Born Data of Separated Polar Modes and Radial Span Density -/

private theorem shift_unshift (R : ℝ) (hR : 0 < R) (c : E2) (f : Lp ℂ 2 unitDiskMeasure) :
    shiftScaleContrast R hR c (unshiftScaleContrast R hR c f) = f := by
  simpa using (shiftScaleContrastEquiv R hR c).apply_symm_apply f

private theorem unshift_shift (R : ℝ) (hR : 0 < R) (c : E2)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    unshiftScaleContrast R hR c (shiftScaleContrast R hR c q) = q := by
  simpa using (shiftScaleContrastEquiv R hR c).symm_apply_apply q

private theorem integral_conj_circleFourierFun_mul' (a b : ℤ) :
    ∫ u, conj (circleFourierFun a u) * circleFourierFun b u ∂unitCircleMeasure =
      if a = b then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp circleFourierBasis.orthonormal a b, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_circleFourierBasis a, coeFn_circleFourierBasis b] with u ha hb
  rw [RCLike.inner_apply, ha, hb, mul_comm]

private theorem inner_comm_of_ae_im_zero {f g : Lp ℂ 2 radialDiskMeasure}
    (hf : ∀ᵐ r ∂radialDiskMeasure, (f r).im = 0)
    (hg : ∀ᵐ r ∂radialDiskMeasure, (g r).im = 0) : ⟪f, g⟫_ℂ = ⟪g, f⟫_ℂ := by
  have hae : (fun r ↦ ⟪f r, g r⟫_ℂ) =ᵐ[radialDiskMeasure]
      fun r ↦ (((f r).re * (g r).re : ℝ) : ℂ) := by
    filter_upwards [hf, hg] with r hfr hgr
    have hf' : f r = ((f r).re : ℂ) := by simpa [hfr] using (Complex.re_add_im (f r)).symm
    have hg' : g r = ((g r).re : ℂ) := by simpa [hgr] using (Complex.re_add_im (g r)).symm
    rw [hf', hg']; simp [RCLike.inner_apply, mul_comm]
  have hint : ∫ r, (((f r).re * (g r).re : ℝ) : ℂ) ∂radialDiskMeasure =
      ((∫ r, (f r).re * (g r).re ∂radialDiskMeasure : ℝ) : ℂ) := integral_ofReal
  have him : (⟪f, g⟫_ℂ).im = 0 := by
    rw [L2.inner_def, integral_congr_ae hae, hint, Complex.ofReal_im]
  rw [← inner_conj_symm g f]
  exact (Complex.conj_eq_iff_im.mpr him).symm

private theorem measurable_star_planarAngularMode_mul_bessel (κ R : ℝ) (m n : ℤ) :
    Measurable (fun y : E2 ↦ star (planarAngularMode (m - n) y) *
      (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
      (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ)) :=
  ((Complex.continuous_conj.measurable.comp (measurable_planarAngularMode (m - n))).mul
    (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int m).measurable.comp
      (continuous_const.mul continuous_norm).measurable))).mul
    (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int n).measurable.comp
      (continuous_const.mul continuous_norm).measurable))

private theorem norm_star_planarAngularMode_mul_bessel_le (κ R : ℝ) (m n : ℤ) (y : E2) :
    ‖star (planarAngularMode (m - n) y) * (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
      (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ)‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hprod : |Real.besselJ (m : ℝ) (κ * R * ‖y‖)| * |Real.besselJ (n : ℝ) (κ * R * ‖y‖)| ≤ 1 := by
    nlinarith [Real.abs_besselJ_int_le_one m (κ * R * ‖y‖),
      Real.abs_besselJ_int_le_one n (κ * R * ‖y‖),
      abs_nonneg (Real.besselJ (m : ℝ) (κ * R * ‖y‖)),
      abs_nonneg (Real.besselJ (n : ℝ) (κ * R * ‖y‖))]
  calc ‖star (planarAngularMode (m - n) y) * (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
        (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ)‖
      = (Real.sqrt (2 * Real.pi))⁻¹ *
          (|Real.besselJ (m : ℝ) (κ * R * ‖y‖)| * |Real.besselJ (n : ℝ) (κ * R * ‖y‖)|) := by
        rw [norm_mul, norm_mul, norm_star, norm_planarAngularMode, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hprod

/-- Born data matrix entry of `unshiftScaleContrast R hR c (polarDiskMode R_fam j k)`. -/
theorem bornDataMatrix_unshift_polarDiskMode
    (R_fam : ℤ → ℕ → Lp ℂ 2 MeasureTheory.radialDiskMeasure)
    (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (j : ℤ) (k : ℕ) (m n : ℤ) :
    bornDataMatrix R c κ
        (unshiftScaleContrast R hR c (MeasureTheory.polarDiskMode R_fam j k)) m n =
      if n = m - j then
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
          ⟪radialBesselProdLp κ R j m, R_fam j k⟫_ℂ
      else 0 := by
  let ψ : Lp ℂ 2 unitDiskMeasure := polarDiskMode R_fam j k
  rw [bornDataMatrix_eq_integral_unitDisk R hR, shift_unshift R hR c ψ]
  let h : E2 → ℂ := fun y ↦ star (planarAngularMode (m - n) y) *
    (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ)
  let g : E2 → ℂ := fun y ↦ planarAngularMode j y * R_fam j k ‖y‖ * h y
  have hae_g : (fun y ↦ ψ y * star (planarAngularMode (m - n) y) *
      (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
      (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ)) =ᵐ[unitDiskMeasure] g :=
    (coeFn_polarDiskMode R_fam j k).mono fun y hy ↦ by dsimp only [ψ, g, h] at hy ⊢; rw [hy]; ring
  have hψh_int : Integrable (fun y ↦ ψ y * h y) unitDiskMeasure := by
    refine ((((Lp.memLp ψ).integrable one_le_two).norm).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹).mono' ((Lp.aestronglyMeasurable ψ).mul
        (measurable_star_planarAngularMode_mul_bessel κ R m n).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_star_planarAngularMode_mul_bessel_le κ R m n y)
      (norm_nonneg _)
  have hg_int : Integrable g unitDiskMeasure :=
    hψh_int.congr ((coeFn_polarDiskMode R_fam j k).mono fun y hy ↦ by
      dsimp only [ψ, g] at hy ⊢; rw [hy])
  rw [integral_congr_ae hae_g, integral_unitDiskMeasure_eq_radial_circle hg_int]
  have hslice : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ u, g (r • (u : E2)) ∂unitCircleMeasure =
      (if m - n = j then (1 : ℂ) else 0) * (R_fam j k r *
        (Real.besselJ (m : ℝ) (κ * R * r) : ℂ) * (Real.besselJ (n : ℝ) (κ * R * r) : ℂ)) := by
    intro r hr
    have hpt (u : S1) : g (r • (u : E2)) =
        (conj (circleFourierFun (m - n) u) * circleFourierFun j u) * (R_fam j k r *
          (Real.besselJ (m : ℝ) (κ * R * r) : ℂ) * (Real.besselJ (n : ℝ) (κ * R * r) : ℂ)) := by
      have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hnorm : ‖r • (u : E2)‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.1.le]
      dsimp only [g, h]
      rw [hnorm, planarAngularMode_smul_of_pos j hr.1, planarAngularMode_smul_of_pos (m - n) hr.1,
        ← circleFourierFun_def, ← circleFourierFun_def, RCLike.star_def]
      ring
    simp_rw [hpt]; rw [integral_mul_const, integral_conj_circleFourierFun_mul']
  rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hslice r hr]]
  by_cases hn : n = m - j
  · subst hn
    have hmn : m - (m - j) = j := by omega
    have hnm : m - j - m = -j := by omega
    have hI : Complex.I ^ (-j) = (-Complex.I) ^ j := by rw [zpow_neg, ← inv_zpow, Complex.inv_I]
    simp only [↓reduceIte, hmn, one_mul, hnm, hI]
    rw [← integral_radialDiskMeasure]; congr 1; rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_radialBesselProdLp κ R j m).mono fun r hr ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, hr, Complex.conj_ofReal, radialBesselProdFun_apply]
    push_cast; ring
  · have hmn : m - n ≠ j := by omega
    simp [hn, hmn]

/-- Born data matrix entry of `unshiftScaleContrast R hR c (bornPolarMode κ R j k)` equals
`systemMatrixEntry κ R j k m n`. -/
theorem bornDataMatrix_unshift_bornPolarMode
    (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (j : ℤ) (k : ℕ) (m n : ℤ) :
    bornDataMatrix R c κ (unshiftScaleContrast R hR c (bornPolarMode κ R j k)) m n =
      systemMatrixEntry κ R j k m n := by
  rw [bornPolarMode_def, bornDataMatrix_unshift_polarDiskMode, systemMatrixEntry_def]
  split_ifs with hn
  · congr 1
    refine inner_comm_of_ae_im_zero ?_ (im_radialBasisNormed_ae κ R j k)
    filter_upwards [coeFn_radialBesselProdLp κ R j m] with r hr
    rw [hr, Complex.ofReal_im]
  · rfl

/-- Sign-symmetry of the ordered initial radial Bessel-product sequence on `HalfIntGe j` and
`HalfIntGe (-j)`. -/
theorem radialBesselProdLp_comp_halfIntGeEquivNat_neg (κ R : ℝ) (j : ℤ) :
    (fun k : ℕ ↦ radialBesselProdLp κ R j (halfIntGeEquivNat j k).1) =
      fun k : ℕ ↦ radialBesselProdLp κ R (-j) (halfIntGeEquivNat (-j) k).1 := by
  ext1 k
  rw [coe_halfIntGeEquivNat, coe_halfIntGeEquivNat, ← radialInitSeq_eq_radialBesselProdLp,
    ← radialInitSeq_eq_radialBesselProdLp, radialInitSeq_neg]

/-- Absolute-value reduction of the ordered initial radial Bessel-product sequence on `HalfIntGe j`
and `HalfIntGe |j|`. -/
theorem radialBesselProdLp_comp_halfIntGeEquivNat_abs (κ R : ℝ) (j : ℤ) :
    (fun k : ℕ ↦ radialBesselProdLp κ R j (halfIntGeEquivNat j k).1) =
      fun k : ℕ ↦ radialBesselProdLp κ R |j| (halfIntGeEquivNat |j| k).1 := by
  ext1 k
  rw [coe_halfIntGeEquivNat, coe_halfIntGeEquivNat, ← radialInitSeq_eq_radialBesselProdLp,
    ← radialInitSeq_eq_radialBesselProdLp, radialInitSeq_abs]

/-- For `0 < κ`, `0 < R`, and every `j : ℤ`, the `ℂ`-linear span of
`(radialBesselProdLp κ R j m.1)_{m : HalfIntGe j}` is dense in `Lp ℂ 2 radialDiskMeasure`. -/
theorem dense_span_radialBesselProdLp {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    Dense (Submodule.span ℂ (Set.range fun m : HalfIntGe j ↦ radialBesselProdLp κ R j m.1) :
      Set (Lp ℂ 2 MeasureTheory.radialDiskMeasure)) := by
  let S : Submodule ℂ (Lp ℂ 2 radialDiskMeasure) :=
    Submodule.span ℂ (Set.range fun m : HalfIntGe j ↦ radialBesselProdLp κ R j m.1)
  have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  rw [S.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    Submodule.eq_bot_iff]
  intro ρ hρ
  have horth_ge : ∀ m : ℤ, (j : ℝ) / 2 ≤ (m : ℝ) → ⟪radialBesselProdLp κ R j m, ρ⟫_ℂ = 0 :=
    fun m hm ↦ inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ ρ).mp hρ _
      (S.le_topologicalClosure (Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩)))
  let R_ρ : ℤ → ℕ → Lp ℂ 2 radialDiskMeasure := fun j' _ ↦ if j' = j then ρ else 0
  let ψ : Lp ℂ 2 unitDiskMeasure := polarDiskMode R_ρ j 0
  let q : Lp ℂ 2 (volume.restrict (Metric.ball (0 : E2) R)) := unshiftScaleContrast R hR 0 ψ
  have ha_ge : ∀ m : ℤ, (j : ℝ) / 2 ≤ (m : ℝ) → bornDataMatrix R 0 κ q m (m - j) = 0 := by
    intro m hm; dsimp only [q, ψ]
    rw [bornDataMatrix_unshift_polarDiskMode R_ρ R hR 0 κ j 0 m (m - j)]
    simp [R_ρ, horth_ge m hm]
  have ha_all : ∀ m n : ℤ, bornDataMatrix R 0 κ q m n = 0 := by
    intro m n
    by_cases hnm : n = m - j
    · subst hnm
      by_cases hm : (j : ℝ) / 2 ≤ (m : ℝ)
      · exact ha_ge m hm
      · have hm' : (j : ℝ) / 2 ≤ ((-(m - j) : ℤ) : ℝ) := by push_cast; linarith
        have hzero' : bornDataMatrix R 0 κ q (-(m - j)) (-m) = 0 := by
          simpa [show (-(m - j) - j : ℤ) = -m by omega] using ha_ge (-(m - j)) hm'
        rw [bornDataMatrix_symm R 0 κ q m j] at hzero'
        exact (mul_eq_zero.mp hzero').resolve_left (zpow_ne_zero j (by norm_num))
    · dsimp only [q, ψ]
      rw [bornDataMatrix_unshift_polarDiskMode R_ρ R hR 0 κ j 0 m n]
      simp [hnm]
  let hb := HilbertBasis.hilbertSchmidtRankOne (modulatedCircleFourierBasis κ 0)
    (modulatedCircleFourierBasis κ 0)
  have hfwd_zero :
      bornForwardMap (Metric.ball (0 : E2) R) Metric.isBounded_ball.measure_lt_top.ne κ q = 0 := by
    refine hb.repr.injective <| lp.ext <| funext fun p ↦ ?_
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply,
      ← bornDataMatrix_eq_hilbertSchmidtRepr R 0 κ q p.1 p.2, ha_all]
  have hq_zero : q = 0 :=
    bornForwardMap_injective measurableSet_ball Metric.isBounded_ball hκ
      (hfwd_zero.trans (map_zero _).symm)
  have hψ_zero : ψ = 0 := by
    calc ψ = shiftScaleContrast R hR 0 q := (shift_unshift R hR 0 ψ).symm
      _ = 0 := by rw [hq_zero, map_zero]
  have hinner := inner_polarDiskMode R_ρ j j 0 0
  simp only [↓reduceIte, R_ρ] at hinner
  change ⟪ψ, ψ⟫_ℂ = ⟪ρ, ρ⟫_ℂ at hinner
  rw [hψ_zero, inner_zero_left] at hinner
  exact inner_self_eq_zero.mp hinner.symm

/-- Combined linear independence and span density of `(radialBesselProdLp κ R j m.1)` on
`HalfIntGe j` in `Lp ℂ 2 radialDiskMeasure` for `0 < κ` and `0 < R`. -/
theorem linearIndependent_and_dense_span_radialBesselProdLp {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (j : ℤ) :
    LinearIndependent ℂ (fun m : HalfIntGe j ↦ radialBesselProdLp κ R j m.1) ∧
      Dense (Submodule.span ℂ (Set.range fun m : HalfIntGe j ↦ radialBesselProdLp κ R j m.1) :
        Set (Lp ℂ 2 MeasureTheory.radialDiskMeasure)) :=
  ⟨linearIndependent_radialBesselProdLp hκ hR j, dense_span_radialBesselProdLp hκ hR j⟩

/-- Span density of `radialInitSeq κ R j` in `Lp ℂ 2 radialDiskMeasure` for `0 < κ` and `0 < R`. -/
theorem dense_span_radialInitSeq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    Dense (Submodule.span ℂ (Set.range (radialInitSeq κ R j)) :
      Set (Lp ℂ 2 MeasureTheory.radialDiskMeasure)) := by
  have hrange : Set.range (radialInitSeq κ R j) =
      Set.range (fun m : HalfIntGe |j| ↦ radialBesselProdLp κ R |j| m.1) := by
    ext f; constructor
    · rintro ⟨k, rfl⟩; exact ⟨halfIntGeEquivNat |j| k, by simp [radialInitSeq_def]⟩
    · rintro ⟨m, rfl⟩
      refine ⟨(halfIntGeEquivNat |j|).symm m, ?_⟩
      simpa [radialInitSeq_def] using
        congrArg (fun x : HalfIntGe |j| ↦ radialBesselProdLp κ R |j| x.1)
          ((halfIntGeEquivNat |j|).apply_symm_apply m)
  rw [hrange]; exact dense_span_radialBesselProdLp hκ hR |j|

/-- Span density of `radialBasisNormed κ R j` in `Lp ℂ 2 radialDiskMeasure` for `0 < κ` and
`0 < R`. -/
theorem dense_span_radialBasisNormed {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    Dense (Submodule.span ℂ (Set.range (radialBasisNormed κ R j)) :
      Set (Lp ℂ 2 MeasureTheory.radialDiskMeasure)) := by
  rw [span_radialBasisNormed_eq_span_radialInitSeq]; exact dense_span_radialInitSeq hκ hR j

/-! ### 2. Radial and Polar Hilbert Bases, Contrast Expansion, and Decoupled Systems -/

/-- Necessary and sufficient condition for separated polar modes `(j, k) ↦ e_j(ŷ) R_k^{|j|}(|y|)`
to form an orthonormal basis with dense span in `L²(B₁(0))`. -/
theorem orthonormal_dense_polarDiskMode_abs_iff
    (R_fam : ℤ → ℕ → Lp ℂ 2 MeasureTheory.radialDiskMeasure) :
    (Orthonormal ℂ (fun p : ℤ × ℕ ↦
        MeasureTheory.polarDiskMode (fun j k ↦ R_fam |j| k) p.1 p.2) ∧
      Dense (Submodule.span ℂ (Set.range fun p : ℤ × ℕ ↦
        MeasureTheory.polarDiskMode (fun j k ↦ R_fam |j| k) p.1 p.2) :
        Set (Lp ℂ 2 MeasureTheory.unitDiskMeasure))) ↔
      ∀ j : ℤ, Orthonormal ℂ (R_fam |j|) ∧
        Dense (Submodule.span ℂ (Set.range (R_fam |j|)) :
          Set (Lp ℂ 2 MeasureTheory.radialDiskMeasure)) :=
  MeasureTheory.orthonormal_dense_polarDiskMode_iff (fun j k ↦ R_fam |j| k)

/-- Bundled Gram–Schmidt orthonormal Hilbert basis `(R_k^{|j|})_{k ∈ ℕ}` of
`Lp ℂ 2 MeasureTheory.radialDiskMeasure` for `0 < κ` and `0 < R`. -/
def radialHilbertBasis {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 MeasureTheory.radialDiskMeasure) :=
  HilbertBasis.mk (orthonormal_radialBasisNormed hκ hR j)
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_radialBasisNormed hκ hR j)).ge

/-- Coercion of `radialHilbertBasis hκ hR j` to a function agrees with `radialBasisNormed κ R j`. -/
@[simp, grind =] theorem coe_radialHilbertBasis {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    ⇑(radialHilbertBasis hκ hR j) = radialBasisNormed κ R j := by
  rw [radialHilbertBasis, HilbertBasis.coe_mk]

/-- Evaluation of `radialHilbertBasis hκ hR j` at `k : ℕ` equals `radialBasisNormed κ R j k`. -/
@[simp, grind =] theorem radialHilbertBasis_apply {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ)
    (k : ℕ) : radialHilbertBasis hκ hR j k = radialBasisNormed κ R j k := by
  rw [coe_radialHilbertBasis]

/-- Bundled separated polar orthonormal Hilbert basis `(\Psi_{j, k})_{(j, k) ∈ ℤ × ℕ}` of
`Lp ℂ 2 MeasureTheory.unitDiskMeasure` for `0 < κ` and `0 < R`. -/
def bornPolarBasis {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    HilbertBasis (ℤ × ℕ) ℂ (Lp ℂ 2 MeasureTheory.unitDiskMeasure) :=
  MeasureTheory.polarDiskHilbertBasis (radialHilbertBasis hκ hR)

/-- Definitional formula for `bornPolarBasis`. -/
theorem bornPolarBasis_def {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    bornPolarBasis hκ hR = MeasureTheory.polarDiskHilbertBasis (radialHilbertBasis hκ hR) := by rfl

/-- Evaluation of `bornPolarBasis hκ hR` at `p : ℤ × ℕ` equals `bornPolarMode κ R p.1 p.2`. -/
@[simp, grind =] theorem bornPolarBasis_apply {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (p : ℤ × ℕ) :
    bornPolarBasis hκ hR p = bornPolarMode κ R p.1 p.2 := by
  rw [bornPolarBasis_def, MeasureTheory.polarDiskHilbertBasis_apply, bornPolarMode_def]
  congr 1; ext j k; simp

/-- Expansion coefficient `c_{j, k} = ⟪bornPolarMode κ R j k, shiftScaleContrast R hR c q⟫_ℂ` of the
shifted and rescaled contrast `q(R(·) + c)` in `L²(B₁(0))`. -/
def contrastCoeff (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) (k : ℕ) : ℂ :=
  ⟪bornPolarMode κ R j k, shiftScaleContrast R hR c q⟫_ℂ

/-- Definitional formula for `contrastCoeff`. -/
theorem contrastCoeff_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) (k : ℕ) :
    contrastCoeff R hR c κ q j k = ⟪bornPolarMode κ R j k, shiftScaleContrast R hR c q⟫_ℂ := by rfl

/-- Identification of `contrastCoeff` with `HilbertBasis.repr` coordinates in `bornPolarBasis`. -/
@[simp, grind =] theorem contrastCoeff_eq_bornPolarBasis_repr {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) (k : ℕ) :
    (bornPolarBasis hκ hR).repr (shiftScaleContrast R hR c q) (j, k) =
      contrastCoeff R hR c κ q j k := by
  rw [HilbertBasis.repr_apply_apply, bornPolarBasis_apply, contrastCoeff_def]

/-- Angular frequency component `q_j = ∑'_{k : ℕ} c_{j, k} • \Psi_{j, k}` of `q(R(·) + c)` in
`L²(B₁(0))`. -/
def contrastAngularMode (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) :
    Lp ℂ 2 MeasureTheory.unitDiskMeasure :=
  ∑' k : ℕ, contrastCoeff R hR c κ q j k • bornPolarMode κ R j k

/-- Definitional formula for `contrastAngularMode`. -/
theorem contrastAngularMode_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) :
    contrastAngularMode R hR c κ q j =
      ∑' k : ℕ, contrastCoeff R hR c κ q j k • bornPolarMode κ R j k := by rfl

/-- Unconditional `L²(B₁(0))` Hilbert-basis expansion of `shiftScaleContrast R hR c q` over
`(j, k) ∈ ℤ × ℕ`. -/
theorem hasSum_contrastCoeff_bornPolarMode {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    HasSum (fun p : ℤ × ℕ ↦ contrastCoeff R hR c κ q p.1 p.2 • bornPolarMode κ R p.1 p.2)
      (shiftScaleContrast R hR c q) := by
  refine ((bornPolarBasis hκ hR).hasSum_repr (shiftScaleContrast R hR c q)).congr_fun fun p ↦ ?_
  rw [contrastCoeff_eq_bornPolarBasis_repr hκ hR c q p.1 p.2, bornPolarBasis_apply]

/-- Radial series convergence `∑_{k=0}^∞ c_{j, k} • \Psi_{j, k} = q_j` in `L²(B₁(0))` for each
`j`. -/
theorem hasSum_contrastCoeff_bornPolarMode_fiber {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) :
    HasSum (fun k : ℕ ↦ contrastCoeff R hR c κ q j k • bornPolarMode κ R j k)
      (contrastAngularMode R hR c κ q j) := by
  rw [contrastAngularMode_def]
  exact (((hasSum_contrastCoeff_bornPolarMode hκ hR c q).summable).comp_injective
    (Prod.mk_right_injective j)).hasSum

/-- Angular Fourier decomposition `∑_{j ∈ ℤ} q_j = q(R(·) + c)` in `L²(B₁(0))`. -/
theorem hasSum_contrastAngularMode {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    HasSum (fun j : ℤ ↦ contrastAngularMode R hR c κ q j) (shiftScaleContrast R hR c q) :=
  (hasSum_contrastCoeff_bornPolarMode hκ hR c q).prod_fiberwise
    (hasSum_contrastCoeff_bornPolarMode_fiber hκ hR c q)

/-- Infinite system-matrix expansion `a_{m, n} = ∑_{(j, k) ∈ ℤ × ℕ} b_{m, n}^{j, k} c_{j, k}` of
the Born forward map between the polar disk basis and the modulated circle Fourier basis. -/
theorem hasSum_systemMatrixEntry_mul_contrastCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    HasSum (fun p : ℤ × ℕ ↦ systemMatrixEntry κ R p.1 p.2 m n * contrastCoeff R hR c κ q p.1 p.2)
      (bornDataMatrix R c κ q m n) := by
  let L : Lp ℂ 2 unitDiskMeasure →L[ℂ] ℂ :=
    (bornDataMatrixCLM R c κ m n).comp (unshiftScaleContrast R hR c)
  have hsum := L.hasSum (hasSum_contrastCoeff_bornPolarMode hκ hR c q)
  have hrhs : L (shiftScaleContrast R hR c q) = bornDataMatrix R c κ q m n := by
    dsimp only [L]
    rw [ContinuousLinearMap.comp_apply, unshift_shift R hR c q, bornDataMatrixCLM_apply]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun p ↦ ?_
  dsimp only [L]
  rw [map_smul, ContinuousLinearMap.comp_apply, bornDataMatrixCLM_apply,
    bornDataMatrix_unshift_bornPolarMode, smul_eq_mul, mul_comm]

/-- Iterated infinite system-matrix expansion
`a_{m, n} = ∑_{j ∈ ℤ} ∑'_{k : ℕ} b_{m, n}^{j, k} c_{j, k}`. -/
theorem hasSum_tsum_systemMatrixEntry_mul_contrastCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    HasSum (fun j : ℤ ↦ ∑' k : ℕ, systemMatrixEntry κ R j k m n * contrastCoeff R hR c κ q j k)
      (bornDataMatrix R c κ q m n) := by
  have hjoint := hasSum_systemMatrixEntry_mul_contrastCoeff hκ hR c q m n
  exact hjoint.prod_fiberwise fun j ↦
    (hjoint.summable.comp_injective (Prod.mk_right_injective j)).hasSum

/-- Angular decoupling along the `(-j)`-th diagonal: for each `j, m : ℤ`,
`a_{m, m - j} = ∑_{k=0}^∞ b_{m, m - j}^{j, k} c_{j, k}`. -/
theorem hasSum_diag_systemMatrixEntry_mul_contrastCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j m : ℤ) :
    HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * contrastCoeff R hR c κ q j k)
      (bornDataMatrix R c κ q m (m - j)) := by
  refine ((Prod.mk_right_injective j).hasSum_iff ?_).mpr
    (hasSum_systemMatrixEntry_mul_contrastCoeff hκ hR c q m (m - j))
  rintro ⟨j', k⟩ hmem
  have hne : m - j ≠ m - j' := fun h ↦ hmem ⟨k, Prod.ext (by omega) rfl⟩
  rw [systemMatrixEntry_of_ne κ R j' k hne, zero_mul]

/-- The Born data matrix of the `j`-th angular frequency `q_j` coincides with `a_{m, m - j}` on the
`(-j)`-th diagonal `n = m - j` and vanishes on all other diagonals. -/
theorem bornDataMatrix_unshift_contrastAngularMode {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j m n : ℤ) :
    bornDataMatrix R c κ (unshiftScaleContrast R hR c (contrastAngularMode R hR c κ q j)) m n =
      if n = m - j then bornDataMatrix R c κ q m (m - j) else 0 := by
  let L : Lp ℂ 2 unitDiskMeasure →L[ℂ] ℂ :=
    (bornDataMatrixCLM R c κ m n).comp (unshiftScaleContrast R hR c)
  have hsum0 := L.hasSum (hasSum_contrastCoeff_bornPolarMode_fiber hκ hR c q j)
  have hrhs : L (contrastAngularMode R hR c κ q j) =
      bornDataMatrix R c κ (unshiftScaleContrast R hR c (contrastAngularMode R hR c κ q j))
        m n := by
    dsimp only [L]; rw [ContinuousLinearMap.comp_apply, bornDataMatrixCLM_apply]
  rw [hrhs] at hsum0
  have hsum : HasSum
      (fun k : ℕ ↦ systemMatrixEntry κ R j k m n * contrastCoeff R hR c κ q j k)
      (bornDataMatrix R c κ (unshiftScaleContrast R hR c (contrastAngularMode R hR c κ q j))
        m n) :=
    hsum0.congr_fun fun k ↦ by
      dsimp only [L]
      rw [map_smul, ContinuousLinearMap.comp_apply, bornDataMatrixCLM_apply,
        bornDataMatrix_unshift_bornPolarMode, smul_eq_mul, mul_comm]
  split_ifs with hn
  · subst hn; exact hsum.unique (hasSum_diag_systemMatrixEntry_mul_contrastCoeff hκ hR c q j m)
  · refine hsum.unique ?_
    convert hasSum_zero (α := ℂ) (β := ℕ) with k
    rw [systemMatrixEntry_of_ne κ R j k hn, zero_mul]

/-- Reciprocity redundancy reduction: for any data matrix `a` satisfying
`a (-(m - j)) (-m) = (-1)^j * a m (m - j)`, the decoupled diagonal system holds for all `m : ℤ` if
and only if it holds for `(j : ℝ) / 2 ≤ (m : ℝ)`. -/
theorem forall_diag_hasSum_iff_halfIntGe (κ R : ℝ) (j : ℤ) {a : ℤ → ℤ → ℂ}
    (ha : ∀ m : ℤ, a (-(m - j)) (-m) = (-1 : ℂ) ^ j * a m (m - j)) (c_seq : ℕ → ℂ) :
    (∀ m : ℤ, HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * c_seq k) (a m (m - j))) ↔
      ∀ m : ℤ, (j : ℝ) / 2 ≤ (m : ℝ) →
        HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * c_seq k) (a m (m - j)) := by
  refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
  by_cases hm : (j : ℝ) / 2 ≤ (m : ℝ)
  · exact h m hm
  · have hm' : (j : ℝ) / 2 ≤ ((-(m - j) : ℤ) : ℝ) := by push_cast; linarith
    have hrefl := (h (-(m - j)) hm').mul_left ((-1 : ℂ) ^ j)
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show j + j = 2 * j by omega, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hidx : (-(m - j) - j : ℤ) = -m := by omega
    rw [hidx, ha m, ← mul_assoc, hsign, one_mul] at hrefl
    refine hrefl.congr_fun fun k ↦ ?_
    rw [systemMatrixEntry_symm κ R j k m, ← mul_assoc, ← mul_assoc, hsign, one_mul]

/-- Under diagonal reciprocity `a (-(m - j)) (-m) = (-1)^j * a m (m - j)`, replacing `a m (m - j)`
by `noiseFilteredData a j m` leaves the `(-j)`-th diagonal equation unchanged. -/
theorem hasSum_diag_iff_noiseFilteredData (κ R : ℝ) (j : ℤ) {a : ℤ → ℤ → ℂ}
    (ha : ∀ m : ℤ, a (-(m - j)) (-m) = (-1 : ℂ) ^ j * a m (m - j)) (c_seq : ℕ → ℂ) (m : ℤ) :
    HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * c_seq k) (a m (m - j)) ↔
      HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * c_seq k)
        (noiseFilteredData a j m) := by
  have hfilt : noiseFilteredData a j m = a m (m - j) := by
    rw [noiseFilteredData_apply, show -m + j = -(m - j) by omega, ha m, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show j + j = 2 * j by omega, zpow_mul,
      show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    ring
  rw [hfilt]

/-! ### 3. Decoupled Lower-Triangular Systems and Forward-Substitution Reconstruction -/

/-- Zero-indexed expansion-coefficient vector `k ↦ c_{j, k}` for the `j`-th angular frequency. -/
def contrastModeVec (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) (k : ℕ) : ℂ :=
  contrastCoeff R hR c κ q j k

/-- Unapplied definitional formula for `contrastModeVec`. -/
theorem contrastModeVec_def (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) :
    contrastModeVec R hR c κ q j = contrastCoeff R hR c κ q j := by rfl

/-- Evaluation of `contrastModeVec` at `k : ℕ`. -/
@[simp, grind =] theorem contrastModeVec_apply (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) (k : ℕ) :
    contrastModeVec R hR c κ q j k = contrastCoeff R hR c κ q j k := by rfl

/-- Zero-indexed half-diagonal Born data vector `m ↦ a_{m + ⌈j / 2⌉, m - ⌊j / 2⌋}` for angular
frequency `j`. -/
def dataDiagVec (a : ℤ → ℤ → ℂ) (j : ℤ) (m : ℕ) : ℂ :=
  a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋)

/-- Unapplied definitional formula for `dataDiagVec`. -/
theorem dataDiagVec_def (a : ℤ → ℤ → ℂ) (j : ℤ) :
    dataDiagVec a j = fun m : ℕ ↦ a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) := by rfl

/-- Evaluation of `dataDiagVec` at `m : ℕ`. -/
@[simp, grind =] theorem dataDiagVec_apply (a : ℤ → ℤ → ℂ) (j : ℤ) (m : ℕ) :
    dataDiagVec a j m = a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) := by rfl

/-- Angularly decoupled finite lower-triangular relation
`a_{m, m - j} = ∑_{k=0}^{m - ⌈j / 2⌉} b_{m, m - j}^{j, k} c_{j, k}` for `⌈(j : ℝ) / 2⌉ ≤ m`. -/
theorem bornDataMatrix_diag_eq_sum_contrastCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) {m : ℤ} (hm : ⌈(j : ℝ) / 2⌉ ≤ m) :
    bornDataMatrix R c κ q m (m - j) =
      ∑ k ∈ Finset.range ((m - ⌈(j : ℝ) / 2⌉).toNat + 1),
        systemMatrixEntry κ R j k m (m - j) * contrastCoeff R hR c κ q j k :=
  (hasSum_diag_systemMatrixEntry_mul_contrastCoeff hκ hR c q j m).unique
    (hasSum_systemMatrixEntry_diag_mul κ R j hm (contrastCoeff R hR c κ q j))

/-- Row `m` of the lower-triangular system `F^j c^j = a^j` satisfied by `contrastCoeff`. -/
theorem sum_triangularSystemEntry_mul_contrastCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        triangularSystemEntry κ R j m k * contrastCoeff R hR c κ q j k =
      bornDataMatrix R c κ q ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) := by
  have hm : ⌈(j : ℝ) / 2⌉ ≤ (m : ℤ) + ⌈(j : ℝ) / 2⌉ := by omega
  have hdiag := bornDataMatrix_diag_eq_sum_contrastCoeff hκ hR c q j hm
  have hsub : ((m : ℤ) + ⌈(j : ℝ) / 2⌉) - j = (m : ℤ) - ⌊(j : ℝ) / 2⌋ := by
    have := ceil_half_add_floor_half j; omega
  have hlen : (((m : ℤ) + ⌈(j : ℝ) / 2⌉) - ⌈(j : ℝ) / 2⌉).toNat = m := by omega
  rw [hsub, hlen] at hdiag; rw [hdiag]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [triangularSystemEntry_eq_systemMatrixEntry]

/-- Infinite matrix-vector form `(F^j c^j)_m = a^j_m` over `k : ℕ` for each angular mode `j : ℤ`
and row index `m : ℕ`. -/
theorem hasSum_triangularSystemEntry_mul_contrastModeVec {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ triangularSystemEntry κ R j m k * contrastModeVec R hR c κ q j k)
      (dataDiagVec (bornDataMatrix R c κ q) j m) := by
  rw [dataDiagVec_apply, ← sum_triangularSystemEntry_mul_contrastCoeff hκ hR c q j m]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [triangularSystemEntry_of_gt κ R j (Nat.lt_of_succ_le hk), zero_mul]

/-- Exact reconstruction of every contrast expansion coefficient `c_{j, k}` from the Born far-field
data matrix `bornDataMatrix R c κ q` via `forwardSubstCoeff`. -/
theorem contrastCoeff_eq_forwardSubstCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) (k : ℕ) :
    contrastCoeff R hR c κ q j k =
      forwardSubstCoeff κ R (bornDataMatrix R c κ q) j k :=
  (forall_sum_triangularSystemEntry_eq_iff hκ hR (bornDataMatrix R c κ q) j
    (contrastCoeff R hR c κ q j)).mp
    (sum_triangularSystemEntry_mul_contrastCoeff hκ hR c q j) k

/-- Standalone forward-substitution recurrence computing `contrastCoeff R hR c κ q j k` from
`bornDataMatrix R c κ q` and the preceding coefficients `c_{j, i}` (`i < k`). -/
theorem contrastCoeff_rec {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R)))
    (j : ℤ) (k : ℕ) :
    contrastCoeff R hR c κ q j k =
      1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        (‖radialBasisUnnormed κ R j k‖ : ℂ)) *
        bornDataMatrix R c κ q ((k : ℤ) + ⌈(j : ℝ) / 2⌉) ((k : ℤ) - ⌊(j : ℝ) / 2⌋) -
      ∑ i ∈ Finset.range k,
        (⟪radialBasisNormed κ R j i, radialInitSeq κ R j k⟫_ℂ /
          (‖radialBasisUnnormed κ R j k‖ : ℂ)) * contrastCoeff R hR c κ q j i := by
  rw [contrastCoeff_eq_forwardSubstCoeff hκ hR c q j k, forwardSubstCoeff_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [contrastCoeff_eq_forwardSubstCoeff hκ hR c q j i]

/-- Initial value `c_{j, 0}` of the forward-substitution recurrence (empty sum at `k = 0`). -/
theorem contrastCoeff_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j : ℤ) :
    contrastCoeff R hR c κ q j 0 =
      1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        (‖radialBasisUnnormed κ R j 0‖ : ℂ)) *
        bornDataMatrix R c κ q ⌈(j : ℝ) / 2⌉ (-⌊(j : ℝ) / 2⌋) := by
  rw [contrastCoeff_eq_forwardSubstCoeff hκ hR c q j 0, forwardSubstCoeff_zero]

/-- Full `L²(B_R(c))` reconstruction of the unknown contrast `q` from `bornDataMatrix R c κ q`
via `forwardSubstCoeff`. -/
theorem hasSum_forwardSubstCoeff_unshift_bornPolarMode {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (c : EuclideanSpace ℝ (Fin 2)) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    HasSum (fun p : ℤ × ℕ ↦
      forwardSubstCoeff κ R (bornDataMatrix R c κ q) p.1 p.2 •
        unshiftScaleContrast R hR c (bornPolarMode κ R p.1 p.2)) q := by
  have hsum := (unshiftScaleContrast R hR c).hasSum (hasSum_contrastCoeff_bornPolarMode hκ hR c q)
  rw [unshift_shift R hR c q] at hsum
  refine hsum.congr_fun fun p ↦ ?_
  rw [map_smul, contrastCoeff_eq_forwardSubstCoeff hκ hR c q p.1 p.2]

/-! ### 4. Analytic Concentric-Disk Example and Intended-Domain Non-Vacuity -/

private theorem memLp_originDiscIndicator (r : ℝ) :
    MemLp ((Metric.ball (0 : E2) r).indicator fun _ ↦ (1 : ℂ)) 2
      (volume.restrict (Metric.ball (0 : E2) 1)) :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℂ)
    (Or.inr ((Measure.restrict_apply_le _ _).trans_lt Metric.isBounded_ball.measure_lt_top).ne)

/-- Characteristic contrast `χ_{B_r(0)}` of the concentric disk `Metric.ball 0 r` in `L²(B₁(0))`. -/
def originDiscContrast (r : ℝ) :
    Lp ℂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  (memLp_originDiscIndicator r).toLp ((Metric.ball (0 : E2) r).indicator fun _ ↦ (1 : ℂ))

/-- Almost-everywhere evaluation of `originDiscContrast r` on `B₁(0)`. -/
theorem coeFn_originDiscContrast (r : ℝ) :
    originDiscContrast r =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator fun _ ↦ (1 : ℂ) :=
  (memLp_originDiscIndicator r).coeFn_toLp

private theorem bornDataMatrix_originDiscContrast_of_ne (r κ : ℝ) {m n : ℤ} (hmn : m ≠ n) :
    bornDataMatrix 1 0 κ (originDiscContrast r) m n = 0 := by
  rw [bornDataMatrix_eq_integral_unitDisk 1 zero_lt_one]
  have hae_shift : shiftScaleContrast 1 zero_lt_one 0 (originDiscContrast r) =ᵐ[unitDiskMeasure]
      (Metric.ball (0 : E2) r).indicator fun _ ↦ (1 : ℂ) := by
    have h1 := coeFn_shiftScaleContrast 1 zero_lt_one 0 (originDiscContrast r)
    have h2 : ∀ᵐ y ∂unitDiskMeasure, originDiscContrast r y =
        (Metric.ball (0 : E2) r).indicator (fun _ ↦ (1 : ℂ)) y := by
      rw [unitDiskMeasure_def]; exact coeFn_originDiscContrast r
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, one_smul, add_zero, hy2]
  let h : E2 → ℂ := fun y ↦ star (planarAngularMode (m - n) y) *
    (Real.besselJ (m : ℝ) (κ * 1 * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * 1 * ‖y‖) : ℂ)
  let g : E2 → ℂ := fun y ↦ ((Metric.ball (0 : E2) r).indicator (fun _ ↦ (1 : ℂ)) y) * h y
  have hae_g : (fun y ↦ shiftScaleContrast 1 zero_lt_one 0 (originDiscContrast r) y *
      star (planarAngularMode (m - n) y) * (Real.besselJ (m : ℝ) (κ * 1 * ‖y‖) : ℂ) *
      (Real.besselJ (n : ℝ) (κ * 1 * ‖y‖) : ℂ)) =ᵐ[unitDiskMeasure] g :=
    hae_shift.mono fun y hy ↦ by dsimp only [g, h]; rw [hy]; ring
  have hg_int : Integrable g unitDiskMeasure := by
    refine (integrable_const (Real.sqrt (2 * Real.pi))⁻¹).mono'
      (((measurable_const.indicator measurableSet_ball).mul
        (measurable_star_planarAngularMode_mul_bessel κ 1 m n)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [g]; rw [norm_mul]
    have hind : ‖(Metric.ball (0 : E2) r).indicator (fun _ ↦ (1 : ℂ)) y‖ ≤ 1 := by
      by_cases hy : y ∈ Metric.ball (0 : E2) r <;> simp [hy]
    exact (mul_le_mul hind (norm_star_planarAngularMode_mul_bessel_le κ 1 m n y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [integral_congr_ae hae_g, integral_unitDiskMeasure_eq_radial_circle hg_int]
  have hslice : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∫ u, g (ρ • (u : E2)) ∂unitCircleMeasure = 0 := by
    intro ρ hρ
    let radialFactor : ℂ := (if ρ < r then (1 : ℂ) else 0) *
      (Real.besselJ (m : ℝ) (κ * 1 * ρ) : ℂ) * (Real.besselJ (n : ℝ) (κ * 1 * ρ) : ℂ) *
      (Real.sqrt (2 * Real.pi) : ℂ)
    have hpt (u : S1) : g (ρ • (u : E2)) =
        (conj (circleFourierFun (m - n) u) * circleFourierFun 0 u) * radialFactor := by
      have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hnorm : ‖ρ • (u : E2)‖ = ρ := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ.1.le]
      have hmem : ρ • (u : E2) ∈ Metric.ball (0 : E2) r ↔ ρ < r := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]
      have h0 : circleFourierFun 0 u * (Real.sqrt (2 * Real.pi) : ℂ) = 1 := by
        rw [circleFourierFun_def, planarAngularMode_def, Int.cast_zero, mul_zero, zero_mul,
          Complex.exp_zero, one_div,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))]
      dsimp only [g, h, radialFactor]
      rw [hnorm, planarAngularMode_smul_of_pos (m - n) hρ.1, ← circleFourierFun_def,
        RCLike.star_def]
      by_cases hρr : ρ < r
      · rw [Set.indicator_of_mem (hmem.mpr hρr), ite_eq_left_iff.mpr fun h' ↦ (h' hρr).elim]
        linear_combination (conj (circleFourierFun (m - n) u) *
          (Real.besselJ (m : ℝ) (κ * 1 * ρ) : ℂ) *
          (Real.besselJ (n : ℝ) (κ * 1 * ρ) : ℂ)) * (-h0)
      · rw [Set.indicator_of_notMem (hmem.not.mpr hρr),
          ite_eq_right_iff.mpr fun h' ↦ (hρr h').elim]
        ring
    simp_rw [hpt]
    rw [integral_mul_const, integral_conj_circleFourierFun_mul',
      ite_eq_right_iff.mpr fun h' ↦ (sub_ne_zero.mpr hmn h').elim, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by rw [hslice ρ hρ]]
  simp

/-- Diagonal `L²(B_r(0))` Bessel-integral formula for the Born data matrix of `originDiscContrast r`
when `r ≤ 1`. -/
theorem bornDataMatrix_originDiscContrast_eq_setIntegral {r : ℝ} (hr₁ : r ≤ 1)
    (κ : ℝ) (m n : ℤ) :
    bornDataMatrix 1 0 κ (originDiscContrast r) m n =
      if m = n then
        2 * Real.pi * (κ : ℂ) ^ 2 *
          ((∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            (Real.besselJ (m : ℝ) (κ * ‖y‖)) ^ 2 : ℝ) : ℂ)
      else 0 := by
  split_ifs with hmn
  · subst hmn
    rw [bornDataMatrix_eq_integral_ball_arg]
    simp only [sub_self, zpow_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      add_zero]
    congr 1
    have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : E2) 1)),
        originDiscContrast r y * (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
          (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) =
        (Metric.ball (0 : E2) r).indicator
          (fun y ↦ (((Real.besselJ (m : ℝ) (κ * ‖y‖)) ^ 2 : ℝ) : ℂ)) y := by
      filter_upwards [coeFn_originDiscContrast r] with y hy
      rw [hy]
      by_cases hyr : y ∈ Metric.ball (0 : E2) r <;> simp [hyr, sq]
    rw [integral_congr_ae hae, integral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_self_of_subset_left (Metric.ball_subset_ball hr₁)]
    exact Complex.ofRealLI.integral_comp_comm (fun x : E2 ↦ (Real.besselJ (m : ℝ) (κ * ‖x‖)) ^ 2)
  · exact bornDataMatrix_originDiscContrast_of_ne r κ hmn

/-- Rescaled `L²(B_{κ r}(0))` Bessel-integral formula for the Born data matrix of
`originDiscContrast r` when `0 < κ`, `0 ≤ r`, and `r ≤ 1`. -/
theorem bornDataMatrix_originDiscContrast_eq_rescaled_setIntegral {κ r : ℝ} (hκ : 0 < κ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (m n : ℤ) :
    bornDataMatrix 1 0 κ (originDiscContrast r) m n =
      if m = n then
        2 * Real.pi *
          ((∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (κ * r),
            (Real.besselJ (m : ℝ) ‖z‖) ^ 2 : ℝ) : ℂ)
      else 0 := by
  rw [bornDataMatrix_originDiscContrast_eq_setIntegral hr₁ κ m n]
  split_ifs with hmn
  · rw [← Real.mul_sq_setIntegral_ball_besselJ_int_sq m hκ hr₀]; push_cast; ring
  · rfl

/-- Closed-form Lommel representation of the Born data matrix of `originDiscContrast r` when
`0 ≤ r` and `r ≤ 1`. -/
theorem bornDataMatrix_originDiscContrast {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (κ : ℝ) (m n : ℤ) :
    bornDataMatrix 1 0 κ (originDiscContrast r) m n =
      if m = n then
        2 * (Real.pi : ℂ) ^ 2 * ((κ * r : ℝ) : ℂ) ^ 2 *
          (((Real.besselJ (m : ℝ) (κ * r)) ^ 2 -
            Real.besselJ ((m - 1 : ℤ) : ℝ) (κ * r) *
              Real.besselJ ((m + 1 : ℤ) : ℝ) (κ * r) : ℝ) : ℂ)
      else 0 := by
  rw [bornDataMatrix_originDiscContrast_eq_setIntegral hr₁ κ m n]
  split_ifs with hmn
  · rw [Real.setIntegral_ball_besselJ_int_sq m κ hr₀]; push_cast; ring
  · rfl

/-- Explicit half-diagonal Born data vector `dataDiagVec` for `originDiscContrast r`: nonzero only
for angular frequency `j = 0`, where it is given by Lommel differences of Bessel functions. -/
theorem dataDiagVec_originDiscContrast {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (κ : ℝ) (j : ℤ) (m : ℕ) :
    dataDiagVec (bornDataMatrix 1 0 κ (originDiscContrast r)) j m =
      if j = 0 then
        2 * (Real.pi : ℂ) ^ 2 * ((κ * r : ℝ) : ℂ) ^ 2 *
          (((Real.besselJ (m : ℝ) (κ * r)) ^ 2 -
            Real.besselJ (((m : ℤ) - 1 : ℤ) : ℝ) (κ * r) *
              Real.besselJ (((m : ℤ) + 1 : ℤ) : ℝ) (κ * r) : ℝ) : ℂ)
      else 0 := by
  rw [dataDiagVec_apply, bornDataMatrix_originDiscContrast hr₀ hr₁]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : (m : ℤ) + ⌈(j : ℝ) / 2⌉ ≠ (m : ℤ) - ⌊(j : ℝ) / 2⌋ := fun heq ↦ by
      have := ceil_half_add_floor_half j; exact hj (by omega)
    simp [hj, hne]

/-- For `0 < κ`, `0 ≤ r`, `r ≤ 1`, and every nonzero angular frequency `j ≠ 0`, all expansion
coefficients `contrastCoeff 1 zero_lt_one 0 κ (originDiscContrast r) j k` vanish. -/
theorem contrastCoeff_originDiscContrast_of_ne_zero {κ r : ℝ} (hκ : 0 < κ) (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) {j : ℤ} (hj : j ≠ 0) (k : ℕ) :
    contrastCoeff 1 zero_lt_one 0 κ (originDiscContrast r) j k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rw [contrastCoeff_rec hκ zero_lt_one 0 (originDiscContrast r) j n]
    have ha := dataDiagVec_originDiscContrast hr₀ hr₁ κ j n
    rw [dataDiagVec_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim] at ha
    have hsum : ∑ i ∈ Finset.range n,
        (⟪radialBasisNormed κ 1 j i, radialInitSeq κ 1 j n⟫_ℂ /
          (‖radialBasisUnnormed κ 1 j n‖ : ℂ)) *
          contrastCoeff 1 zero_lt_one 0 κ (originDiscContrast r) j i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), mul_zero]
    rw [ha, mul_zero, hsum, sub_zero]

/-- Intended-domain joint non-vacuity witness: for `0 < κ` and `0 < r < 1`, `originDiscContrast r`
is nonzero in `L²(B₁(0))` and has at least one nonzero radial coefficient in the `j = 0` system. -/
theorem originDiscContrast_ne_zero_and_exists_coeff_ne_zero {κ r : ℝ} (hκ : 0 < κ)
    (hr₀ : 0 < r) (hr₁ : r < 1) :
    originDiscContrast r ≠ 0 ∧
      ∃ k : ℕ, contrastCoeff 1 zero_lt_one 0 κ (originDiscContrast r) 0 k ≠ 0 := by
  have hne : originDiscContrast r ≠ 0 := by
    intro h0
    have hint_zero : ∫ y in Metric.ball (0 : E2) 1, originDiscContrast r y = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [h0 ▸ Lp.coeFn_zero ℂ 2 (volume.restrict (Metric.ball (0 : E2) 1))]
        with y hy
      exact hy
    have hint_pos : ∫ y in Metric.ball (0 : E2) 1, originDiscContrast r y =
        (volume.real (Metric.ball (0 : E2) r) : ℂ) := by
      rw [integral_congr_ae (coeFn_originDiscContrast r), integral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball,
        Set.inter_eq_self_of_subset_left (Metric.ball_subset_ball hr₁.le), setIntegral_const,
        Complex.real_smul, mul_one]
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E2) r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E2) hr₀).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    exact hvol_pos.ne' (Complex.ofReal_eq_zero.mp (hint_pos.symm.trans hint_zero))
  refine ⟨hne, ?_⟩
  by_contra h_all
  have hcoeff_zero : ∀ p : ℤ × ℕ,
      contrastCoeff 1 zero_lt_one 0 κ (originDiscContrast r) p.1 p.2 = 0 := by
    rintro ⟨j, k⟩
    by_cases hj : j = 0
    · subst hj; exact not_ne_iff.mp fun hne_k ↦ h_all ⟨k, hne_k⟩
    · exact contrastCoeff_originDiscContrast_of_ne_zero hκ hr₀.le hr₁.le hj k
  have hshift_zero : shiftScaleContrast 1 zero_lt_one 0 (originDiscContrast r) = 0 :=
    (hasSum_contrastCoeff_bornPolarMode hκ zero_lt_one 0 (originDiscContrast r)).unique
      (by simp [hcoeff_zero])
  exact hne (shiftScaleContrast_injective 1 zero_lt_one 0
    (hshift_zero.trans (map_zero _).symm))

end Papers.arxiv_2606_05977

end
