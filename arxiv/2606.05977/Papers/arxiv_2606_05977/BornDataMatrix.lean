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

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2606_05977.BornForward

import PaperLib.Analysis.Fourier.LommelIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine Disk Contrast Rescaling, Modulated Fourier Data Matrix, and Reciprocity

Formalizes the affine contrast rescaling equivalence $L^2(B_R(c)) \simeq L^2(B_1(0))$, the matrix
representation $(a_{m,n})_{m,n \in \mathbb{Z}}$ of the Born far-field operator in the
phase-modulated circle Fourier basis via the 2D Jacobi–Anger expansion, continuous linearity of
each matrix functional $q \mapsto a_{m,n}(q)$, diagonal reciprocity symmetry, and reciprocity
noise-filtering averages under standard Lean axioms.

## Main declarations

- `shiftScaleContrast`, `unshiftScaleContrast`, `shiftScaleContrastEquiv`
- `bornDataMatrix`, `bornDataMatrixCLM`, `bornDataMatrix_eq_hilbertSchmidtRepr`,
  `bornDataMatrix_eq_integral_ball_arg`, `bornDataMatrix_eq_integral_ball`,
  `bornDataMatrix_eq_integral_unitDisk`
- `bornDataMatrix_symm`, `noiseFilteredData`, `noiseFilteredData_bornDataMatrix`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Subsection 2.1, Eqs. `(2.1)`–`(2.2)` (`\label{eq:exp_coeff_FF}`, `\label{eq:forward}`):
    `shiftScaleContrast`, `unshiftScaleContrast`, `shiftScaleContrastEquiv`, `bornDataMatrix`,
    `bornDataMatrixCLM`, `bornDataMatrix_eq_hilbertSchmidtRepr`,
    `bornDataMatrix_eq_integral_ball_arg`, `bornDataMatrix_eq_integral_ball`,
    `bornDataMatrix_eq_integral_unitDisk`.
  - Subsection 2.1, Remark 2.1(ii), Eqs. `(2.8)` and `(2.10)` (`\label{rem:propertiesLS}`,
    `\label{eq:a_symmetry}`, `\label{eq:noise_filt}`): `bornDataMatrix_symm`, `noiseFilteredData`,
    `noiseFilteredData_bornDataMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_05977

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private theorem norm_bornPhase_eq_one (κ : ℝ) (ξ y : E2) :
    ‖Complex.exp (-Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (κ : ℂ) * (⟪ξ, y⟫_ℝ : ℂ) =
    ((-κ * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-! ### 5. Affine Disk Contrast Rescaling, Modulated Fourier Data Matrix, and Reciprocity -/

private def diskAffine (R : ℝ) (c y : E2) : E2 := R • y + c

private theorem measurePreserving_add_ball (c : E2) (R : ℝ) :
    MeasurePreserving (· + c) (volume.restrict (Metric.ball (0 : E2) R))
      (volume.restrict (Metric.ball c R)) := by
  refine ⟨measurable_add_const c, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply (measurable_add_const c) ht,
    Measure.restrict_apply (measurable_add_const c ht), Measure.restrict_apply ht]
  conv_rhs =>
    rw [← (measurePreserving_add_right volume c).map_eq,
      Measure.map_apply (measurable_add_const c) (ht.inter measurableSet_ball), preimage_inter]
  exact congrArg (volume : Set E2 → ℝ≥0∞) (by ext y; simp [dist_eq_norm])

private theorem map_diskAffine_restrict_ball {R : ℝ} (hR : 0 < R) (c : E2) :
    Measure.map (diskAffine R c) unitDiskMeasure =
      ENNReal.ofReal (R⁻¹ ^ 2) • volume.restrict (Metric.ball c R) := by
  have hvol : Measure.map (diskAffine R c) (volume : Measure E2) =
      ENNReal.ofReal (R⁻¹ ^ 2) • volume := by
    have hcomp : diskAffine R c = (· + c) ∘ (R • ·) := rfl
    rw [hcomp, ← Measure.map_map (measurable_add_const c) (measurable_const_smul R),
      Measure.map_addHaar_smul volume hR.ne',
      Measure.map_smul _ (measurable_add_const c).aemeasurable,
      (measurePreserving_add_right volume c).map_eq, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hR)), inv_pow]
  have hinj : Function.Injective (diskAffine R c) := fun y₁ y₂ h ↦ by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using congrArg (R⁻¹ • ·) (add_right_cancel h)
  have himg : diskAffine R c '' Metric.ball (0 : E2) 1 = Metric.ball c R := by
    ext z; simp only [mem_image, mem_ball, dist_zero_right, diskAffine]
    refine ⟨?_, fun hz ↦ ⟨R⁻¹ • (z - c), ?_, by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR hy
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm]
      exact (inv_mul_lt_iff₀ hR).mpr (by simpa [mul_comm] using hz)
  have hmeas : Measurable (diskAffine R c) := by unfold diskAffine; fun_prop
  rw [unitDiskMeasure_def]
  ext t ht
  rw [Measure.map_apply hmeas ht, Measure.restrict_apply (hmeas ht), smul_apply,
    Measure.restrict_apply ht, ← himg, ← smul_apply, ← hvol,
    Measure.map_apply hmeas (ht.inter (by rw [himg]; exact measurableSet_ball)),
    preimage_inter, preimage_image_eq _ hinj]

private theorem measurePreserving_diskAffine {R : ℝ} (hR : 0 < R) (c : E2) :
    MeasurePreserving (diskAffine R c) (ENNReal.ofReal (R ^ 2) • unitDiskMeasure)
      (volume.restrict (Metric.ball c R)) := by
  have hmeas : Measurable (diskAffine R c) := by unfold diskAffine; fun_prop
  refine ⟨hmeas, ?_⟩
  rw [Measure.map_smul _ hmeas.aemeasurable, map_diskAffine_restrict_ball hR c, smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg R), inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'),
    ENNReal.ofReal_one, one_smul]

private theorem measurePreserving_diskAffineInv {R : ℝ} (hR : 0 < R) (c : E2) :
    MeasurePreserving (fun z : E2 ↦ R⁻¹ • (z - c))
      (ENNReal.ofReal (R⁻¹ ^ 2) • volume.restrict (Metric.ball c R)) unitDiskMeasure := by
  have hmp := measurePreserving_diskAffine hR c
  have hmeas : Measurable (fun z : E2 ↦ R⁻¹ • (z - c)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  rw [← hmp.map_eq, Measure.map_smul _ hmeas.aemeasurable, Measure.map_map hmeas hmp.measurable,
    show ((fun z : E2 ↦ R⁻¹ • (z - c)) ∘ diskAffine R c) = id by
      ext y; simp [diskAffine, smul_smul, inv_mul_cancel₀ hR.ne'],
    Measure.map_id, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne'), ENNReal.ofReal_one, one_smul]

private theorem memLp_of_measurePreserving_smul {μ ν : Measure E2} {Φ : E2 → E2} {s : ℝ}
    (hs : 0 < s) (hmp : MeasurePreserving Φ (ENNReal.ofReal (s ^ 2) • μ) ν) (q : Lp ℂ 2 ν) :
    QuasiMeasurePreserving Φ μ ν ∧ MemLp (fun y ↦ q (Φ y)) 2 μ ∧
      eLpNorm (fun y ↦ q (Φ y)) 2 μ = ENNReal.ofReal s⁻¹ * eLpNorm q 2 ν := by
  have hmap : Measure.map Φ μ = ENNReal.ofReal (s⁻¹ ^ 2) • ν := by
    rw [← hmp.map_eq, Measure.map_smul _ hmp.measurable.aemeasurable, smul_smul,
      ← ENNReal.ofReal_mul (by positivity),
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), ENNReal.ofReal_one, one_smul]
  have hqmp : QuasiMeasurePreserving Φ μ ν :=
    ⟨hmp.measurable.aemeasurable, hmap ▸ Measure.smul_absolutelyContinuous⟩
  have haesm : AEStronglyMeasurable (fun y ↦ q (Φ y)) μ :=
    (Lp.aestronglyMeasurable q).comp_quasiMeasurePreserving hqmp
  have heq := eLpNorm_comp_measurePreserving (p := 2) (Lp.aestronglyMeasurable q) hmp
  change eLpNorm (fun y ↦ q (Φ y)) 2 (ENNReal.ofReal (s ^ 2) • μ) = eLpNorm q 2 ν at heq
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ haesm, smul_eq_mul,
    show ENNReal.ofReal (s ^ 2) ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal s by
      have h12 : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
      rw [h12, ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hs), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hs.le]] at heq
  have hnorm : eLpNorm (fun y ↦ q (Φ y)) 2 μ = ENNReal.ofReal s⁻¹ * eLpNorm q 2 ν := by
    rw [← heq, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul]
  exact ⟨hqmp, memLp_iff.mpr (hnorm.symm ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Lp.eLpNorm_lt_top q)), hnorm⟩

private def compScaleCLM {μ ν : Measure E2} {Φ : E2 → E2} {s : ℝ} (hs : 0 < s)
    (hmp : MeasurePreserving Φ (ENNReal.ofReal (s ^ 2) • μ) ν) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (memLp_of_measurePreserving_smul hs hmp q).2.1.toLp (fun y ↦ q (Φ y))
      map_add' := fun q₁ q₂ ↦ Lp.ext <| by
        have hqmp := (memLp_of_measurePreserving_smul hs hmp q₁).1
        filter_upwards [(memLp_of_measurePreserving_smul hs hmp (q₁ + q₂)).2.1.coeFn_toLp,
          Lp.coeFn_add ((memLp_of_measurePreserving_smul hs hmp q₁).2.1.toLp _)
            ((memLp_of_measurePreserving_smul hs hmp q₂).2.1.toLp _),
          (memLp_of_measurePreserving_smul hs hmp q₁).2.1.coeFn_toLp,
          (memLp_of_measurePreserving_smul hs hmp q₂).2.1.coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_add q₁ q₂)] with y h12 hadd h1 h2 hcomp
        simp only [Function.comp_apply, Pi.add_apply] at hcomp
        rw [h12, hadd, Pi.add_apply, h1, h2, hcomp]
      map_smul' := fun α q ↦ Lp.ext <| by
        have hqmp := (memLp_of_measurePreserving_smul hs hmp q).1
        filter_upwards [(memLp_of_measurePreserving_smul hs hmp (α • q)).2.1.coeFn_toLp,
          Lp.coeFn_smul α ((memLp_of_measurePreserving_smul hs hmp q).2.1.toLp _),
          (memLp_of_measurePreserving_smul hs hmp q).2.1.coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_smul α q)] with y hsm hsm' hq hcomp
        simp only [Function.comp_apply, Pi.smul_apply] at hcomp
        rw [RingHom.id_apply, hsm, hsm', Pi.smul_apply, hq, hcomp] }
    s⁻¹ fun q ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, (memLp_of_measurePreserving_smul hs hmp q).2.2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), ← Lp.norm_def]

/-- Bounded linear operator $q \mapsto q(R(\cdot) + c)$ from $L^2(B_R(c))$ to $L^2(B_1(0))$. -/
def shiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) :
    Lp ℂ 2 (volume.restrict (Metric.ball c R)) →L[ℂ] Lp ℂ 2 MeasureTheory.unitDiskMeasure :=
  compScaleCLM hR (measurePreserving_diskAffine hR c)

/-- Almost-everywhere evaluation of `shiftScaleContrast R hR c q` on $B_1(0)$. -/
theorem coeFn_shiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    shiftScaleContrast R hR c q =ᵐ[MeasureTheory.unitDiskMeasure] fun y ↦ q (R • y + c) :=
  (memLp_of_measurePreserving_smul hR (measurePreserving_diskAffine hR c) q).2.1.coeFn_toLp

/-- Exact norm scaling `‖shiftScaleContrast R hR c q‖ = R⁻¹ * ‖q‖`. -/
@[simp, grind =]
theorem norm_shiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    ‖shiftScaleContrast R hR c q‖ = R⁻¹ * ‖q‖ := by
  change ‖(memLp_of_measurePreserving_smul hR (measurePreserving_diskAffine hR c) q).2.1.toLp _‖ =
    R⁻¹ * ‖q‖
  rw [Lp.norm_toLp, (memLp_of_measurePreserving_smul hR (measurePreserving_diskAffine hR c) q).2.2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le), ← Lp.norm_def]

/-- Injectivity of `shiftScaleContrast R hR c` for $R > 0$. -/
theorem shiftScaleContrast_injective (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (shiftScaleContrast R hR c) := fun q₁ q₂ h12 ↦ by
  have h0 : R⁻¹ * ‖q₁ - q₂‖ = 0 := by
    rw [← norm_shiftScaleContrast R hR c, map_sub, h12, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hR.ne')))

/-- Inverse bounded linear operator $f \mapsto f(R^{-1}(\cdot - c))$ from $L^2(B_1(0))$ to
$L^2(B_R(c))$. -/
def unshiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) :
    Lp ℂ 2 MeasureTheory.unitDiskMeasure →L[ℂ] Lp ℂ 2 (volume.restrict (Metric.ball c R)) :=
  compScaleCLM (inv_pos.mpr hR) (measurePreserving_diskAffineInv hR c)

/-- Almost-everywhere evaluation of `unshiftScaleContrast R hR c f` on $B_R(c)$. -/
theorem coeFn_unshiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (f : Lp ℂ 2 MeasureTheory.unitDiskMeasure) :
    unshiftScaleContrast R hR c f =ᵐ[volume.restrict (Metric.ball c R)]
      fun z ↦ f (R⁻¹ • (z - c)) :=
  (memLp_of_measurePreserving_smul (inv_pos.mpr hR)
    (measurePreserving_diskAffineInv hR c) f).2.1.coeFn_toLp

/-- Exact norm scaling `‖unshiftScaleContrast R hR c f‖ = R * ‖f‖`. -/
@[simp, grind =]
theorem norm_unshiftScaleContrast (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (f : Lp ℂ 2 MeasureTheory.unitDiskMeasure) :
    ‖unshiftScaleContrast R hR c f‖ = R * ‖f‖ := by
  change ‖(memLp_of_measurePreserving_smul (inv_pos.mpr hR)
    (measurePreserving_diskAffineInv hR c) f).2.1.toLp _‖ = R * ‖f‖
  rw [Lp.norm_toLp, (memLp_of_measurePreserving_smul (inv_pos.mpr hR)
    (measurePreserving_diskAffineInv hR c) f).2.2, inv_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hR.le, ← Lp.norm_def]

/-- Continuous linear equivalence between $L^2(B_R(c))$ and $L^2(B_1(0))$ induced by
`shiftScaleContrast` and `unshiftScaleContrast`. -/
def shiftScaleContrastEquiv (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2)) :
    Lp ℂ 2 (volume.restrict (Metric.ball c R)) ≃L[ℂ] Lp ℂ 2 MeasureTheory.unitDiskMeasure :=
  ContinuousLinearEquiv.equivOfInverse (shiftScaleContrast R hR c) (unshiftScaleContrast R hR c)
    (fun q ↦ Lp.ext <| by
      have hqmp := (memLp_of_measurePreserving_smul (inv_pos.mpr hR)
        (measurePreserving_diskAffineInv hR c) (shiftScaleContrast R hR c q)).1
      filter_upwards [coeFn_unshiftScaleContrast R hR c (shiftScaleContrast R hR c q),
        hqmp.ae_eq_comp (coeFn_shiftScaleContrast R hR c q)] with z hz hcomp
      simp only [Function.comp_apply] at hcomp
      rw [hz, hcomp]; simp [smul_smul, mul_inv_cancel₀ hR.ne'])
    (fun f ↦ Lp.ext <| by
      have hqmp := (memLp_of_measurePreserving_smul hR (measurePreserving_diskAffine hR c)
        (unshiftScaleContrast R hR c f)).1
      filter_upwards [coeFn_shiftScaleContrast R hR c (unshiftScaleContrast R hR c f),
        hqmp.ae_eq_comp (coeFn_unshiftScaleContrast R hR c f)] with y hy hcomp
      simp only [Function.comp_apply, diskAffine] at hcomp
      rw [hy, hcomp]; simp [smul_smul, inv_mul_cancel₀ hR.ne'])

/-- Evaluation of `shiftScaleContrastEquiv` agrees with `shiftScaleContrast`. -/
@[simp, grind =]
theorem shiftScaleContrastEquiv_apply (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    shiftScaleContrastEquiv R hR c q = shiftScaleContrast R hR c q := by rfl

/-- Inverse evaluation of `shiftScaleContrastEquiv` agrees with `unshiftScaleContrast`. -/
@[simp, grind =]
theorem shiftScaleContrastEquiv_symm_apply (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (f : Lp ℂ 2 MeasureTheory.unitDiskMeasure) :
    (shiftScaleContrastEquiv R hR c).symm f = unshiftScaleContrast R hR c f := by rfl

/-- Matrix coefficients $a_{m, n}$ of the Born far-field operator on $B_R(c)$ in the
phase-modulated circle Fourier basis. -/
def bornDataMatrix (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) : ℂ :=
  ⟪MeasureTheory.modulatedCircleFourierBasis κ c m,
    (bornForwardMap (Metric.ball c R) Metric.isBounded_ball.measure_lt_top.ne κ
      q).toContinuousLinearMap (MeasureTheory.modulatedCircleFourierBasis κ c n)⟫_ℂ

/-- Definitional formula for `bornDataMatrix`. -/
theorem bornDataMatrix_def (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    bornDataMatrix R c κ q m n =
      ⟪MeasureTheory.modulatedCircleFourierBasis κ c m,
        (bornForwardMap (Metric.ball c R) Metric.isBounded_ball.measure_lt_top.ne κ
          q).toContinuousLinearMap (MeasureTheory.modulatedCircleFourierBasis κ c n)⟫_ℂ := by rfl

/-- Identification of `bornDataMatrix` with Hilbert–Schmidt rank-one basis coordinates. -/
theorem bornDataMatrix_eq_hilbertSchmidtRepr (R : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    bornDataMatrix R c κ q m n =
      (HilbertBasis.hilbertSchmidtRankOne (MeasureTheory.modulatedCircleFourierBasis κ c)
        (MeasureTheory.modulatedCircleFourierBasis κ c)).repr
        (bornForwardMap (Metric.ball c R) Metric.isBounded_ball.measure_lt_top.ne κ q) (m, n) := by
  rw [HilbertBasis.hilbertSchmidtRankOne_repr_apply, bornDataMatrix_def]

private theorem integral_conj_circleFourierFun_mul (a b : ℤ) :
    ∫ u, conj (circleFourierFun a u) * circleFourierFun b u ∂unitCircleMeasure =
      if a = b then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp circleFourierBasis.orthonormal a b, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_circleFourierBasis a, coeFn_circleFourierBasis b] with u ha hb
  rw [RCLike.inner_apply, ha, hb, mul_comm]

private theorem integral_modulatedFourier_planeWave (κ : ℝ) (c y : E2) (m n : ℤ) :
    (∫ xhat, ∫ d, conj (modulatedCircleFourierFun κ c m xhat) *
        modulatedCircleFourierFun κ c n d *
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ))
      ∂unitCircleMeasure ∂unitCircleMeasure) =
      2 * Real.pi * Complex.I ^ (n - m) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) := by
  have hcancel (xhat d : S1) :
      conj (modulatedCircleFourierFun κ c m xhat) * modulatedCircleFourierFun κ c n d *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ)) =
        conj (circleFourierFun m xhat) * circleFourierFun n d *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ)) := by
    rw [modulatedCircleFourierFun_def, modulatedCircleFourierFun_def, map_mul, ← Complex.exp_conj]
    have hexp : conj (-Complex.I * (κ : ℂ) * (⟪c, (xhat : E2)⟫_ℝ : ℂ)) +
          (-Complex.I * (κ : ℂ) * (⟪c, (d : E2)⟫_ℝ : ℂ)) +
          (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ)) =
        -Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ) := by
      rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm (xhat : E2) c,
        real_inner_comm (d : E2) c]; simp; ring
    calc
      (Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (xhat : E2)⟫_ℝ : ℂ))) *
            conj (circleFourierFun m xhat)) *
          (Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (d : E2)⟫_ℝ : ℂ)) * circleFourierFun n d) *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ))
        = conj (circleFourierFun m xhat) * circleFourierFun n d *
            (Complex.exp (conj (-Complex.I * (κ : ℂ) * (⟪c, (xhat : E2)⟫_ℝ : ℂ))) *
              Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (d : E2)⟫_ℝ : ℂ)) *
              Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ))) := by
          ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, hexp]
  simp_rw [hcancel]
  let μ₂ := unitCircleMeasure.prod unitCircleMeasure
  let g : S1 × S1 → ℂ := fun z ↦ conj (circleFourierFun m z.1) * circleFourierFun n z.2 *
    Complex.exp (-Complex.I * (κ : ℂ) * (⟪(z.1 : E2) - (z.2 : E2), y⟫_ℝ : ℂ))
  rw [← integral_prod g ((Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _) : Integrable g μ₂))]
  let coeff (p : ℤ × ℤ) : ℂ :=
    2 * Real.pi * Complex.I ^ (p.2 - p.1) *
      Complex.exp (Complex.I * ((p.2 - p.1 : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
      (Real.besselJ (p.1 : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (p.2 : ℝ) (κ * ‖y‖) : ℂ)
  let F (p : ℤ × ℤ) (z : S1 × S1) : ℂ :=
    (coeff p * (conj (circleFourierFun m z.1) * circleFourierFun p.1 z.1)) *
      (conj (circleFourierFun p.2 z.2) * circleFourierFun n z.2)
  have hsqrt2 : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) = 2 * Real.pi := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  have hpt (z : S1 × S1) : HasSum (fun p : ℤ × ℤ ↦ F p z) (g z) := by
    refine ((Complex.hasSum_planeWave_diff_jacobiAnger κ (mem_sphere_zero_iff_norm.mp z.1.2)
      (mem_sphere_zero_iff_norm.mp z.2.2) y).mul_left
      (conj (circleFourierFun m z.1) * circleFourierFun n z.2)).congr_fun fun p ↦ ?_
    have hz_pow (q_idx : ℤ) (u : S1) : (((u : E2) 0 : ℂ) + Complex.I * ((u : E2) 1 : ℂ)) ^ q_idx =
        (Real.sqrt (2 * Real.pi) : ℂ) * circleFourierFun q_idx u := by
      rw [circleFourierFun_eq_zpow, InnerProductSpace.planarToComplex_def,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))]
    have hzd : (star (((z.2 : E2) 0 : ℂ) + Complex.I * ((z.2 : E2) 1 : ℂ))) ^ p.2 =
        (Real.sqrt (2 * Real.pi) : ℂ) * conj (circleFourierFun p.2 z.2) := by
      simpa [star_zpow₀, star_mul', RCLike.star_def] using congrArg star (hz_pow p.2 z.2)
    dsimp only [F, coeff]
    rw [InnerProductSpace.planarArg_def, InnerProductSpace.planarToComplex_def,
      hz_pow p.1 z.1, hzd]
    linear_combination -Complex.I ^ (p.2 - p.1) *
      Complex.exp (Complex.I * ((p.2 - p.1 : ℤ) : ℂ) *
        (Complex.arg ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) : ℂ)) *
      (Real.besselJ (p.1 : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (p.2 : ℝ) (κ * ‖y‖) : ℂ) *
      conj (circleFourierFun m z.1) * circleFourierFun p.1 z.1 *
      conj (circleFourierFun p.2 z.2) * circleFourierFun n z.2 * hsqrt2
  have hF_int (p : ℤ × ℤ) : Integrable (F p) μ₂ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hF_sum : Summable (fun p : ℤ × ℤ ↦ ∫ z, ‖F p z‖ ∂μ₂) := by
    let R₀ : ℝ := |κ * ‖y‖|
    refine ((Real.summable_besselJUpperBound_mul R₀ R₀).mul_left (2 * Real.pi)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hpt_le (z : S1 × S1) : ‖F p z‖ ≤ (2 * Real.pi)⁻¹ *
        (Real.besselJUpperBound R₀ p.1 * Real.besselJUpperBound R₀ p.2) := by
      dsimp only [F, coeff]
      have hexp_norm : ‖Complex.exp (Complex.I * ((p.2 - p.1 : ℤ) : ℂ) *
          (InnerProductSpace.planarArg y : ℂ))‖ = 1 := by
        rw [show Complex.I * ((p.2 - p.1 : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ) =
          ((((p.2 - p.1 : ℤ) : ℝ) * InnerProductSpace.planarArg y : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        norm_zpow, Complex.norm_I, one_zpow, hexp_norm, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_circleFourierFun,
        norm_circleFourierFun, RCLike.norm_conj, norm_circleFourierFun, norm_circleFourierFun]
      have hsq_inv : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
          (2 * Real.pi)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc
        (2 * Real.pi * 1 * 1 * |Real.besselJ (p.1 : ℝ) (κ * ‖y‖)| *
            |Real.besselJ (p.2 : ℝ) (κ * ‖y‖)| *
            ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
          = (2 * Real.pi)⁻¹ * (|Real.besselJ (p.1 : ℝ) (κ * ‖y‖)| *
              |Real.besselJ (p.2 : ℝ) (κ * ‖y‖)|) := by
            rw [hsq_inv]; field_simp [Real.two_pi_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.abs_besselJ_int_le_besselJUpperBound le_rfl p.1)
            (Real.abs_besselJ_int_le_besselJUpperBound le_rfl p.2)
            (abs_nonneg _) (Real.besselJUpperBound_nonneg (abs_nonneg _) p.1)) (by positivity)
    calc
      (∫ z, ‖F p z‖ ∂μ₂) ≤ ∫ _, (2 * Real.pi)⁻¹ *
          (Real.besselJUpperBound R₀ p.1 * Real.besselJUpperBound R₀ p.2) ∂μ₂ :=
        integral_mono (hF_int p).norm (integrable_const _) hpt_le
      _ = 2 * Real.pi * (Real.besselJUpperBound R₀ p.1 * Real.besselJUpperBound R₀ p.2) := by
        rw [integral_const, smul_eq_mul]
        have hμ₂ : μ₂.real Set.univ = 2 * Real.pi * (2 * Real.pi) := by
          rw [Measure.real, show (Set.univ : Set (S1 × S1)) = Set.univ ×ˢ Set.univ by ext; simp,
            Measure.prod_prod, unitCircleMeasure_univ, ← ENNReal.ofReal_mul Real.two_pi_pos.le,
            ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le Real.two_pi_pos.le)]
        rw [hμ₂]; field_simp [Real.two_pi_pos.ne']
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [show (∫ z, (∑' p : ℤ × ℤ, F p z) ∂μ₂) = ∫ z, g z ∂μ₂ by
    congr 1 with z; exact (hpt z).tsum_eq] at hsum_int
  have hterm (p : ℤ × ℤ) : ∫ a : S1 × S1, F p a ∂μ₂ = if p = (m, n) then coeff (m, n) else 0 := by
    dsimp only [F, μ₂]
    rw [integral_prod_mul (fun u ↦ coeff p * (conj (circleFourierFun m u) * circleFourierFun p.1 u))
      (fun v ↦ conj (circleFourierFun p.2 v) * circleFourierFun n v),
      integral_const_mul, integral_conj_circleFourierFun_mul,
      integral_conj_circleFourierFun_mul]
    rcases p with ⟨m', n'⟩
    by_cases hm : m = m'
    · subst hm; by_cases hn : n' = n <;> [subst hn; skip] <;> simp [*]
    · simp [hm, show (m', n') ≠ (m, n) from fun h ↦ hm (congrArg Prod.fst h).symm]
  exact hsum_int.unique ((hasSum_ite_eq (m, n) (coeff (m, n))).congr_fun hterm)

/-- First integral representation of `bornDataMatrix` over $B_R(0)$ in terms of
$\exp(i(n - m)\arg y) J_m(\kappa |y|) J_n(\kappa |y|)$. -/
theorem bornDataMatrix_eq_integral_ball_arg (R : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    bornDataMatrix R c κ q m n =
      2 * Real.pi * (κ : ℂ) ^ 2 * Complex.I ^ (n - m) *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          q (y + c) *
            Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
            (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) := by
  let hΩ : volume (Metric.ball c R) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [bornDataMatrix_def, toContinuousLinearMap_bornForwardMap, L2.inner_def]
  have hstep1 :
      (∫ xhat, ⟪modulatedCircleFourierBasis κ c m xhat,
          bornFarFieldCLM (Metric.ball c R) hΩ κ q
            (modulatedCircleFourierBasis κ c n) xhat⟫_ℂ ∂unitCircleMeasure) =
        ∫ xhat, conj (modulatedCircleFourierFun κ c m xhat) *
          (∫ d, bornFarFieldPattern (Metric.ball c R) κ q xhat d *
            modulatedCircleFourierFun κ c n d ∂unitCircleMeasure) ∂unitCircleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modulatedCircleFourierBasis κ c m,
      coeFn_bornFarFieldCLM (Metric.ball c R) hΩ κ q (modulatedCircleFourierBasis κ c n)]
      with xhat hm hclm
    rw [RCLike.inner_apply, hm, hclm, mul_comm]; congr 1
    exact integral_congr_ae ((coeFn_modulatedCircleFourierBasis κ c n).mono fun d hn ↦ by
      dsimp only; rw [hn])
  rw [hstep1]
  let μ₂ := unitCircleMeasure.prod unitCircleMeasure
  let ν := volume.restrict (Metric.ball (0 : E2) R)
  have hshift_mp := measurePreserving_add_ball c R
  have hshift_int (xhat d : S1) :
      bornFarFieldPattern (Metric.ball c R) κ q xhat d =
        (κ : ℂ) ^ 2 * ∫ y, q (y + c) *
          Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ)) ∂ν := by
    let qfn : E2 → ℂ := ⇑q
    rw [bornFarFieldPattern_def]
    congr 1
    change ∫ y, qfn y *
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y⟫_ℝ : ℂ))
        ∂(volume.restrict (Metric.ball c R)) =
      ∫ y, qfn (y + c) *
        Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ)) ∂ν
    rw [← hshift_mp.map_eq, integral_map hshift_mp.measurable.aemeasurable]
    rw [hshift_mp.map_eq]; exact (integrable_bornKernel hΩ κ q xhat d).aestronglyMeasurable
  let Φ (z : S1 × S1) (y : E2) : ℂ :=
    q (y + c) * (conj (modulatedCircleFourierFun κ c m z.1) *
      modulatedCircleFourierFun κ c n z.2 *
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪(z.1 : E2) - (z.2 : E2), y + c⟫_ℝ : ℂ)))
  have hstep2 :
      (∫ xhat, conj (modulatedCircleFourierFun κ c m xhat) *
          (∫ d, bornFarFieldPattern (Metric.ball c R) κ q xhat d *
            modulatedCircleFourierFun κ c n d ∂unitCircleMeasure) ∂unitCircleMeasure) =
        (κ : ℂ) ^ 2 * ∫ xhat, ∫ d, ∫ y, Φ (xhat, d) y ∂ν
          ∂unitCircleMeasure ∂unitCircleMeasure := by
    rw [← integral_const_mul]; congr 1 with xhat
    simp_rw [hshift_int xhat, show ∀ d : S1,
        ((κ : ℂ) ^ 2 * ∫ y, q (y + c) *
            Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ)) ∂ν) *
          modulatedCircleFourierFun κ c n d =
        (κ : ℂ) ^ 2 * ∫ y, (q (y + c) *
            Complex.exp (-Complex.I * (κ : ℂ) * (⟪(xhat : E2) - (d : E2), y + c⟫_ℝ : ℂ))) *
          modulatedCircleFourierFun κ c n d ∂ν from fun d ↦ by
        rw [mul_assoc, ← integral_mul_const],
      integral_const_mul]
    rw [← mul_assoc, mul_comm (conj _) ((κ : ℂ) ^ 2), mul_assoc, ← integral_const_mul]
    congr 2 with d; rw [← integral_const_mul]; congr 1 with y; dsimp only [Φ]; ring
  rw [hstep2]
  have hqy_int : Integrable (fun y ↦ ‖q (y + c)‖) ν := by
    have : Fact (volume (Metric.ball c R) < ⊤) := ⟨Metric.isBounded_ball.measure_lt_top⟩
    exact (hshift_mp.integrable_comp (Lp.aestronglyMeasurable q).norm).mpr
      (((Lp.memLp q).integrable one_le_two).norm)
  have hΦ_int : Integrable (Function.uncurry Φ) (μ₂.prod ν) := by
    refine ((integrable_const (2 * Real.pi)⁻¹).mul_prod hqy_int).mono'
      ((((Lp.aestronglyMeasurable q).comp_quasiMeasurePreserving
        hshift_mp.quasiMeasurePreserving).comp_snd).mul
        (by fun_prop : Continuous fun w : (S1 × S1) × E2 ↦
          conj (modulatedCircleFourierFun κ c m w.1.1) * modulatedCircleFourierFun κ c n w.1.2 *
            Complex.exp (-Complex.I * (κ : ℂ) *
              (⟪(w.1.1 : E2) - (w.1.2 : E2), w.2 + c⟫_ℝ : ℂ))).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨⟨xhat, d⟩, y⟩ ↦ ?_)
    dsimp only [Function.uncurry, Φ]
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_modulatedCircleFourierFun,
      norm_modulatedCircleFourierFun, norm_bornPhase_eq_one, mul_one, ← mul_inv,
      Real.mul_self_sqrt (by positivity), mul_comm]
  rw [← integral_prod (fun z ↦ ∫ y, Φ z y ∂ν) hΦ_int.integral_prod_left,
    integral_integral_swap hΦ_int]
  have hswap_inner (y : E2) : (∫ z, Φ z y ∂μ₂) =
      q (y + c) * (2 * Real.pi * Complex.I ^ (n - m) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ)) := by
    dsimp only [Φ]; rw [integral_const_mul]; congr 1
    let ψ : S1 × S1 → ℂ := fun z ↦ conj (modulatedCircleFourierFun κ c m z.1) *
      modulatedCircleFourierFun κ c n z.2 *
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪(z.1 : E2) - (z.2 : E2), y + c⟫_ℝ : ℂ))
    rw [integral_prod ψ ((Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _) : Integrable ψ μ₂))]
    exact integral_modulatedFourier_planeWave κ c y m n
  simp_rw [hswap_inner]
  rw [show (∫ y, q (y + c) * (2 * Real.pi * Complex.I ^ (n - m) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ)) ∂ν) =
      (2 * Real.pi * Complex.I ^ (n - m)) * ∫ y, q (y + c) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) ∂ν by
    rw [← integral_const_mul]; congr 1 with y; ring]
  ring

/-- Second integral representation of `bornDataMatrix` over $B_R(0)$ in terms of
`star (MeasureTheory.planarAngularMode (m - n) y)`. -/
theorem bornDataMatrix_eq_integral_ball (R : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    bornDataMatrix R c κ q m n =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (κ : ℂ) ^ 2 * Complex.I ^ (n - m) *
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          q (y + c) * star (MeasureTheory.planarAngularMode (m - n) y) *
            (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) := by
  rw [bornDataMatrix_eq_integral_ball_arg R c κ q m n]
  have hmode (y : E2) :
      Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) =
        (Real.sqrt (2 * Real.pi) : ℂ) * star (MeasureTheory.planarAngularMode (m - n) y) := by
    rw [MeasureTheory.planarAngularMode_def, RCLike.star_def, map_div₀, ← Complex.exp_conj,
      Complex.conj_ofReal,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos))]
    congr 1; simp; ring
  have h32 : (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      2 * Real.pi * (Real.sqrt (2 * Real.pi) : ℂ) := by
    exact_mod_cast (by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.two_pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow] :
      (2 * Real.pi) ^ ((3 : ℝ) / 2) = 2 * Real.pi * Real.sqrt (2 * Real.pi))
  rw [show (∫ y in Metric.ball (0 : E2) R, q (y + c) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
        (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * ∫ y in Metric.ball (0 : E2) R,
        q (y + c) * star (MeasureTheory.planarAngularMode (m - n) y) *
          (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖y‖) : ℂ) by
    rw [← integral_const_mul]; congr 1 with y; rw [hmode y]; ring, h32]
  ring

/-- Unit-disk integral representation of `bornDataMatrix` via `shiftScaleContrast R hR c q`. -/
theorem bornDataMatrix_eq_integral_unitDisk (R : ℝ) (hR : 0 < R) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m n : ℤ) :
    bornDataMatrix R c κ q m n =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 *
        Complex.I ^ (n - m) *
        ∫ y, shiftScaleContrast R hR c q y * star (MeasureTheory.planarAngularMode (m - n) y) *
          (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
          (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ) ∂MeasureTheory.unitDiskMeasure := by
  rw [bornDataMatrix_eq_integral_ball R c κ q m n]
  have hmp0 := measurePreserving_diskAffine hR (0 : E2)
  let G : E2 → ℂ := fun w ↦ q (w + c) * (star (MeasureTheory.planarAngularMode (m - n) w) *
    (Real.besselJ (m : ℝ) (κ * ‖w‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖w‖) : ℂ))
  have hG_aesm : AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : E2) R)) := by
    have hq_aesm : AEStronglyMeasurable (fun w ↦ q (w + c))
        (volume.restrict (Metric.ball (0 : E2) R)) :=
      (Lp.aestronglyMeasurable q).comp_quasiMeasurePreserving
        (measurePreserving_add_ball c R).quasiMeasurePreserving
    have hrest : Measurable (fun w : E2 ↦ star (MeasureTheory.planarAngularMode (m - n) w) *
        (Real.besselJ (m : ℝ) (κ * ‖w‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖w‖) : ℂ)) :=
      (((Complex.continuous_conj.measurable.comp
        (MeasureTheory.measurable_planarAngularMode (m - n))).mul
        (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int m).measurable.comp
          (continuous_const.mul continuous_norm).measurable))).mul
        (Complex.continuous_ofReal.measurable.comp ((Real.continuous_besselJ_int n).measurable.comp
          (continuous_const.mul continuous_norm).measurable)))
    exact hq_aesm.mul hrest.aestronglyMeasurable
  have halign : (∫ w in Metric.ball (0 : E2) R,
        q (w + c) * star (MeasureTheory.planarAngularMode (m - n) w) *
          (Real.besselJ (m : ℝ) (κ * ‖w‖) : ℂ) * (Real.besselJ (n : ℝ) (κ * ‖w‖) : ℂ)) =
      ∫ w in Metric.ball (0 : E2) R, G w := by congr 1 with w; dsimp only [G]; ring
  have hchg : (∫ w in Metric.ball (0 : E2) R, G w) =
      ((R ^ 2 : ℝ) : ℂ) * ∫ y, G (R • y) ∂unitDiskMeasure := by
    rw [← hmp0.map_eq, integral_map hmp0.measurable.aemeasurable (by rwa [hmp0.map_eq]),
      integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg R), Complex.real_smul]
    congr 2 with y; simp [G, diskAffine]
  have hae : (∫ y, G (R • y) ∂unitDiskMeasure) =
      ∫ y, shiftScaleContrast R hR c q y * star (MeasureTheory.planarAngularMode (m - n) y) *
        (Real.besselJ (m : ℝ) (κ * R * ‖y‖) : ℂ) *
        (Real.besselJ (n : ℝ) (κ * R * ‖y‖) : ℂ) ∂unitDiskMeasure :=
    integral_congr_ae ((coeFn_shiftScaleContrast R hR c q).mono fun y hy ↦ by
      dsimp only [G]
      rw [hy, MeasureTheory.planarAngularMode_smul_of_pos (m - n) hR y, norm_smul,
        Real.norm_of_nonneg hR.le, mul_assoc κ R ‖y‖]
      ring)
  rw [halign, hchg, hae]; push_cast; ring

/-- Diagonal reciprocity symmetry $a_{-(m - j), -m} = (-1)^j a_{m, m - j}$ of `bornDataMatrix`. -/
theorem bornDataMatrix_symm (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (m j : ℤ) :
    bornDataMatrix R c κ q (-(m - j)) (-m) =
      (-1 : ℂ) ^ j * bornDataMatrix R c κ q m (m - j) := by
  rw [bornDataMatrix_eq_integral_ball_arg R c κ q (-(m - j)) (-m),
    bornDataMatrix_eq_integral_ball_arg R c κ q m (m - j),
    show (-m) - (-(m - j)) = (m - j) - m by omega]
  have hint :
      (∫ y in Metric.ball (0 : E2) R, q (y + c) *
          Complex.exp (Complex.I * (((m - j) - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
          (Real.besselJ ((-(m - j) : ℤ) : ℝ) (κ * ‖y‖) : ℂ) *
          (Real.besselJ ((-m : ℤ) : ℝ) (κ * ‖y‖) : ℂ)) =
        (-1 : ℂ) ^ j * ∫ y in Metric.ball (0 : E2) R, q (y + c) *
          Complex.exp (Complex.I * (((m - j) - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) *
          (Real.besselJ (m : ℝ) (κ * ‖y‖) : ℂ) *
          (Real.besselJ ((m - j : ℤ) : ℝ) (κ * ‖y‖) : ℂ) := by
    rw [← integral_const_mul]; congr 1 with y
    have hb := congrArg Complex.ofReal (Real.besselJ_neg_mul_besselJ_neg_sub m j (κ * ‖y‖))
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one] at hb
    linear_combination q (y + c) *
      Complex.exp (Complex.I * (((m - j) - m : ℤ) : ℂ) * (InnerProductSpace.planarArg y : ℂ)) * hb
  rw [hint]; ring

/-- Reciprocity-averaged diagonal data
$\widetilde{a}_{m, m - j} = (a_{m, m - j} + (-1)^j a_{-m + j, -m}) / 2$. -/
def noiseFilteredData (a : ℤ → ℤ → ℂ) (j m : ℤ) : ℂ :=
  (a m (m - j) + (-1 : ℂ) ^ j * a (-m + j) (-m)) / 2

/-- Unapplied definitional equality for `noiseFilteredData`. -/
theorem noiseFilteredData_def :
    noiseFilteredData = fun (a : ℤ → ℤ → ℂ) (j m : ℤ) ↦
      (a m (m - j) + (-1 : ℂ) ^ j * a (-m + j) (-m)) / 2 := by rfl

/-- Pointwise formula for `noiseFilteredData`. -/
theorem noiseFilteredData_apply (a : ℤ → ℤ → ℂ) (j m : ℤ) :
    noiseFilteredData a j m = (a m (m - j) + (-1 : ℂ) ^ j * a (-m + j) (-m)) / 2 := by rfl

/-- For noiseless Born far-field data `bornDataMatrix`, reciprocity averaging leaves every
diagonal entry $a_{m, m - j}$ unchanged. -/
@[simp, grind =]
theorem noiseFilteredData_bornDataMatrix (R : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (κ : ℝ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) (j m : ℤ) :
    noiseFilteredData (bornDataMatrix R c κ q) j m =
      bornDataMatrix R c κ q m (m - j) := by
  rw [noiseFilteredData_apply, show -m + j = -(m - j) by omega,
    bornDataMatrix_symm R c κ q m j, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show j + j = 2 * j by omega, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
    one_mul]
  ring


/-- Continuous linear functional $q \mapsto a_{m, n}(q)$ on $L^2(B_R(c))$. -/
def bornDataMatrixCLM (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (m n : ℤ) : Lp ℂ 2 (volume.restrict (Metric.ball c R)) →L[ℂ] ℂ :=
  (innerSL ℂ (HilbertBasis.hilbertSchmidtRankOne
    (MeasureTheory.modulatedCircleFourierBasis κ c)
    (MeasureTheory.modulatedCircleFourierBasis κ c) (m, n))).comp
    (bornForwardMap (Metric.ball c R) Metric.isBounded_ball.measure_lt_top.ne κ)

/-- Evaluation of `bornDataMatrixCLM R c κ m n` agrees with `bornDataMatrix R c κ · m n`. -/
@[simp, grind =]
theorem bornDataMatrixCLM_apply (R : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (κ : ℝ)
    (m n : ℤ) (q : Lp ℂ 2 (volume.restrict (Metric.ball c R))) :
    bornDataMatrixCLM R c κ m n q = bornDataMatrix R c κ q m n := by
  rw [bornDataMatrixCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    bornDataMatrix_eq_hilbertSchmidtRepr, HilbertBasis.repr_apply_apply]

end Papers.arxiv_2606_05977

end
