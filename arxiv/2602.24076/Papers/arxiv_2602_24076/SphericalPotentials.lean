module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Borković, Michael H. Gfrerer,
   Roger A. Sauer, "A computational model for short-range van der Waals interactions between
   beams and shells", arXiv:2602.24076 (v1), https://arxiv.org/abs/2602.24076v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24076.AnalyticalPotentials
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spherical van der Waals Potentials, Short-Range Asymptotics, and Scaling Factors
Exact 3D point--sphere and 5D perpendicular disk--sphere / disk--spherical-shell van der Waals
(`m = 6`) Bochner integrals, short-range (`g → 0⁺`) relative error limits, `< 1%` accuracy
characterization, and logarithmic scaling factor laws from Borković, Gfrerer, and Sauer
(`arXiv:2602.24076v1`), proved under standard Lean axioms.
## Main declarations
* `pointSphereLaw6`, `integral_closedBall_inv_pow_six`: exact 3D ball integral.
* `diskSphereLaw6`, `integral_disk_closedBall_perp_polar_eq`,
  `integral_disk_closedBall_perp_inv_pow_six`: perpendicular disk--sphere 2D & 5D integrals.
* `diskSphericalShellLaw6`, `integral_disk_sphericalShell3D_perp_inv_pow_six`: 5D shell integral.
* `tendsto_relDiff_diskSphericalShell_diskSphere`, `tendsto_relError_diskSphericalShell_diskPlate`,
  `abs_diskPlateRelErrorLimit_lt_one_percent_iff`, `erratum_diskPlateRelErrorLimit_gt_one_percent`.
* `trueScalingFactor`, `scalingFactor`, `scalingFactor_inv_rpow`: scaling factor laws.
## Source correspondence
* Section 4.2 (`beamshell03.tex:1253-1407`), Section 4.3 (`beamshell03.tex:1588-1616, 1839`),
  Appendix F (`beamshell03.tex:4620-4664`).
## Formalization Notes (`arXiv:2602.24076v1`)
* Eq. (F1) (`beamshell03.tex:4631-4633`): `pointSphereLaw6_ne_printed`.
* Eq. (F4) (`beamshell03.tex:4658-4661`): `diskSphereLaw6_ne_printed`.
* Section 4.3 (`beamshell03.tex:1839`): `erratum_diskPlateRelErrorLimit_gt_one_percent`.
-/
public section
noncomputable section
namespace Papers.arxiv_2602_24076
open MeasureTheory Measure Set Filter Real InnerProductSpace WithLp
open scoped Topology RealInnerProductSpace Interval

/-! ### Section 1: Exact 3D Point–Sphere Potential -/
/-- Exact 3D point--solid-sphere van der Waals (`m = 6`) interaction law
`Π_{P-S}(R_S, t) = (4 * π * R_S ^ 3) / (3 * (t ^ 2 - R_S ^ 2) ^ 3)` for `t > R_S`. -/
def pointSphereLaw6 (R_S t : ℝ) : ℝ := (4 * π * R_S ^ 3) / (3 * (t ^ 2 - R_S ^ 2) ^ 3)
theorem pointSphereLaw6_def (R_S t : ℝ) :
    pointSphereLaw6 R_S t = (4 * π * R_S ^ 3) / (3 * (t ^ 2 - R_S ^ 2) ^ 3) := by rfl
@[simp, grind =] theorem pointSphereLaw6_apply (R_S t : ℝ) :
    pointSphereLaw6 R_S t = (4 * π * R_S ^ 3) / (3 * (t ^ 2 - R_S ^ 2) ^ 3) := by rfl
/-- Printed rational expression `(4 * π * R_S) / (3 * t ^ 3 * (t + 2 * R_S))` for point--sphere. -/
def pointSphereLaw6Printed (R_S t : ℝ) : ℝ := (4 * π * R_S) / (3 * t ^ 3 * (t + 2 * R_S))
theorem pointSphereLaw6Printed_def (R_S t : ℝ) :
    pointSphereLaw6Printed R_S t = (4 * π * R_S) / (3 * t ^ 3 * (t + 2 * R_S)) := by rfl
@[simp, grind =] theorem pointSphereLaw6Printed_apply (R_S t : ℝ) :
    pointSphereLaw6Printed R_S t = (4 * π * R_S) / (3 * t ^ 3 * (t + 2 * R_S)) := by rfl
private theorem orthonormal_frame_three_local {e₁ e₂ t : EuclideanSpace ℝ (Fin 3)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0) :
    Orthonormal ℝ ![e₁, e₂, t] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
  · simp [he₁]
  · simp [he₁₂]
  · simp [he₁t]
  · dsimp; rw [real_inner_comm]; exact he₁₂
  · simp [he₂]
  · simp [he₂t]
  · dsimp; rw [real_inner_comm]; exact he₁t
  · dsimp; rw [real_inner_comm]; exact he₂t
  · simp [ht]
private theorem euclidean3DEquivPlaneProd_Local :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ, MeasurePreserving ψ volume volume ∧
      ∀ p : (ℝ × ℝ) × ℝ, ψ.symm p = toLp 2 ![p.1.1, p.1.2, p.2] := by
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
        MeasurableEquiv.prodComm.trans <|
          MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow (MeasurableEquiv.refl ℝ)
  refine ⟨ψ, ?_, fun p ↦ by ext i; fin_cases i <;> rfl⟩
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans <|
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans <|
      Measure.measurePreserving_swap.trans <|
        MeasurePreserving.prod (volume_preserving_finTwoArrow ℝ) (MeasurePreserving.id volume)
private theorem integral_disk2D_polar {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ℝ × ℝ → ℝ) :
    ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}, f q =
      ∫ p in Ioc 0 ρ ×ˢ Ioo (-π) π, p.1 * f (p.1 * cos p.2, p.1 * sin p.2) := by
  let D : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}
  have hD_meas : MeasurableSet D := (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [← integral_indicator hD_meas, ← integral_comp_polarCoord_symm]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 • D.indicator f (polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ (Ioc 0 ρ ×ˢ Ioo (-π) π).indicator
        (fun p' ↦ p'.1 * f (p'.1 * cos p'.2, p'.1 * sin p'.2)) p) polarCoord.target := by
    rintro ⟨r, θ⟩ hp; rw [polarCoord_target] at hp
    obtain ⟨hr_pos, hθ_mem⟩ : 0 < r ∧ θ ∈ Ioo (-π) π := hp
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have htrig : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq θ
    have hmem : (r * cos θ, r * sin θ) ∈ D ↔ (r, θ) ∈ Ioc 0 ρ ×ˢ Ioo (-π) π := by
      simp only [D, mem_ofPred_eq, htrig, mem_prod, mem_Ioc, hr_pos, hθ_mem, true_and, and_true]
      exact ⟨fun h ↦ le_of_sq_le_sq h hρ,
        fun h ↦ sq_le_sq.mpr (by rwa [abs_of_pos hr_pos, abs_of_nonneg hρ])⟩
    by_cases hm : (r, θ) ∈ Ioc 0 ρ ×ˢ Ioo (-π) π
    · rw [indicator_of_mem (hmem.mpr hm), indicator_of_mem hm]
    · rw [indicator_of_notMem (mt hmem.mp hm), indicator_of_notMem hm, mul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
    show (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ (Ioc 0 ρ ×ˢ Ioo (-π) π) = Ioc 0 ρ ×ˢ Ioo (-π) π from
      inter_eq_right.mpr (prod_mono Ioc_subset_Ioi_self Subset.rfl)]
private theorem integral_disk2D_inv_pow_six {ρ c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) :
    ∫ q in {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ ρ ^ 2}, (q.1 ^ 2 + q.2 ^ 2 + c ^ 2) ^ (-3 : ℤ) =
      (π / 2) * (1 / c ^ 4 - 1 / (ρ ^ 2 + c ^ 2) ^ 2) := by
  rw [integral_disk2D_polar hρ]
  have hcongr : EqOn (fun p : ℝ × ℝ ↦ p.1 * ((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 + c ^ 2) ^
      (-3 : ℤ)) (fun p : ℝ × ℝ ↦ (p.1 * (p.1 ^ 2 + c ^ 2) ^ (-3 : ℤ)) * (1 : ℝ))
      (Ioc 0 ρ ×ˢ Ioo (-π) π) := by
    rintro ⟨r, θ⟩ _; dsimp only; rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * cos_sq_add_sin_sq θ, mul_one]
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) hcongr,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul (fun r : ℝ ↦ r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) (fun _ : ℝ ↦ (1 : ℝ))
      (Ioc 0 ρ) (Ioo (-π) π)]
  have hθ_int : (∫ _ in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith [pi_pos] : 0 ≤ π - -π), smul_eq_mul]; ring
  have hr_int : (∫ r in Ioc 0 ρ, r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) =
      (1 / c ^ 4 - 1 / (ρ ^ 2 + c ^ 2) ^ 2) / 4 := by
    rw [← intervalIntegral.integral_of_le hρ]
    let G : ℝ → ℝ := fun r ↦ -(1 / (4 * (r ^ 2 + c ^ 2) ^ 2))
    have hderiv : ∀ r ∈ uIcc 0 ρ, HasDerivAt G (r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) r := by
      intro r _; have hpos : 0 < r ^ 2 + c ^ 2 := by positivity
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + c ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (c ^ 2)
      have hpow : HasDerivAt (fun x : ℝ ↦ 4 * (x ^ 2 + c ^ 2) ^ 2)
          (4 * (2 * (r ^ 2 + c ^ 2) ^ 1 * (2 * r))) r := by simpa using (hsq.pow 2).const_mul 4
      refine (((hasDerivAt_const r (1 : ℝ)).div hpow (by positivity)).neg).congr_deriv ?_
      rw [zpow_neg]; field_simp [hpos.ne']; ring
    have hint : IntervalIntegrable (fun r ↦ r * (r ^ 2 + c ^ 2) ^ (-3 : ℤ)) volume 0 ρ :=
      (continuousOn_id.mul (ContinuousOn.zpow₀ (by fun_prop) (-3)
        fun r _ ↦ Or.inl (by positivity))).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [G, zero_pow (by decide : 2 ≠ 0), zero_add]
    have hρc_ne : ρ ^ 2 + c ^ 2 ≠ 0 := (by positivity); field_simp [hc.ne', hρc_ne]; ring
  rw [hr_int, hθ_int]; ring
private theorem integral_ball_slice_z {R_S t : ℝ} (hR : 0 < R_S) (ht : R_S < t) :
    ∫ z in (-R_S)..R_S, (π / 2) * (1 / (t - z) ^ 4 - 1 / (R_S ^ 2 + t ^ 2 - 2 * t * z) ^ 2) =
      pointSphereLaw6 R_S t := by
  have ht_pos : 0 < t := (by linarith); let Φ : ℝ → ℝ := fun z ↦
    (π / 2) * (1 / (3 * (t - z) ^ 3) - 1 / (2 * t * (R_S ^ 2 + t ^ 2 - 2 * t * z)))
  have hderiv : ∀ z ∈ uIcc (-R_S) R_S,
      HasDerivAt Φ ((π / 2) * (1 / (t - z) ^ 4 - 1 / (R_S ^ 2 + t ^ 2 - 2 * t * z) ^ 2)) z := by
    intro z hz; rw [uIcc_of_le (by linarith)] at hz
    have htz : 0 < t - z := by linarith [hz.2]
    have hquad : 0 < R_S ^ 2 + t ^ 2 - 2 * t * z := by nlinarith [hz.1, hz.2]
    have hd1 : HasDerivAt (fun w : ℝ ↦ 3 * (t - w) ^ 3) (3 * (3 * (t - z) ^ 2 * (-1))) z := by
      simpa using (((hasDerivAt_id z).const_sub t).pow 3).const_mul 3
    have hd2 : HasDerivAt (fun w : ℝ ↦ 2 * t * (R_S ^ 2 + t ^ 2 - 2 * t * w))
        (2 * t * -(2 * t * 1)) z := by
      simpa using (((hasDerivAt_id z).const_mul (2 * t)).const_sub (R_S ^ 2 + t ^ 2)).const_mul
        (2 * t)
    refine (((((hasDerivAt_const z (1 : ℝ)).div hd1 (by positivity)).sub
      ((hasDerivAt_const z (1 : ℝ)).div hd2 (by positivity))).const_mul (π / 2))).congr_deriv ?_
    field_simp [ht_pos.ne', htz.ne', hquad.ne']; ring
  have hint : IntervalIntegrable
      (fun z ↦ (π / 2) * (1 / (t - z) ^ 4 - 1 / (R_S ^ 2 + t ^ 2 - 2 * t * z) ^ 2))
      volume (-R_S) R_S := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz ↦ ?_
      have : 0 < t - z := (by linarith [hz.2]); positivity
    · refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz ↦ ?_
      have : 0 < R_S ^ 2 + t ^ 2 - 2 * t * z := (by nlinarith [hz.1, hz.2]); positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Φ, pointSphereLaw6_def]; have hplus : t + R_S ≠ 0 := (by linarith)
  have hminus : t - R_S ≠ 0 := (by linarith); have hdiff : t ^ 2 - R_S ^ 2 ≠ 0 := (by nlinarith)
  rw [sub_neg_eq_add, show R_S ^ 2 + t ^ 2 - 2 * t * R_S = (t - R_S) ^ 2 by ring,
    show R_S ^ 2 + t ^ 2 - 2 * t * (-R_S) = (t + R_S) ^ 2 by ring]
  field_simp [ht_pos.ne', hplus, hminus, hdiff]; ring
/-- Exact 3D Bochner integral of the inverse-sixth-power van der Waals kernel over any closed ball
`Metric.closedBall c R_S` (`R_S ≥ 0`) for any exterior point `x` (`R_S < ‖x - c‖`). -/
theorem integral_closedBall_inv_pow_six (c x : EuclideanSpace ℝ (Fin 3)) (R_S : ℝ)
    (hR : 0 ≤ R_S) (hx : R_S < ‖x - c‖) :
    ∫ y in Metric.closedBall c R_S, ‖x - y‖ ^ (-6 : ℤ) = pointSphereLaw6 R_S ‖x - c‖ := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [Metric.closedBall_zero, Measure.restrict_eq_zero.mpr (measure_singleton c),
      integral_zero_measure]; simp
  · set t := ‖x - c‖; have ht_pos : 0 < t := lt_trans hR_pos hx
    let n_u : EuclideanSpace ℝ (Fin 3) := t⁻¹ • (x - c)
    have hn_u : ‖n_u‖ = 1 := by simp [n_u, norm_smul, inv_mul_cancel₀ ht_pos.ne', t]
    have hn0 : n_u ≠ 0 := fun h0 ↦ by simp [h0] at hn_u
    have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let bPerp : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ n_u)ᗮ :=
      OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn0
    have ho0 : ⟪(bPerp 0 : EuclideanSpace ℝ (Fin 3)), n_u⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self n_u) (bPerp 0).2
    have ho1 : ⟪(bPerp 1 : EuclideanSpace ℝ (Fin 3)), n_u⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_span_singleton_self n_u) (bPerp 1).2
    have hv : Orthonormal ℝ ![(bPerp 0 : EuclideanSpace ℝ (Fin 3)), bPerp 1, n_u] :=
      orthonormal_frame_three_local (bPerp.norm_eq_one 0) (bPerp.norm_eq_one 1) hn_u
        (bPerp.inner_eq_zero (by decide)) ho0 ho1
    let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)
    let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).equiv B (Equiv.refl (Fin 3))
    have hR_e2 : R (EuclideanSpace.single 2 1) = n_u := by
      simpa [R, B] using (EuclideanSpace.basisFun (Fin 3) ℝ).equiv_apply_basis B (Equiv.refl _) 2
    let x₀ : EuclideanSpace ℝ (Fin 3) := t • EuclideanSpace.single 2 1
    have hx_eq : x = R x₀ + c := by
      simp only [x₀, map_smul, hR_e2, n_u, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul,
        sub_add_cancel]
    have hball_img : Metric.closedBall c R_S = (fun z ↦ R z + c) '' Metric.closedBall 0 R_S := by
      ext y; constructor
      · intro hy; refine ⟨R.symm (y - c), ?_, by simp⟩
        rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      · rintro ⟨z, hz, rfl⟩; simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right,
          LinearIsometryEquiv.norm_map]; simpa [mem_closedBall_zero_iff] using hz
    conv_lhs => rw [hball_img, hx_eq, volumeIntegral_inv_zpow_isometry_add]
    obtain ⟨ψ, hmp_ψ, hψ_symm⟩ := euclidean3DEquivPlaneProd_Local
    rw [← hmp_ψ.symm.setIntegral_preimage_emb ψ.symm.measurableEmbedding]
    let B3 : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2 ≤ R_S ^ 2}
    have hB3_meas : MeasurableSet B3 := (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hpre_B3 : ψ.symm ⁻¹' Metric.closedBall 0 R_S = B3 := by
      ext ⟨⟨u₀, u₁⟩, z⟩; rw [mem_preimage, EuclideanSpace.closedBall_zero_eq R_S hR_pos.le]
      simp [B3, hψ_symm, Fin.sum_univ_three, add_assoc]
    rw [hpre_B3]
    have hkern : EqOn (fun p : (ℝ × ℝ) × ℝ ↦ ‖x₀ - ψ.symm p‖ ^ (-6 : ℤ))
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 ^ 2 + p.1.2 ^ 2 + (t - p.2) ^ 2) ^ (-3 : ℤ)) B3 := by
      intro ⟨⟨u₀, u₁⟩, z⟩ _; dsimp only
      have hnsq : ‖x₀ - ψ.symm ((u₀, u₁), z)‖ ^ 2 = u₀ ^ 2 + u₁ ^ 2 + (t - z) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [x₀, hψ_symm, EuclideanSpace.single]
      rw [show (-6 : ℤ) = (2 : ℕ) * (-3 : ℤ) by norm_num, zpow_mul, zpow_natCast, hnsq]
    rw [setIntegral_congr_fun hB3_meas hkern, ← integral_indicator hB3_meas]
    let Box : Set ((ℝ × ℝ) × ℝ) := (Icc (-R_S) R_S ×ˢ Icc (-R_S) R_S) ×ˢ Icc (-R_S) R_S
    have hB3_sub : B3 ⊆ Box := by
      rintro ⟨⟨u₀, u₁⟩, z⟩ (hp : u₀ ^ 2 + u₁ ^ 2 + z ^ 2 ≤ R_S ^ 2)
      exact ⟨⟨abs_le_of_sq_le_sq' (by nlinarith) hR_pos.le,
        abs_le_of_sq_le_sq' (by nlinarith) hR_pos.le⟩, abs_le_of_sq_le_sq' (by nlinarith) hR_pos.le⟩
    have hint_B3 : Integrable (B3.indicator
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 ^ 2 + p.1.2 ^ 2 + (t - p.2) ^ 2) ^ (-3 : ℤ)))
        (volume.prod volume) := by
      rw [show volume.prod volume = (volume : Measure ((ℝ × ℝ) × ℝ)) from rfl,
        integrable_indicator_iff hB3_meas]
      refine (ContinuousOn.zpow₀ (by fun_prop) (-3) fun p hp ↦ Or.inl ?_).integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) |>.mono_set hB3_sub
      have htz : 0 < t - p.2 := (by linarith [hp.2.2]); positivity
    rw [show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl,
      integral_prod_symm _ hint_B3]
    have houter : (∫ z : ℝ, ∫ q : ℝ × ℝ, B3.indicator
        (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 ^ 2 + p.1.2 ^ 2 + (t - p.2) ^ 2) ^ (-3 : ℤ)) (q, z)) =
        ∫ z in Icc (-R_S) R_S,
          (π / 2) * (1 / (t - z) ^ 4 - 1 / (R_S ^ 2 + t ^ 2 - 2 * t * z) ^ 2) := by
      rw [← integral_indicator measurableSet_Icc]; congr 1 with z
      by_cases hz : z ∈ Icc (-R_S) R_S
      · rw [indicator_of_mem hz]
        have hρ_sq : 0 ≤ R_S ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
        have htz : 0 < t - z := by linarith [hz.2]
        let Dz : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ √(R_S ^ 2 - z ^ 2) ^ 2}
        have hDz_meas : MeasurableSet Dz :=
          (isClosed_le (by fun_prop) continuous_const).measurableSet
        have hslice_eq : (fun q : ℝ × ℝ ↦ B3.indicator
            (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 ^ 2 + p.1.2 ^ 2 + (t - p.2) ^ 2) ^ (-3 : ℤ)) (q, z)) =
            Dz.indicator (fun q ↦ (q.1 ^ 2 + q.2 ^ 2 + (t - z) ^ 2) ^ (-3 : ℤ)) := by
          ext q; have hmem : (q, z) ∈ B3 ↔ q ∈ Dz := by
            simp only [B3, Dz, mem_ofPred_eq, Real.sq_sqrt hρ_sq]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          by_cases hm : (q, z) ∈ B3
          · rw [indicator_of_mem hm, indicator_of_mem (hmem.mp hm)]
          · rw [indicator_of_notMem hm, indicator_of_notMem (mt hmem.mpr hm)]
        rw [hslice_eq, integral_indicator hDz_meas,
          integral_disk2D_inv_pow_six (Real.sqrt_nonneg _) htz, Real.sq_sqrt hρ_sq]; congr 3; ring
      · rw [indicator_of_notMem hz]
        have hempty : ∀ q : ℝ × ℝ, (q, z) ∉ B3 := fun q hm ↦ hz (hB3_sub hm).2
        simp [indicator_of_notMem (hempty _)]
    rw [houter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact integral_ball_slice_z hR_pos hx
/-- Counterexample showing that at `R_S = 1, t = 2` (`0 < R_S < t`), the true 3D ball integral
`pointSphereLaw6 1 2 = 4 * π / 81` differs from `pointSphereLaw6Printed 1 2 = π / 24`. -/
theorem pointSphereLaw6_ne_printed : pointSphereLaw6 1 2 ≠ pointSphereLaw6Printed 1 2 := by
  rw [pointSphereLaw6_def, pointSphereLaw6Printed_def]; intro h; exact pi_ne_zero (by linarith)

/-! ### Section 2: Perpendicular Disk–Solid-Sphere Potential -/
/-- Exact perpendicular disk--solid-sphere van der Waals (`m = 6`) interaction law for a disk of
radius `R_D` in a plane through the center of a sphere of radius `R_S` at `d > R_D + R_S`. -/
def diskSphereLaw6 (d R_D R_S : ℝ) : ℝ := (π ^ 2 / (3 * R_S)) * (1 +
  (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 + 3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 -
    (d ^ 2 - R_D ^ 2) ^ 3) /
  (((d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2)) ^ ((3 : ℝ) / 2)))
theorem diskSphereLaw6_def (d R_D R_S : ℝ) : diskSphereLaw6 d R_D R_S = (π ^ 2 / (3 * R_S)) * (1 +
    (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 + 3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 -
      (d ^ 2 - R_D ^ 2) ^ 3) /
    (((d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2)) ^ ((3 : ℝ) / 2))) := by rfl
@[simp, grind =] theorem diskSphereLaw6_apply (d R_D R_S : ℝ) : diskSphereLaw6 d R_D R_S =
    (π ^ 2 / (3 * R_S)) * (1 + (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 +
      3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 - (d ^ 2 - R_D ^ 2) ^ 3) /
    (((d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2)) ^ ((3 : ℝ) / 2))) := by rfl
/-- Printed expression for the perpendicular disk--sphere interaction law with denominator
`(((d ^ 2 - (R_D + R_S)) ^ 2 * (d ^ 2 + (R_D + R_S)) ^ 2) ^ (3 / 2))`. -/
def diskSphereLaw6Printed (d R_D R_S : ℝ) : ℝ := (π ^ 2 / (3 * R_S)) * (1 +
  (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 + 3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 -
    (d ^ 2 - R_D ^ 2) ^ 3) /
  (((d ^ 2 - (R_D + R_S)) ^ 2 * (d ^ 2 + (R_D + R_S)) ^ 2) ^ ((3 : ℝ) / 2)))
theorem diskSphereLaw6Printed_def (d R_D R_S : ℝ) : diskSphereLaw6Printed d R_D R_S =
    (π ^ 2 / (3 * R_S)) * (1 + (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 +
      3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 - (d ^ 2 - R_D ^ 2) ^ 3) /
    (((d ^ 2 - (R_D + R_S)) ^ 2 * (d ^ 2 + (R_D + R_S)) ^ 2) ^ ((3 : ℝ) / 2))) := by rfl
@[simp, grind =] theorem diskSphereLaw6Printed_apply (d R_D R_S : ℝ) :
    diskSphereLaw6Printed d R_D R_S = (π ^ 2 / (3 * R_S)) * (1 +
      (R_S ^ 6 + (R_D ^ 2 - 3 * d ^ 2) * R_S ^ 4 + 3 * (d ^ 4 - R_D ^ 4) * R_S ^ 2 -
        (d ^ 2 - R_D ^ 2) ^ 3) /
      (((d ^ 2 - (R_D + R_S)) ^ 2 * (d ^ 2 + (R_D + R_S)) ^ 2) ^ ((3 : ℝ) / 2))) := by rfl
/-- Counterexample showing that at `d = 3, R_D = 1, R_S = 1` (`0 < R_D, 0 < R_S, R_D + R_S < d`),
`diskSphereLaw6 3 1 1` differs from `diskSphereLaw6Printed 3 1 1`. -/
theorem diskSphereLaw6_ne_printed : diskSphereLaw6 3 1 1 ≠ diskSphereLaw6Printed 3 1 1 := by
  rw [diskSphereLaw6_def, diskSphereLaw6Printed_def]
  have hnum : (1 : ℝ) ^ 6 + (1 ^ 2 - 3 * 3 ^ 2) * 1 ^ 4 +
      3 * (3 ^ 4 - 1 ^ 4) * 1 ^ 2 - (3 ^ 2 - 1 ^ 2) ^ 3 = -297 := by norm_num
  have hden1 : ((3 : ℝ) ^ 2 - (1 + 1) ^ 2) * (3 ^ 2 - (1 - 1) ^ 2) = 45 := by norm_num
  have hden2 : ((3 : ℝ) ^ 2 - (1 + 1)) ^ 2 * (3 ^ 2 + (1 + 1)) ^ 2 = 5929 := by norm_num
  rw [hnum, hden1, hden2]
  have hrpow : (45 : ℝ) ^ ((3 : ℝ) / 2) < (5929 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hpos1 : (0 : ℝ) < (45 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpos2 : (0 : ℝ) < (5929 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  intro heq; have hpi : 0 < π ^ 2 / (3 * (1 : ℝ)) := by positivity
  have h2 := add_left_cancel (mul_left_cancel₀ hpi.ne' heq)
  field_simp [hpos1.ne', hpos2.ne'] at h2; exact hrpow.ne (by linarith)
private def diskSphereAnglePhase (k θ : ℝ) : ℝ := 2 * arctan ((tan (θ / 2) + k) / √(1 - k ^ 2))
private theorem hasDerivAt_diskSphereAnglePhase {k θ : ℝ} (hk : k ^ 2 < 1)
    (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    HasDerivAt (diskSphereAnglePhase k) (√(1 - k ^ 2) / (1 + k * sin θ)) θ := by
  have hs_sq : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr hs_sq; have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have htan : HasDerivAt (fun x : ℝ ↦ tan (x / 2)) ((1 / cos (θ / 2) ^ 2) * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := tan) θ (Real.hasDerivAt_tan hc.ne') hhalf
  have hlin : HasDerivAt (fun x : ℝ ↦ (tan (x / 2) + k) / √(1 - k ^ 2))
      (((1 / cos (θ / 2) ^ 2) * (1 / 2)) / √(1 - k ^ 2)) θ := (htan.add_const k).div_const _
  refine ((hlin.arctan).const_mul 2).congr_deriv ?_
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, sin_two_mul]
  have hsq_s : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hs_sq.le
  have h1k : 0 < 1 + k * sin θ := by
    have hk_lt : |k| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hmul : |k * sin θ| < 1 := by
      rw [abs_mul]; nlinarith [abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
    linarith [abs_lt.mp hmul]
  have hden_eq : 1 + ((tan (θ / 2) + k) / √(1 - k ^ 2)) ^ 2 =
      (1 + k * sin θ) / ((1 - k ^ 2) * cos (θ / 2) ^ 2) := by
    rw [tan_eq_sin_div_cos (θ / 2), hsin, div_pow, hsq_s]
    field_simp [hc.ne', hs_sq.ne']; linear_combination cos_sq_add_sin_sq (θ / 2)
  rw [hden_eq, one_div_div]; refine mul_right_cancel₀ hs.ne' ?_
  field_simp [hc.ne', hs.ne', h1k.ne']; rw [hsq_s]
private theorem diskSphereAnglePhase_sub_endpoints {k : ℝ} (hk : k ^ 2 < 1) :
    diskSphereAnglePhase k (π / 2) - diskSphereAnglePhase k (-(π / 2)) = π := by
  have h1k_pos : 0 < 1 + k := by nlinarith
  have hs_pos : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hinv : ((1 - k) / √(1 - k ^ 2)) = ((1 + k) / √(1 - k ^ 2))⁻¹ := by
    rw [inv_div]; have hsq : √(1 - k ^ 2) ^ 2 = (1 - k) * (1 + k) := by
      rw [Real.sq_sqrt (by linarith)]; ring
    field_simp [hs_pos.ne', h1k_pos.ne']; linarith
  simp only [diskSphereAnglePhase]; rw [show (π / 2) / 2 = π / 4 by ring,
    show -(π / 2) / 2 = -(π / 4) by ring, tan_pi_div_four, tan_neg, tan_pi_div_four,
    show (-1 + k) / √(1 - k ^ 2) = -((1 - k) / √(1 - k ^ 2)) by ring,
    arctan_neg, hinv, arctan_inv_of_pos (div_pos h1k_pos hs_pos)]; ring
private theorem integral_inv_one_add_mul_sin_cube {k : ℝ} (hk : k ^ 2 < 1) :
    ∫ θ in (-(π / 2))..(π / 2), 1 / (1 + k * sin θ) ^ 3 =
      π * (2 + k ^ 2) / (2 * √(1 - k ^ 2) ^ 5) := by
  have hs_sq : 0 < 1 - k ^ 2 := sub_pos.mpr hk
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr hs_sq
  have h1k_pos : ∀ θ : ℝ, 0 < 1 + k * sin θ := fun θ ↦ by
    have hk_abs : |k| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hmul : |k * sin θ| < 1 := by
      rw [abs_mul]; nlinarith [abs_sin_le_one θ, abs_nonneg k, abs_nonneg (sin θ)]
    linarith [abs_lt.mp hmul]
  let F : ℝ → ℝ := fun θ ↦
    cos θ * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin θ) / (2 * (1 - k ^ 2) ^ 2 * (1 + k * sin θ) ^ 2) +
      (2 + k ^ 2) * diskSphereAnglePhase k θ / (2 * √(1 - k ^ 2) ^ 5)
  have hderiv : ∀ θ ∈ uIcc (-(π / 2)) (π / 2), HasDerivAt F (1 / (1 + k * sin θ) ^ 3) θ := by
    intro θ hθ; rw [uIcc_of_le (by linarith [pi_pos])] at hθ; have h1k := h1k_pos θ
    have hnum : HasDerivAt (fun x : ℝ ↦ cos x * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin x))
        (-sin θ * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin θ) + cos θ * (3 * k ^ 2 * cos θ)) θ :=
      (hasDerivAt_cos θ).mul
        (((hasDerivAt_sin θ).const_mul (3 * k ^ 2)).const_add (k * (4 - k ^ 2)))
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 - k ^ 2) ^ 2 * (1 + k * sin x) ^ 2)
        (2 * (1 - k ^ 2) ^ 2 * (2 * (1 + k * sin θ) ^ 1 * (k * cos θ))) θ := by
      simpa using (((((hasDerivAt_sin θ).const_mul k).const_add 1).pow 2).const_mul
        (2 * (1 - k ^ 2) ^ 2))
    refine ((hnum.div hden (by positivity)).add
      (((hasDerivAt_diskSphereAnglePhase hk hθ).const_mul (2 + k ^ 2)).div_const
        (2 * √(1 - k ^ 2) ^ 5))).congr_deriv ?_
    have hsq_s : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hs_sq.le
    have hcs : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [cos_sq_add_sin_sq θ]
    have hphase_eq : (2 + k ^ 2) * (√(1 - k ^ 2) / (1 + k * sin θ)) / (2 * √(1 - k ^ 2) ^ 5) =
        (2 + k ^ 2) * (1 + k * sin θ) ^ 2 / (2 * (1 - k ^ 2) ^ 2 * (1 + k * sin θ) ^ 3) := by
      rw [show √(1 - k ^ 2) ^ 5 = √(1 - k ^ 2) * (√(1 - k ^ 2) ^ 2) ^ 2 by ring, hsq_s]
      field_simp [hs.ne', hs_sq.ne', h1k.ne']
    have hrat_eq : ((-sin θ * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin θ) + cos θ * (3 * k ^ 2 * cos θ)) *
          (2 * (1 - k ^ 2) ^ 2 * (1 + k * sin θ) ^ 2) - cos θ * (k * (4 - k ^ 2) +
            3 * k ^ 2 * sin θ) * (2 * (1 - k ^ 2) ^ 2 * (2 * (1 + k * sin θ) ^ 1 * (k * cos θ)))) /
        (2 * (1 - k ^ 2) ^ 2 * (1 + k * sin θ) ^ 2) ^ 2 =
        ((-sin θ * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin θ) + 3 * k ^ 2 * cos θ ^ 2) *
          (1 + k * sin θ) - 2 * k * cos θ ^ 2 * (k * (4 - k ^ 2) + 3 * k ^ 2 * sin θ)) /
        (2 * (1 - k ^ 2) ^ 2 * (1 + k * sin θ) ^ 3) := by field_simp [hs_sq.ne', h1k.ne']
    rw [hrat_eq, hphase_eq, ← add_div, div_eq_div_iff (by positivity) (by positivity), hcs]; ring
  have hint : IntervalIntegrable (fun θ ↦ 1 / (1 + k * sin θ) ^ 3) volume (-(π / 2)) (π / 2) :=
    (ContinuousOn.div continuousOn_const (by fun_prop)
      fun θ _ ↦ pow_ne_zero 3 (h1k_pos θ).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, cos_pi_div_two, cos_neg, zero_mul, zero_div, zero_add]
  rw [← sub_div, ← mul_sub, diskSphereAnglePhase_sub_endpoints hk]; ring
private theorem integral_inv_sub_mul_cos_cube {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    ∫ β in (0 : ℝ)..π, 1 / (A - B * cos β) ^ 3 =
      π * (2 * A ^ 2 + B ^ 2) / (2 * √(A ^ 2 - B ^ 2) ^ 5) := by
  have hA : 0 < A := (by linarith); have hAB : 0 < A ^ 2 - B ^ 2 := (by nlinarith)
  let k : ℝ := B / A
  have hk_sq : k ^ 2 < 1 := by simp only [k, div_pow]; rw [div_lt_one (by positivity)]; nlinarith
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun β ↦ 1 / (A - B * cos β) ^ 3) (a := -(π / 2)) (b := π / 2) (π / 2)
  rw [show -(π / 2) + π / 2 = (0 : ℝ) by ring, show π / 2 + π / 2 = π by ring] at hshift
  rw [← hshift]
  have hcongr : EqOn (fun θ ↦ 1 / (A - B * cos (θ + π / 2)) ^ 3)
      (fun θ ↦ (1 / A ^ 3) * (1 / (1 + k * sin θ) ^ 3)) (uIcc (-(π / 2)) (π / 2)) := by
    intro θ _; dsimp only; rw [cos_add_pi_div_two]
    have heq : A - B * (-sin θ) = A * (1 + k * sin θ) := by simp only [k]; field_simp [hA.ne']; ring
    rw [heq, mul_pow, one_div_mul_one_div]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_inv_one_add_mul_sin_cube hk_sq]
  have h1k : 1 - k ^ 2 = (A ^ 2 - B ^ 2) / A ^ 2 := by simp only [k]; field_simp [hA.ne']
  have h2k : 2 + k ^ 2 = (2 * A ^ 2 + B ^ 2) / A ^ 2 := by simp only [k]; field_simp [hA.ne']
  rw [h1k, h2k, Real.sqrt_div hAB.le, Real.sqrt_sq hA.le]
  have hsAB : 0 < √(A ^ 2 - B ^ 2) := Real.sqrt_pos.mpr hAB; field_simp [hA.ne', hsAB.ne']
private theorem rpow_three_halves_eq_sqrt_cube_local {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = √x ^ 3 := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
    Real.rpow_mul hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
private theorem hasDerivAt_sqrt_pow {q : ℝ → ℝ} {q' x : ℝ} (k : ℕ)
    (hq : HasDerivAt q q' x) (hpos : 0 < q x) :
    HasDerivAt (fun w ↦ √(q w) ^ k) ((k : ℝ) * √(q x) ^ (k - 1) * (q' / (2 * √(q x)))) x :=
  (hq.sqrt hpos.ne').pow k
private def diskSphereNumPoly (d R_S u : ℝ) : ℝ :=
  R_S ^ 6 + (u - 3 * d ^ 2) * R_S ^ 4 + 3 * (d ^ 4 - u ^ 2) * R_S ^ 2 - (d ^ 2 - u) ^ 3
private def diskSphereDenPoly (d R_S u : ℝ) : ℝ := (u + d ^ 2 - R_S ^ 2) ^ 2 - 4 * d ^ 2 * u
private theorem hasDerivAt_diskSphereAntideriv_u {d R_S u : ℝ}
    (hQ_pos : 0 < diskSphereDenPoly d R_S u) :
    HasDerivAt (fun w ↦ diskSphereNumPoly d R_S w / √(diskSphereDenPoly d R_S w) ^ 3)
      (2 * R_S ^ 4 * (2 * (u + d ^ 2 - R_S ^ 2) ^ 2 + 4 * d ^ 2 * u) /
        √(diskSphereDenPoly d R_S u) ^ 5) u := by
  have hsQ : 0 < √(diskSphereDenPoly d R_S u) := Real.sqrt_pos.mpr hQ_pos
  have hN_deriv : HasDerivAt (diskSphereNumPoly d R_S)
      (3 * u ^ 2 - 6 * (d ^ 2 + R_S ^ 2) * u + (3 * d ^ 4 + R_S ^ 4)) u := by
    rw [show diskSphereNumPoly d R_S = fun w ↦ w ^ 3 - 3 * (d ^ 2 + R_S ^ 2) * w ^ 2 +
      (3 * d ^ 4 + R_S ^ 4) * w - (d ^ 2 - R_S ^ 2) ^ 3 by
      ext w; simp only [diskSphereNumPoly]; ring]
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun w : ℝ ↦ 3 * (d ^ 2 + R_S ^ 2) * w ^ 2)
        (3 * (d ^ 2 + R_S ^ 2) * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (3 * (d ^ 2 + R_S ^ 2))
    have h3 : HasDerivAt (fun w : ℝ ↦ (3 * d ^ 4 + R_S ^ 4) * w)
        ((3 * d ^ 4 + R_S ^ 4) * 1) u := (hasDerivAt_id u).const_mul (3 * d ^ 4 + R_S ^ 4)
    exact (((h1.sub h2).add h3).sub_const ((d ^ 2 - R_S ^ 2) ^ 3)).congr_deriv (by ring)
  have hQ_deriv : HasDerivAt (diskSphereDenPoly d R_S) (2 * u - 2 * (d ^ 2 + R_S ^ 2)) u := by
    rw [show diskSphereDenPoly d R_S = fun w ↦ w ^ 2 - 2 * (d ^ 2 + R_S ^ 2) * w +
      (d ^ 2 - R_S ^ 2) ^ 2 by ext w; simp only [diskSphereDenPoly]; ring]
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun w : ℝ ↦ 2 * (d ^ 2 + R_S ^ 2) * w)
        (2 * (d ^ 2 + R_S ^ 2) * 1) u := (hasDerivAt_id u).const_mul (2 * (d ^ 2 + R_S ^ 2))
    exact ((h1.sub h2).add_const ((d ^ 2 - R_S ^ 2) ^ 2)).congr_deriv (by ring)
  refine (hN_deriv.div (hasDerivAt_sqrt_pow 3 hQ_deriv hQ_pos) (by positivity)).congr_deriv ?_
  have hsq : √(diskSphereDenPoly d R_S u) ^ 2 = diskSphereDenPoly d R_S u := Real.sq_sqrt hQ_pos.le
  have hs6 : (√(diskSphereDenPoly d R_S u) ^ 3) ^ 2 = (diskSphereDenPoly d R_S u) ^ 3 := by
    rw [show (√(diskSphereDenPoly d R_S u) ^ 3) ^ 2 = (√(diskSphereDenPoly d R_S u) ^ 2) ^ 3 by
      ring, hsq]
  have hs5 : √(diskSphereDenPoly d R_S u) ^ 5 =
      √(diskSphereDenPoly d R_S u) * (diskSphereDenPoly d R_S u) ^ 2 := by
    rw [show √(diskSphereDenPoly d R_S u) ^ 5 =
      √(diskSphereDenPoly d R_S u) * (√(diskSphereDenPoly d R_S u) ^ 2) ^ 2 by ring, hsq]
  have hs3 : √(diskSphereDenPoly d R_S u) ^ 3 =
      √(diskSphereDenPoly d R_S u) * diskSphereDenPoly d R_S u := by
    rw [show √(diskSphereDenPoly d R_S u) ^ 3 =
      √(diskSphereDenPoly d R_S u) * √(diskSphereDenPoly d R_S u) ^ 2 by ring, hsq]
  rw [show (3 : ℕ) - 1 = 2 from rfl, hsq, hs6, hs5, hs3]; field_simp [hsQ.ne', hQ_pos.ne']; rw [hsq]
  simp only [diskSphereNumPoly, diskSphereDenPoly]; ring
private theorem diskSphere_polar_denom_pos {d R_D R_S r : ℝ}
    (hR_D : 0 < R_D) (hR_S : 0 < R_S) (hd : R_D + R_S < d) (hr : r ∈ Icc 0 R_D) (β : ℝ) :
    0 < d ^ 2 + r ^ 2 - 2 * d * r * cos β - R_S ^ 2 := by
  have hd_pos : 0 < d := (by linarith); have h1 : 2 * d * r * cos β ≤ 2 * d * r :=
    mul_le_of_le_one_right (mul_nonneg (by positivity) hr.1) (cos_le_one β)
  have h2 : R_S < d - r := (by linarith [hr.2]); nlinarith
private theorem continuousOn_diskSpherePolar {d R_D R_S : ℝ}
    (hR_D : 0 < R_D) (hR_S : 0 < R_S) (hd : R_D + R_S < d) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      pointSphereLaw6 R_S √(d ^ 2 + p.1 ^ 2 - 2 * d * p.1 * cos p.2) * p.1)
      (Icc 0 R_D ×ˢ Icc (-π) π) := by
  have heq : EqOn (fun p : ℝ × ℝ ↦
      pointSphereLaw6 R_S √(d ^ 2 + p.1 ^ 2 - 2 * d * p.1 * cos p.2) * p.1)
      (fun p : ℝ × ℝ ↦ (4 * π * R_S ^ 3) * p.1 /
        (3 * (d ^ 2 + p.1 ^ 2 - 2 * d * p.1 * cos p.2 - R_S ^ 2) ^ 3))
      (Icc 0 R_D ×ˢ Icc (-π) π) := by
    rintro ⟨r, β⟩ ⟨hr, _⟩; dsimp only at hr ⊢
    have hpos := diskSphere_polar_denom_pos hR_D hR_S hd hr β
    have hnn : 0 ≤ d ^ 2 + r ^ 2 - 2 * d * r * cos β := by nlinarith [sq_nonneg R_S]
    simp only [pointSphereLaw6_def, Real.sq_sqrt hnn]; ring
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).congr heq
  rintro ⟨r, β⟩ ⟨hr, _⟩; dsimp only at hr ⊢
  have := diskSphere_polar_denom_pos hR_D hR_S hd hr β; positivity
/-- Exact evaluation of the 2D polar double integral for the perpendicular disk--solid-sphere
van der Waals (`m = 6`) potential. -/
theorem integral_disk_closedBall_perp_polar_eq
    {d R_D R_S : ℝ} (hR_D : 0 < R_D) (hR_S : 0 < R_S) (hd : R_D + R_S < d) :
    2 * (∫ β in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R_D,
      pointSphereLaw6 R_S √(d ^ 2 + r ^ 2 - 2 * d * r * cos β) * r) =
      diskSphereLaw6 d R_D R_S := by
  have hd_pos : 0 < d := by linarith
  let F2 : ℝ → ℝ → ℝ := fun β r ↦ pointSphereLaw6 R_S √(d ^ 2 + r ^ 2 - 2 * d * r * cos β) * r
  have hcont_F2 : ContinuousOn F2.uncurry (uIcc 0 π ×ˢ uIcc 0 R_D) := by
    rw [uIcc_of_le pi_pos.le, uIcc_of_le hR_D.le]
    have heq : EqOn F2.uncurry (fun p : ℝ × ℝ ↦ (4 * π * R_S ^ 3) * p.2 /
        (3 * (d ^ 2 + p.2 ^ 2 - 2 * d * p.2 * cos p.1 - R_S ^ 2) ^ 3)) (Icc 0 π ×ˢ Icc 0 R_D) := by
      rintro ⟨β, r⟩ ⟨_, hr⟩; have hpos := diskSphere_polar_denom_pos hR_D hR_S hd hr β
      have hnn : 0 ≤ d ^ 2 + r ^ 2 - 2 * d * r * cos β := by nlinarith [sq_nonneg R_S]
      simp only [Function.uncurry_apply_pair, F2, pointSphereLaw6_def, Real.sq_sqrt hnn]; ring
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).congr heq
    rintro ⟨β, r⟩ ⟨_, hr⟩; have := diskSphere_polar_denom_pos hR_D hR_S hd hr β; positivity
  have hswap : (∫ β in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R_D, F2 β r) =
      ∫ r in (0 : ℝ)..R_D, ∫ β in (0 : ℝ)..π, F2 β r :=
    intervalIntegral_intervalIntegral_swap <|
      (hcont_F2.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  change 2 * (∫ β in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R_D, F2 β r) = diskSphereLaw6 d R_D R_S
  rw [hswap, ← intervalIntegral.integral_const_mul]
  have hQ_pos : ∀ r ∈ Icc 0 R_D, 0 < diskSphereDenPoly d R_S (r ^ 2) := by
    intro r hr; rw [show diskSphereDenPoly d R_S (r ^ 2) =
      (d - r - R_S) * (d + r + R_S) * (d - r + R_S) * (d + r - R_S) by
      simp only [diskSphereDenPoly]; ring]
    exact mul_pos (mul_pos (mul_pos (by linarith [hr.2]) (by linarith [hr.1]))
      (by linarith [hr.2])) (by linarith [hr.1])
  have hinner_congr : EqOn (fun r ↦ 2 * ∫ β in (0 : ℝ)..π, F2 β r)
      (fun r ↦ (4 * π ^ 2 * R_S ^ 3 / 3) * r *
        (2 * (r ^ 2 + d ^ 2 - R_S ^ 2) ^ 2 + 4 * d ^ 2 * r ^ 2) /
        √(diskSphereDenPoly d R_S (r ^ 2)) ^ 5) (uIcc 0 R_D) := by
    intro r hr; rw [uIcc_of_le hR_D.le] at hr; dsimp only
    let A : ℝ := r ^ 2 + d ^ 2 - R_S ^ 2; let B : ℝ := 2 * d * r
    have hB : 0 ≤ B := mul_nonneg (by positivity) hr.1
    have hBA : B < A := by
      have : R_S < d - r := by linarith [hr.2]
      dsimp only [A, B]; nlinarith
    have hF2_eq : EqOn (fun β ↦ F2 β r)
        (fun β ↦ (4 * π * R_S ^ 3 * r / 3) * (1 / (A - B * cos β) ^ 3)) (uIcc 0 π) := by
      intro β _; dsimp only; have hpos := diskSphere_polar_denom_pos hR_D hR_S hd hr β
      have hnn : 0 ≤ d ^ 2 + r ^ 2 - 2 * d * r * cos β := by nlinarith [sq_nonneg R_S]
      simp only [F2, pointSphereLaw6_def, Real.sq_sqrt hnn, A, B]
      have hAB_pos : 0 < r ^ 2 + d ^ 2 - R_S ^ 2 - 2 * d * r * cos β := by linarith
      rw [show d ^ 2 + r ^ 2 - 2 * d * r * cos β - R_S ^ 2 =
        r ^ 2 + d ^ 2 - R_S ^ 2 - 2 * d * r * cos β by ring]; field_simp [hAB_pos.ne']
    have hAB_eq : A ^ 2 - B ^ 2 = diskSphereDenPoly d R_S (r ^ 2) := by
      simp only [A, B, diskSphereDenPoly]; ring
    rw [intervalIntegral.integral_congr hF2_eq, intervalIntegral.integral_const_mul,
      integral_inv_sub_mul_cos_cube hB hBA, hAB_eq,
      show 2 * A ^ 2 + B ^ 2 = 2 * (r ^ 2 + d ^ 2 - R_S ^ 2) ^ 2 + 4 * d ^ 2 * r ^ 2 by
        simp only [A, B]; ring]
    have hs_pos : 0 < √(diskSphereDenPoly d R_S (r ^ 2)) := Real.sqrt_pos.mpr (hQ_pos r hr)
    field_simp [hs_pos.ne']
  rw [intervalIntegral.integral_congr hinner_congr]
  let Φ_r : ℝ → ℝ := fun r ↦
    (π ^ 2 / (3 * R_S)) * (diskSphereNumPoly d R_S (r ^ 2) / √(diskSphereDenPoly d R_S (r ^ 2)) ^ 3)
  have hderiv_r : ∀ r ∈ uIcc 0 R_D, HasDerivAt Φ_r
      ((4 * π ^ 2 * R_S ^ 3 / 3) * r * (2 * (r ^ 2 + d ^ 2 - R_S ^ 2) ^ 2 + 4 * d ^ 2 * r ^ 2) /
        √(diskSphereDenPoly d R_S (r ^ 2)) ^ 5) r := by
    intro r hr; rw [uIcc_of_le hR_D.le] at hr; have hu := HasDerivAt.comp (h := fun x : ℝ ↦ x ^ 2) r
      (hasDerivAt_diskSphereAntideriv_u (hQ_pos r hr)) (by simpa using hasDerivAt_pow 2 r)
    refine (hu.const_mul (π ^ 2 / (3 * R_S))).congr_deriv ?_
    have hs_pos : 0 < √(diskSphereDenPoly d R_S (r ^ 2)) := Real.sqrt_pos.mpr (hQ_pos r hr)
    field_simp [hR_S.ne', hs_pos.ne']; ring
  have hint_r : IntervalIntegrable (fun r ↦ (4 * π ^ 2 * R_S ^ 3 / 3) * r *
      (2 * (r ^ 2 + d ^ 2 - R_S ^ 2) ^ 2 + 4 * d ^ 2 * r ^ 2) /
      √(diskSphereDenPoly d R_S (r ^ 2)) ^ 5) volume 0 R_D := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR_D.le]
    refine ContinuousOn.div (by fun_prop) ?_ fun r hr ↦
      pow_ne_zero 5 (Real.sqrt_pos.mpr (hQ_pos r hr)).ne'
    refine ContinuousOn.pow (ContinuousOn.sqrt ?_) 5; simp only [diskSphereDenPoly]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r hint_r]
  simp only [Φ_r, zero_pow (by decide : 2 ≠ 0)]
  have hdR_pos : 0 < d ^ 2 - R_S ^ 2 := by nlinarith
  have hQ_RD : diskSphereDenPoly d R_S (R_D ^ 2) =
      (d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2) := by
    simp only [diskSphereDenPoly]; ring
  have hQ_RD_pos : 0 < (d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2) :=
    hQ_RD ▸ hQ_pos R_D ⟨hR_D.le, le_rfl⟩
  have hN0 : diskSphereNumPoly d R_S 0 = -(d ^ 2 - R_S ^ 2) ^ 3 := by
    simp only [diskSphereNumPoly]; ring
  rw [hN0,
    show diskSphereDenPoly d R_S 0 = (d ^ 2 - R_S ^ 2) ^ 2 by simp only [diskSphereDenPoly]; ring,
    Real.sqrt_sq hdR_pos.le, hQ_RD, diskSphereLaw6_def,
    rpow_three_halves_eq_sqrt_cube_local hQ_RD_pos.le]; simp only [diskSphereNumPoly]
  have hs_RD : √((d ^ 2 - (R_D + R_S) ^ 2) * (d ^ 2 - (R_D - R_S) ^ 2)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.sqrt_pos.mpr hQ_RD_pos).ne'
  field_simp [hR_S.ne', hdR_pos.ne', hs_RD]; ring
private theorem norm_diskParam_sub_ge {c_D e₁ e₂ c_S : EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫ = 0) :
    ‖c_D - c_S‖ - ‖u‖ ≤ ‖diskParam c_D e₁ e₂ u - c_S‖ := by
  have hshift : ‖u 0 • e₁ + u 1 • e₂‖ = ‖u‖ := by
    have hsq : ‖u 0 • e₁ + u 1 • e₂‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin 3)), norm_smul, norm_smul, he₁, he₂, mul_one,
        mul_one, real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero, mul_zero,
        add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (u 0 • e₁ + u 1 • e₂), norm_nonneg u]
  have heq : c_D - c_S = (diskParam c_D e₁ e₂ u - c_S) + -(u 0 • e₁ + u 1 • e₂) := by
    rw [diskParam_def]; abel
  have htri : ‖c_D - c_S‖ ≤ ‖diskParam c_D e₁ e₂ u - c_S‖ + ‖u 0 • e₁ + u 1 • e₂‖ := by
    calc ‖c_D - c_S‖ = ‖(diskParam c_D e₁ e₂ u - c_S) + -(u 0 • e₁ + u 1 • e₂)‖ := by rw [heq]
      _ ≤ ‖diskParam c_D e₁ e₂ u - c_S‖ + ‖-(u 0 • e₁ + u 1 • e₂)‖ := norm_add_le _ _
      _ = ‖diskParam c_D e₁ e₂ u - c_S‖ + ‖u 0 • e₁ + u 1 • e₂‖ := by rw [norm_neg]
  linarith
private theorem integral_closedBall2D_polar_diskSphere
    {d R_D R_S : ℝ} (hR_D : 0 < R_D) (hR_S : 0 < R_S) (hd : R_D + R_S < d) :
    (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D,
      pointSphereLaw6 R_S √(d ^ 2 + (v 0 ^ 2 + v 1 ^ 2) - 2 * d * v 0)) =
      2 * (∫ β in (0 : ℝ)..π, ∫ r in (0 : ℝ)..R_D,
        pointSphereLaw6 R_S √(d ^ 2 + r ^ 2 - 2 * d * r * cos β) * r) := by
  let ψ₂ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp₂ : MeasurePreserving ψ₂.symm volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm
  rw [← hmp₂.setIntegral_preimage_emb ψ₂.symm.measurableEmbedding]
  let D2 : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ R_D ^ 2}
  have hD2_meas : MeasurableSet D2 := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hpre_D2 : ψ₂.symm ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D = D2 := by
    ext ⟨q₀, q₁⟩; rw [mem_preimage, EuclideanSpace.closedBall_zero_eq R_D hR_D.le]
    have h0 : (ψ₂.symm (q₀, q₁)) 0 = q₀ := rfl; have h1 : (ψ₂.symm (q₀, q₁)) 1 = q₁ := rfl
    simp [D2, Fin.sum_univ_two, h0, h1]
  rw [hpre_D2, setIntegral_congr_fun hD2_meas (g := fun q : ℝ × ℝ ↦
      pointSphereLaw6 R_S √(d ^ 2 + (q.1 ^ 2 + q.2 ^ 2) - 2 * d * q.1)) (fun ⟨_, _⟩ _ ↦ rfl),
    integral_disk2D_polar hR_D.le]
  let f_pol : ℝ → ℝ → ℝ := fun β r ↦ pointSphereLaw6 R_S √(d ^ 2 + r ^ 2 - 2 * d * r * cos β) * r
  have hcongr_pol : EqOn (fun p : ℝ × ℝ ↦ p.1 * pointSphereLaw6 R_S
      √(d ^ 2 + ((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2) - 2 * d * (p.1 * cos p.2)))
      (fun p : ℝ × ℝ ↦ f_pol p.2 p.1) (Ioc 0 R_D ×ˢ Ioo (-π) π) := by
    rintro ⟨r, β⟩ _; dsimp only [f_pol]
    rw [show (r * cos β) ^ 2 + (r * sin β) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * cos_sq_add_sin_sq β,
      show 2 * d * (r * cos β) = 2 * d * r * cos β by ring]; ring
  rw [setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) hcongr_pol]
  have hcont_box := continuousOn_diskSpherePolar hR_D hR_S hd
  have hint_sub : ∀ s : Set ℝ, s ⊆ Icc (-π) π → Integrable (fun p : ℝ × ℝ ↦ f_pol p.2 p.1)
      ((volume.restrict (Ioc 0 R_D)).prod (volume.restrict s)) := fun s hs ↦ by
    rw [Measure.prod_restrict, ← show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
    exact (hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self hs)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, integral_prod_symm _ (hint_sub _ Ioo_subset_Icc_self),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  let g_β : ℝ → ℝ := fun β ↦ ∫ r in (0 : ℝ)..R_D, f_pol β r
  simp_rw [show ∀ β : ℝ, (∫ r in Ioc 0 R_D, f_pol β r) = g_β β from fun β ↦
    (intervalIntegral.integral_of_le hR_D.le).symm]
  have hg_even : ∀ β : ℝ, g_β (-β) = g_β β := fun β ↦ by simp only [g_β, f_pol, cos_neg]
  have hg_int : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc (-π) π → IntervalIntegrable g_β volume a b := by
    intro a b hab hsub_ab; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
    simpa only [g_β, intervalIntegral.integral_of_le hR_D.le] using
      (hint_sub (Ioc a b) (Ioc_subset_Icc_self.trans hsub_ab)).integral_prod_right
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_int (-π) 0 (by linarith [pi_pos]) (Icc_subset_Icc_right pi_pos.le))
    (hg_int 0 π pi_pos.le (Icc_subset_Icc_left (by linarith [pi_pos])))]
  have hneg_eq : (∫ β in (-π)..0, g_β β) = ∫ β in (0 : ℝ)..π, g_β β := by
    simpa only [neg_zero, hg_even] using
      (intervalIntegral.integral_comp_neg (f := g_β) (a := (0 : ℝ)) (b := π)).symm
  rw [hneg_eq, two_mul]
/-- Exact 5D Euclidean Bochner integral for the perpendicular disk--solid-sphere van der Waals
(`m = 6`) potential (`⟪c_D - c_S, t⟫ = 0`, `R_D + R_S < ‖c_D - c_S‖`). -/
theorem integral_disk_closedBall_perp_inv_pow_six
    (c_D e₁ e₂ t c_S : EuclideanSpace ℝ (Fin 3)) (R_D R_S : ℝ)
    (hR_D : 0 < R_D) (hR_S : 0 < R_S) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0)
    (hperp : ⟪c_D - c_S, t⟫ = 0) (hd : R_D + R_S < ‖c_D - c_S‖) :
    (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D,
      ∫ y in Metric.closedBall c_S R_S, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
      diskSphereLaw6 ‖c_D - c_S‖ R_D R_S := by
  set d := ‖c_D - c_S‖; have hd_pos : 0 < d := by linarith
  have hv := orthonormal_frame_three_local he₁ he₂ ht he₁₂ he₁t he₂t
  let B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hv (by simp)).toOrthonormalBasis (by simpa using hv)
  set a₁ := ⟪e₁, c_D - c_S⟫; set a₂ := ⟪e₂, c_D - c_S⟫
  have ht_zero : ⟪t, c_D - c_S⟫ = 0 := by rwa [real_inner_comm]
  have ha_sq : a₁ ^ 2 + a₂ ^ 2 = d ^ 2 := by
    have hsum := B.sum_sq_inner_right (c_D - c_S); rw [Fin.sum_univ_three] at hsum
    have hsum' : a₁ ^ 2 + a₂ ^ 2 + ⟪t, c_D - c_S⟫ ^ 2 = d ^ 2 := by simpa [B, a₁, a₂, d] using hsum
    rw [ht_zero] at hsum'; linarith
  have hdiff_decomp : c_D - c_S = a₁ • e₁ + a₂ • e₂ := by
    have hrepr := B.sum_repr' (c_D - c_S); rw [Fin.sum_univ_three] at hrepr
    simpa [B, a₁, a₂, ht_zero] using hrepr.symm
  have hnorm_disk : ∀ u : EuclideanSpace ℝ (Fin 2), ‖diskParam c_D e₁ e₂ u - c_S‖ ^ 2 =
      d ^ 2 + (u 0 ^ 2 + u 1 ^ 2) + 2 * (u 0 * a₁ + u 1 * a₂) := by
    intro u; have hvec : diskParam c_D e₁ e₂ u - c_S = (a₁ + u 0) • e₁ + (a₂ + u 1) • e₂ := by
      rw [diskParam_def]; calc c_D + u 0 • e₁ + u 1 • e₂ - c_S
        _ = (c_D - c_S) + u 0 • e₁ + u 1 • e₂ := by abel
        _ = (a₁ + u 0) • e₁ + (a₂ + u 1) • e₂ := by rw [hdiff_decomp]; module
    rw [hvec, @norm_add_sq_real (EuclideanSpace ℝ (Fin 3)), norm_smul, norm_smul, he₁, he₂,
      mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero,
      mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination ha_sq
  have hinner : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D,
      (∫ y in Metric.closedBall c_S R_S, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
        pointSphereLaw6 R_S ‖diskParam c_D e₁ e₂ u - c_S‖ := by
    intro u hu; rw [mem_closedBall_zero_iff] at hu
    have hge := norm_diskParam_sub_ge (c_D := c_D) (c_S := c_S) (u := u) he₁ he₂ he₁₂
    exact integral_closedBall_inv_pow_six c_S _ R_S hR_S.le (by linarith)
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hinner]
  let w₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![-a₁ / d, -a₂ / d]
  let w₂ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![a₂ / d, -a₁ / d]
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (-a₁ / d) ^ 2 + (-a₂ / d) ^ 2 = 1; field_simp [hd_pos.ne']; linarith [ha_sq]
    nlinarith [norm_nonneg w₁]
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (a₂ / d) ^ 2 + (-a₁ / d) ^ 2 = 1; field_simp [hd_pos.ne']; linarith [ha_sq]
    nlinarith [norm_nonneg w₂]
  have hw₁₂ : ⟪w₁, w₂⟫ = 0 := by
    simp only [w₁, w₂, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hw_orth : Orthonormal ℝ ![w₁, w₂] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simp [hw₁_norm]
    · simp [hw₁₂]
    · dsimp; rw [real_inner_comm]; exact hw₁₂
    · simp [hw₂_norm]
  let B₂ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank hw_orth (by simp)).toOrthonormalBasis
      (by simpa using hw_orth)
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := B₂.repr.symm
  have hQ_mp : MeasurePreserving Q.toHomeomorph.toMeasurableEquiv volume volume :=
    Q.measurePreserving
  have hQ_ball : Q.toHomeomorph.toMeasurableEquiv ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D := by ext v; simp
  rw [← hQ_mp.setIntegral_preimage_emb Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    hQ_ball]
  have hcongr_Q : EqOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      pointSphereLaw6 R_S ‖diskParam c_D e₁ e₂ (Q.toHomeomorph.toMeasurableEquiv v) - c_S‖)
      (fun v ↦ pointSphereLaw6 R_S √(d ^ 2 + (v 0 ^ 2 + v 1 ^ 2) - 2 * d * v 0))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D) := by
    intro v _; change pointSphereLaw6 R_S ‖diskParam c_D e₁ e₂ (Q v) - c_S‖ = _
    have hsum : Q v = v 0 • w₁ + v 1 • w₂ := by
      have hs := B₂.sum_repr_symm v; rw [Fin.sum_univ_two] at hs; simp [Q, B₂, ← hs]
    have hv0 : (Q v) 0 = v 0 * (-a₁ / d) + v 1 * (a₂ / d) := by rw [hsum]; rfl
    have hv1 : (Q v) 1 = v 0 * (-a₂ / d) + v 1 * (-a₁ / d) := by rw [hsum]; rfl
    have hdot : (Q v) 0 * a₁ + (Q v) 1 * a₂ = -(d * v 0) := by
      rw [hv0, hv1]; field_simp [hd_pos.ne']; linear_combination -(v 0 * ha_sq)
    have hsq_pres : (Q v) 0 ^ 2 + (Q v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      have h1 : ‖Q v‖ ^ 2 = ‖v‖ ^ 2 := by rw [Q.norm_map v]
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two] at h1; exact h1
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_disk (Q v), hsq_pres, hdot]; congr 2; ring
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hcongr_Q,
    integral_closedBall2D_polar_diskSphere hR_D hR_S hd,
    integral_disk_closedBall_perp_polar_eq hR_D hR_S hd]

/-! ### Section 3: Perpendicular Disk–Spherical-Shell Potential -/
/-- Exact perpendicular disk--spherical-shell van der Waals (`m = 6`) interaction law for a disk of
radius `R_D` and a spherical shell of midsurface radius `R_SS` and thickness `h` at distance `d`. -/
def diskSphericalShellLaw6 (d R_D R_SS h : ℝ) : ℝ :=
  diskSphereLaw6 d R_D (R_SS + h / 2) - diskSphereLaw6 d R_D (R_SS - h / 2)
theorem diskSphericalShellLaw6_def (d R_D R_SS h : ℝ) : diskSphericalShellLaw6 d R_D R_SS h =
    diskSphereLaw6 d R_D (R_SS + h / 2) - diskSphereLaw6 d R_D (R_SS - h / 2) := by rfl
@[simp, grind =] theorem diskSphericalShellLaw6_apply (d R_D R_SS h : ℝ) :
    diskSphericalShellLaw6 d R_D R_SS h =
      diskSphereLaw6 d R_D (R_SS + h / 2) - diskSphereLaw6 d R_D (R_SS - h / 2) := by rfl
/-- Measure-theoretic decomposition of a 3D spherical shell as the set difference of its outer and
inner closed balls (up to the null inner boundary sphere). -/
theorem sphericalShell3D_ae_eq_closedBall_sdiff (c_S : EuclideanSpace ℝ (Fin 3)) (R_SS h : ℝ) :
    sphericalShell3D c_S R_SS h =ᵐ[volume]
      Metric.closedBall c_S (R_SS + h / 2) \ Metric.closedBall c_S (R_SS - h / 2) := by
  have hsub1 : sphericalShell3D c_S R_SS h \
      (Metric.closedBall c_S (R_SS + h / 2) \ Metric.closedBall c_S (R_SS - h / 2)) ⊆
      Metric.sphere c_S (R_SS - h / 2) := by
    intro y hy; simp only [Set.mem_sdiff, mem_sphericalShell3D, Metric.mem_closedBall, dist_eq_norm,
      not_and, not_not] at hy; rw [Metric.mem_sphere, dist_eq_norm]; linarith [hy.1.1, hy.2 hy.1.2]
  have hsub2 : (Metric.closedBall c_S (R_SS + h / 2) \ Metric.closedBall c_S (R_SS - h / 2)) \
      sphericalShell3D c_S R_SS h = ∅ := by
    ext y; simp only [Set.mem_sdiff, Metric.mem_closedBall, mem_sphericalShell3D, dist_eq_norm,
      mem_empty_iff_false, iff_false]; rintro ⟨⟨h_out, h_in⟩, h_not⟩
    exact h_not ⟨le_of_not_ge h_in, h_out⟩
  refine ae_eq_set.mpr ⟨measure_mono_null hsub1 (Measure.addHaar_sphere volume c_S _), ?_⟩
  rw [hsub2, measure_empty]
/-- Exact 3D Bochner integral of `‖x - y‖ ^ (-6 : ℤ)` over a spherical shell `sphericalShell3D`
for any exterior point `x` (`R_SS + h / 2 < ‖x - c_S‖`). -/
theorem integral_sphericalShell3D_inv_pow_six (c_S x : EuclideanSpace ℝ (Fin 3)) (R_SS h : ℝ)
    (hh : 0 < h) (hR_SS : h ≤ 2 * R_SS) (hx : R_SS + h / 2 < ‖x - c_S‖) :
    ∫ y in sphericalShell3D c_S R_SS h, ‖x - y‖ ^ (-6 : ℤ) =
      pointSphereLaw6 (R_SS + h / 2) ‖x - c_S‖ - pointSphereLaw6 (R_SS - h / 2) ‖x - c_S‖ := by
  have hint_out : IntegrableOn (fun y ↦ ‖x - y‖ ^ (-6 : ℤ))
      (Metric.closedBall c_S (R_SS + h / 2)) := by
    refine (ContinuousOn.zpow₀ (by fun_prop) (-6) fun y hy ↦ Or.inl ?_).integrableOn_compact
      (isCompact_closedBall c_S (R_SS + h / 2))
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have htri : ‖x - c_S‖ ≤ ‖x - y‖ + ‖y - c_S‖ := by simpa using norm_add_le (x - y) (y - c_S)
    exact (by linarith : 0 < ‖x - y‖).ne'
  rw [setIntegral_congr_set (sphericalShell3D_ae_eq_closedBall_sdiff c_S R_SS h),
    setIntegral_sdiff Metric.isClosed_closedBall.measurableSet hint_out
      (Metric.closedBall_subset_closedBall (by linarith)),
    integral_closedBall_inv_pow_six c_S x (R_SS + h / 2) (by linarith) hx,
    integral_closedBall_inv_pow_six c_S x (R_SS - h / 2) (by linarith) (by linarith)]
/-- Exact 5D Euclidean Bochner integral for the perpendicular disk--spherical-shell van der Waals
(`m = 6`) potential. -/
theorem integral_disk_sphericalShell3D_perp_inv_pow_six
    (c_D e₁ e₂ t c_S : EuclideanSpace ℝ (Fin 3)) (R_D R_SS h : ℝ)
    (hR_D : 0 < R_D) (hh : 0 < h) (hR_SS : h < 2 * R_SS)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ht : ‖t‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (he₁t : ⟪e₁, t⟫ = 0) (he₂t : ⟪e₂, t⟫ = 0)
    (hperp : ⟪c_D - c_S, t⟫ = 0) (hd : R_D + R_SS + h / 2 < ‖c_D - c_S‖) :
    (∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D,
      ∫ y in sphericalShell3D c_S R_SS h, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) =
      diskSphericalShellLaw6 ‖c_D - c_S‖ R_D R_SS h := by
  have hunorm : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D,
      R_SS + h / 2 < ‖diskParam c_D e₁ e₂ u - c_S‖ := by
    intro u hu; rw [mem_closedBall_zero_iff] at hu
    have := norm_diskParam_sub_ge (c_D := c_D) (c_S := c_S) (u := u) he₁ he₂ he₁₂; linarith
  have hpt : EqOn
      (fun u ↦ ∫ y in sphericalShell3D c_S R_SS h, ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ))
      (fun u ↦ (∫ y in Metric.closedBall c_S (R_SS + h / 2),
          ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ)) -
        ∫ y in Metric.closedBall c_S (R_SS - h / 2), ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D) := by
    intro u hu; dsimp only; have hx := hunorm u hu
    rw [integral_sphericalShell3D_inv_pow_six c_S _ R_SS h hh hR_SS.le hx,
      integral_closedBall_inv_pow_six c_S _ (R_SS + h / 2) (by linarith) hx,
      integral_closedBall_inv_pow_six c_S _ (R_SS - h / 2) (by linarith) (by linarith)]
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hpt]
  have hcont_disk : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ diskParam c_D e₁ e₂ u) := by
    rw [show (fun u ↦ diskParam c_D e₁ e₂ u) = fun u : EuclideanSpace ℝ (Fin 2) ↦
      c_D + u 0 • e₁ + u 1 • e₂ by ext u i; rw [diskParam_def] ]
    have hc0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    fun_prop
  have hint_ball : ∀ R' : ℝ, 0 < R' → R_D + R' < ‖c_D - c_S‖ →
      IntegrableOn (fun u ↦ ∫ y in Metric.closedBall c_S R', ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D) := by
    intro R' hR' hd'; have heq : EqOn
        (fun u ↦ ∫ y in Metric.closedBall c_S R', ‖diskParam c_D e₁ e₂ u - y‖ ^ (-6 : ℤ))
        (fun u ↦ (4 * π * R' ^ 3) / (3 * (‖diskParam c_D e₁ e₂ u - c_S‖ ^ 2 - R' ^ 2) ^ 3))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_D) := by
      intro u hu; rw [mem_closedBall_zero_iff] at hu
      have := norm_diskParam_sub_ge (c_D := c_D) (c_S := c_S) (u := u) he₁ he₂ he₁₂
      exact integral_closedBall_inv_pow_six c_S _ R' hR'.le (by linarith)
    refine ((ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
      fun u hu ↦ ?_).integrableOn_compact (isCompact_closedBall 0 R_D)).congr_fun heq.symm
      Metric.isClosed_closedBall.measurableSet
    rw [mem_closedBall_zero_iff] at hu
    have := norm_diskParam_sub_ge (c_D := c_D) (c_S := c_S) (u := u) he₁ he₂ he₁₂
    have hgt : R' < ‖diskParam c_D e₁ e₂ u - c_S‖ := by linarith
    have hdiff : 0 < ‖diskParam c_D e₁ e₂ u - c_S‖ ^ 2 - R' ^ 2 := (by nlinarith); positivity
  rw [integral_sub (hint_ball (R_SS + h / 2) (by linarith) (by linarith))
      (hint_ball (R_SS - h / 2) (by linarith) (by linarith)),
    integral_disk_closedBall_perp_inv_pow_six c_D e₁ e₂ t c_S R_D (R_SS + h / 2)
      hR_D (by linarith) he₁ he₂ ht he₁₂ he₁t he₂t hperp (by linarith),
    integral_disk_closedBall_perp_inv_pow_six c_D e₁ e₂ t c_S R_D (R_SS - h / 2)
      hR_D (by linarith) he₁ he₂ ht he₁₂ he₁t he₂t hperp (by linarith), diskSphericalShellLaw6_def]

/-! ### Section 4: Short-Range Asymptotics (`g → 0⁺`) and `< 1%` Accuracy Characterization -/
private theorem tendsto_rpow_mul_zero_of_continuousAt {f : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hf : ContinuousAt f 0) : Tendsto (fun g ↦ g ^ α * f g) (𝓝[>] 0) (𝓝 0) := by
  have hg : ContinuousAt (fun g : ℝ ↦ g ^ α) 0 :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le).continuousAt
  have hm : ContinuousAt (fun g ↦ g ^ α * f g) 0 := hg.mul hf
  have hcw : Tendsto (fun g ↦ g ^ α * f g) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ α * f 0)) := hm.continuousWithinAt
  simpa [Real.zero_rpow hα.ne'] using hcw
private theorem tendsto_rpow_mul_diskSphereLaw6 {R_D R_out : ℝ}
    (hR_D : 0 < R_D) (hR_out : 0 < R_out) :
    Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) * diskSphereLaw6 (g + R_D + R_out) R_D R_out)
      (𝓝[>] 0) (𝓝 ((π ^ 2 / (12 * √2)) * √(R_D * R_out / (R_D + R_out)))) := by
  let P : ℝ → ℝ := fun g ↦ (g + 2 * (R_D + R_out)) * ((g + R_D + R_out) ^ 2 - (R_D - R_out) ^ 2)
  let N : ℝ → ℝ := fun g ↦ diskSphereNumPoly (g + R_D + R_out) R_out (R_D ^ 2)
  let H : ℝ → ℝ := fun g ↦ (π ^ 2 / (3 * R_out)) * (g ^ ((3 : ℝ) / 2) + N g / (P g) ^ ((3 : ℝ) / 2))
  have hP0 : 0 < P 0 := by
    rw [show P 0 = 8 * R_D * R_out * (R_D + R_out) by simp only [P]; ring]; positivity
  have hcont_H : ContinuousAt H 0 := by
    refine ContinuousAt.mul continuousAt_const (ContinuousAt.add
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by norm_num)).continuousAt ?_)
    have hN_c : Continuous N := by simp only [N, diskSphereNumPoly]; fun_prop
    have hP_c : Continuous P := by simp only [P]; fun_prop
    exact ContinuousAt.div hN_c.continuousAt
      (Continuous.rpow_const hP_c fun _ ↦ Or.inr (by norm_num)).continuousAt
      (Real.rpow_pos_of_pos hP0 _).ne'
  have heq_Ioi : ∀ g ∈ Ioi (0 : ℝ),
      g ^ ((3 : ℝ) / 2) * diskSphereLaw6 (g + R_D + R_out) R_D R_out = H g := by
    intro g (hg : 0 < g)
    have hP_pos : 0 < P g := by
      rw [show P g = (g + 2 * (R_D + R_out)) * (g ^ 2 + 2 * g * (R_D + R_out) + 4 * R_D * R_out) by
        simp only [P]; ring]; positivity
    simp only [diskSphereLaw6_def, H, N, diskSphereNumPoly]
    rw [show ((g + R_D + R_out) ^ 2 - (R_D + R_out) ^ 2) *
      ((g + R_D + R_out) ^ 2 - (R_D - R_out) ^ 2) = g * P g by simp only [P]; ring,
      Real.mul_rpow hg.le hP_pos.le]
    have hg_rpow : g ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    have hP_rpow : (P g) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hP_pos _).ne'
    field_simp [hR_out.ne', hg_rpow, hP_rpow]
  have hH0 : H 0 = (π ^ 2 / (12 * √2)) * √(R_D * R_out / (R_D + R_out)) := by
    simp only [H]; rw [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), zero_add,
      show N 0 = 4 * R_D ^ 2 * R_out ^ 3 * (R_D + R_out) by simp only [N, diskSphereNumPoly]; ring,
      rpow_three_halves_eq_sqrt_cube_local hP0.le,
      show P 0 = (8 * (R_D * R_out)) * (R_D + R_out) by simp only [P]; ring]
    have hsum_pos : 0 < R_D + R_out := by positivity
    have hprod_pos : 0 < R_D * R_out := by positivity
    have hs8 : √((8 * (R_D * R_out)) * (R_D + R_out)) =
        2 * √2 * √(R_D * R_out) * √(R_D + R_out) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8),
        show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hs8, Real.sqrt_div hprod_pos.le, show (2 * √2 * √(R_D * R_out) * √(R_D + R_out)) ^ 3 =
        8 * √2 ^ 2 * √(R_D * R_out) ^ 2 * √(R_D + R_out) ^ 2 *
          (√2 * √(R_D * R_out) * √(R_D + R_out)) by ring,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hprod_pos.le, Real.sq_sqrt hsum_pos.le]
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsp : √(R_D * R_out) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
    have hss : √(R_D + R_out) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    field_simp [hR_out.ne', hs2, hsp, hss, hprod_pos.ne', hsum_pos.ne']
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [← hH0]; exact hcont_H.continuousWithinAt.congr'
    (eventually_nhdsWithin_of_forall fun g hg ↦ (heq_Ioi g hg).symm)
private theorem tendsto_rpow_mul_inner_diskSphereLaw6 {R_D R_SS h : ℝ}
    (hR_D : 0 < R_D) (hh : 0 < h) (hR_SS : h < 2 * R_SS) :
    Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) *
      diskSphereLaw6 (g + R_D + R_SS + h / 2) R_D (R_SS - h / 2)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_rpow_mul_zero_of_continuousAt (by norm_num) ?_
  have hden0 : 0 < ((0 + R_D + R_SS + h / 2) ^ 2 - (R_D + (R_SS - h / 2)) ^ 2) *
      ((0 + R_D + R_SS + h / 2) ^ 2 - (R_D - (R_SS - h / 2)) ^ 2) := by
    rw [show ((0 + R_D + R_SS + h / 2) ^ 2 - (R_D + (R_SS - h / 2)) ^ 2) *
      ((0 + R_D + R_SS + h / 2) ^ 2 - (R_D - (R_SS - h / 2)) ^ 2) =
      h * (2 * R_D + 2 * R_SS) * (2 * R_SS) * (2 * R_D + h) by ring]
    have : 0 < R_SS := (by linarith); positivity
  simp only [diskSphereLaw6_def]
  refine ContinuousAt.mul continuousAt_const (ContinuousAt.add continuousAt_const ?_)
  exact ContinuousAt.div (Continuous.continuousAt (by fun_prop))
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).continuousAt
    (Real.rpow_pos_of_pos hden0 _).ne'
private theorem tendsto_rpow_mul_diskSphericalShellLaw6 {R_D R_SS h : ℝ}
    (hR_D : 0 < R_D) (hh : 0 < h) (hR_SS : h < 2 * R_SS) :
    Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) *
      diskSphericalShellLaw6 (g + R_D + R_SS + h / 2) R_D R_SS h) (𝓝[>] 0)
      (𝓝 ((π ^ 2 / (12 * √2)) * √(R_D * (R_SS + h / 2) / (R_D + (R_SS + h / 2))))) := by
  have hout : Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) *
      diskSphereLaw6 (g + R_D + R_SS + h / 2) R_D (R_SS + h / 2)) (𝓝[>] 0)
      (𝓝 ((π ^ 2 / (12 * √2)) * √(R_D * (R_SS + h / 2) / (R_D + (R_SS + h / 2))))) := by
    simpa only [add_assoc] using tendsto_rpow_mul_diskSphereLaw6 hR_D (by linarith)
  simpa [diskSphericalShellLaw6_def, mul_sub] using
    hout.sub (tendsto_rpow_mul_inner_diskSphereLaw6 hR_D hh hR_SS)
/-- Short-range (`g → 0⁺`) limit showing that the relative difference between the perpendicular
disk--spherical-shell potential and the outer-radius disk--solid-sphere potential vanishes. -/
theorem tendsto_relDiff_diskSphericalShell_diskSphere
    {R_D R_SS h : ℝ} (hR_D : 0 < R_D) (hh : 0 < h) (hR_SS : h < 2 * R_SS) :
    Tendsto (fun g ↦ (diskSphericalShellLaw6 (g + R_D + R_SS + h / 2) R_D R_SS h -
      diskSphereLaw6 (g + R_D + R_SS + h / 2) R_D (R_SS + h / 2)) /
      diskSphericalShellLaw6 (g + R_D + R_SS + h / 2) R_D R_SS h) (𝓝[>] 0) (𝓝 0) := by
  have hR_out : 0 < R_SS + h / 2 := (by linarith); have hL_pos : 0 < (π ^ 2 / (12 * √2)) *
      √(R_D * (R_SS + h / 2) / (R_D + (R_SS + h / 2))) := by positivity
  have hnum : Tendsto (fun g ↦ -(g ^ ((3 : ℝ) / 2) *
      diskSphereLaw6 (g + R_D + R_SS + h / 2) R_D (R_SS - h / 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_mul_inner_diskSphereLaw6 hR_D hh hR_SS).neg
  have hdiv := hnum.div (tendsto_rpow_mul_diskSphericalShellLaw6 hR_D hh hR_SS) hL_pos.ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' (eventually_nhdsWithin_of_forall fun g (hg : 0 < g) ↦ ?_)
  simp only [Pi.div_apply, diskSphericalShellLaw6_def]
  have hg_ne : g ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  rw [show ∀ a b : ℝ, a - b - a = -b from fun a b ↦ by ring,
    neg_mul_eq_mul_neg, mul_div_mul_left _ _ hg_ne, neg_div]
private theorem continuousAt_shifted_diskHalfSpaceLaw6 {R_D h : ℝ} (hR_D : 0 < R_D) (hh : 0 < h) :
    ContinuousAt (fun g ↦ diskHalfSpaceLaw6 R_D (g + R_D + h) 1) 0 := by
  have hden0 : 0 < (0 + R_D + h) ^ 2 - R_D ^ 2 * 1 ^ 2 := by nlinarith
  simp only [diskHalfSpaceLaw6_def]; exact ContinuousAt.div continuousAt_const
    (ContinuousAt.mul continuousAt_const
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).continuousAt)
    (by positivity)
private theorem tendsto_rpow_mul_diskHalfSpaceLaw6 {R_D : ℝ} (hR_D : 0 < R_D) :
    Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) * diskHalfSpaceLaw6 R_D (g + R_D) 1)
      (𝓝[>] 0) (𝓝 ((π ^ 2 / (12 * √2)) * √R_D)) := by
  let H : ℝ → ℝ := fun g ↦ (π ^ 2 * R_D ^ 2) / (6 * (g + 2 * R_D) ^ ((3 : ℝ) / 2))
  have hcont : ContinuousAt H 0 := by
    refine ContinuousAt.div continuousAt_const (ContinuousAt.mul continuousAt_const
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).continuousAt) ?_
    have : 0 < (0 : ℝ) + 2 * R_D := (by linarith); positivity
  have heq_Ioi : ∀ g ∈ Ioi (0 : ℝ),
      g ^ ((3 : ℝ) / 2) * diskHalfSpaceLaw6 R_D (g + R_D) 1 = H g := by
    intro g (hg : 0 < g); simp only [diskHalfSpaceLaw6_def, H]
    rw [show (g + R_D) ^ 2 - R_D ^ 2 * 1 ^ 2 = g * (g + 2 * R_D) by ring,
      Real.mul_rpow hg.le (by positivity)]
    have hg_ne : g ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    have hp_ne : (g + 2 * R_D) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    field_simp [hg_ne, hp_ne]
  have hH0 : H 0 = (π ^ 2 / (12 * √2)) * √R_D := by
    simp only [H, zero_add]; rw [rpow_three_halves_eq_sqrt_cube_local (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (√2 * √R_D) ^ 3 = √2 ^ 2 * √R_D ^ 2 * (√2 * √R_D) by ring,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hR_D.le]
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsR : √R_D ≠ 0 := (Real.sqrt_pos.mpr hR_D).ne'
    field_simp [hs2, hsR, hR_D.ne']; rw [Real.sq_sqrt hR_D.le]; ring
  rw [← hH0]; exact hcont.continuousWithinAt.congr'
    (eventually_nhdsWithin_of_forall fun g hg ↦ (heq_Ioi g hg).symm)
/-- Closed-form short-range (`g → 0⁺`) relative error limit `1 - √(1 + 2 * R_D / (h + 2 * R_SS))`
between the perpendicular disk--spherical-shell and disk--plate interaction potentials. -/
def diskPlateRelErrorLimit (R_D R_SS h : ℝ) : ℝ := 1 - √(1 + 2 * R_D / (h + 2 * R_SS))
theorem diskPlateRelErrorLimit_def (R_D R_SS h : ℝ) :
    diskPlateRelErrorLimit R_D R_SS h = 1 - √(1 + 2 * R_D / (h + 2 * R_SS)) := by rfl
@[simp, grind =] theorem diskPlateRelErrorLimit_apply (R_D R_SS h : ℝ) :
    diskPlateRelErrorLimit R_D R_SS h = 1 - √(1 + 2 * R_D / (h + 2 * R_SS)) := by rfl
/-- Exact short-range (`g → 0⁺`) limit of the relative error when approximating the perpendicular
disk--spherical-shell potential by the perpendicular disk--infinite-plate potential. -/
theorem tendsto_relError_diskSphericalShell_diskPlate
    {R_D R_SS h : ℝ} (hR_D : 0 < R_D) (hh : 0 < h) (hR_SS : h < 2 * R_SS) :
    Tendsto (fun g ↦ (diskSphericalShellLaw6 (g + R_D + R_SS + h / 2) R_D R_SS h -
      diskPlateLaw6 R_D (g + R_D + h / 2) 1 h) /
      diskSphericalShellLaw6 (g + R_D + R_SS + h / 2) R_D R_SS h)
      (𝓝[>] 0) (𝓝 (1 - √(1 + 2 * R_D / (h + 2 * R_SS)))) := by
  have hR_out : 0 < R_SS + h / 2 := by linarith
  let L_SS := (π ^ 2 / (12 * √2)) * √(R_D * (R_SS + h / 2) / (R_D + (R_SS + h / 2)))
  let L_PT := (π ^ 2 / (12 * √2)) * √R_D; have hL_SS_pos : 0 < L_SS := by positivity
  have hSS := tendsto_rpow_mul_diskSphericalShellLaw6 hR_D hh hR_SS
  have hPT : Tendsto (fun g ↦ g ^ ((3 : ℝ) / 2) *
      diskPlateLaw6 R_D (g + R_D + h / 2) 1 h) (𝓝[>] 0) (𝓝 L_PT) := by
    rw [show (fun g ↦ g ^ ((3 : ℝ) / 2) * diskPlateLaw6 R_D (g + R_D + h / 2) 1 h) =
      fun g ↦ g ^ ((3 : ℝ) / 2) * diskHalfSpaceLaw6 R_D (g + R_D) 1 -
        g ^ ((3 : ℝ) / 2) * diskHalfSpaceLaw6 R_D (g + R_D + h) 1 by
      ext g; rw [diskPlateLaw6_def, show g + R_D + h / 2 - h / 2 = g + R_D by ring,
        show g + R_D + h / 2 + h / 2 = g + R_D + h by ring, mul_sub] ]
    simpa [L_PT] using (tendsto_rpow_mul_diskHalfSpaceLaw6 hR_D).sub
      (tendsto_rpow_mul_zero_of_continuousAt (by norm_num)
        (continuousAt_shifted_diskHalfSpaceLaw6 hR_D hh))
  have hquot := (hSS.sub hPT).div hSS hL_SS_pos.ne'
  have hlim_eq : (L_SS - L_PT) / L_SS = 1 - √(1 + 2 * R_D / (h + 2 * R_SS)) := by
    rw [sub_div, div_self hL_SS_pos.ne']; congr 1; simp only [L_SS, L_PT]
    have hc_pos : 0 < π ^ 2 / (12 * √2) := by positivity
    rw [mul_div_mul_left _ _ hc_pos.ne', Real.sqrt_div (by positivity), Real.sqrt_mul hR_D.le]
    have hsR : √R_D ≠ 0 := (Real.sqrt_pos.mpr hR_D).ne'
    have hsOut : √(R_SS + h / 2) ≠ 0 := (Real.sqrt_pos.mpr hR_out).ne'
    have hsSum : √(R_D + (R_SS + h / 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show √R_D / (√R_D * √(R_SS + h / 2) / √(R_D + (R_SS + h / 2))) =
      √(R_D + (R_SS + h / 2)) / √(R_SS + h / 2) by field_simp [hsR, hsOut, hsSum],
      ← Real.sqrt_div (by positivity)]
    congr 1; have h2R_ne : h + 2 * R_SS ≠ 0 := by linarith
    rw [one_add_div h2R_ne, div_eq_div_iff hR_out.ne' h2R_ne]; ring
  rw [hlim_eq] at hquot
  refine hquot.congr' (eventually_nhdsWithin_of_forall fun g (hg : 0 < g) ↦ ?_)
  simp only [Pi.div_apply]; have hg_ne : g ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  rw [← mul_sub, mul_div_mul_left _ _ hg_ne]
/-- Exact algebraic equivalence characterizing when the short-range relative error limit between
the disk--spherical-shell and disk--plate potentials is strictly below `1%` (`1 / 100`). -/
theorem abs_diskPlateRelErrorLimit_lt_one_percent_iff
    {R_D R_SS h : ℝ} (hR_D : 0 < R_D) (hR_SS : 0 < R_SS) (hh : 0 < h) :
    |diskPlateRelErrorLimit R_D R_SS h| < 1 / 100 ↔
      (20000 / 201 : ℝ) * R_D < h + 2 * R_SS := by
  rw [diskPlateRelErrorLimit_def]; have hden : 0 < h + 2 * R_SS := by linarith
  have hpos_div : 0 < 2 * R_D / (h + 2 * R_SS) := div_pos (by linarith) hden
  have hsqrt_gt_one : 1 < √(1 + 2 * R_D / (h + 2 * R_SS)) :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith)
  rw [abs_of_neg (by linarith), neg_sub]; constructor
  · intro hlt
    have h2 : 1 + 2 * R_D / (h + 2 * R_SS) < (101 / 100 : ℝ) ^ 2 :=
      (Real.sqrt_lt' (by norm_num)).mp (by linarith)
    have h3 : 2 * R_D / (h + 2 * R_SS) < 201 / 10000 := by linarith
    rw [div_lt_iff₀ hden] at h3; linarith
  · intro hlt
    have h1 : 2 * R_D / (h + 2 * R_SS) < 201 / 10000 := by rw [div_lt_iff₀ hden]; linarith
    have h2 : √(1 + 2 * R_D / (h + 2 * R_SS)) < 101 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
/-- Whenever `50 * R_D ≤ R_SS` (with `0 < R_D` and `0 < h`), the short-range relative error limit
magnitude is strictly below `1%` (`1 / 100`). -/
theorem abs_diskPlateRelErrorLimit_lt_one_percent_of_ratio_ge_fifty
    {R_D R_SS h : ℝ} (hR_D : 0 < R_D) (hh : 0 < h) (hratio : 50 * R_D ≤ R_SS) :
    |diskPlateRelErrorLimit R_D R_SS h| < 1 / 100 := by
  rw [abs_diskPlateRelErrorLimit_lt_one_percent_iff hR_D (by linarith) hh]; linarith
/-- Concrete witness at `R_D = 1, R_SS = 20, h = 1 / 10` (`R_SS / R_D = 20 > 10`) where the
short-range relative error limit magnitude strictly exceeds `1%` (`1 / 100`). -/
theorem erratum_diskPlateRelErrorLimit_gt_one_percent :
    (1 / 100 : ℝ) < |diskPlateRelErrorLimit 1 20 (1 / 10)| := by
  rw [diskPlateRelErrorLimit_def, show (1 : ℝ) + 2 * 1 / (1 / 10 + 2 * 20) = 421 / 401 by norm_num]
  have hgt_one : 1 < √(421 / 401 : ℝ) := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  rw [abs_of_neg (by linarith), neg_sub]
  have hgt_101 : (101 / 100 : ℝ) < √(421 / 401 : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith
/-- For sufficiently small positive gaps `g > 0` at `R_D = 1, R_SS = 20, h = 1 / 10`, the finite-gap
relative error between the disk--spherical-shell and disk--plate potentials exceeds `1%`. -/
theorem eventually_relError_diskSphericalShell_diskPlate_gt_one_percent :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), (1 / 100 : ℝ) <
      |(diskSphericalShellLaw6 (g + 1 + 20 + (1 / 10 : ℝ) / 2) 1 20 (1 / 10) -
        diskPlateLaw6 1 (g + 1 + (1 / 10 : ℝ) / 2) 1 (1 / 10)) /
        diskSphericalShellLaw6 (g + 1 + 20 + (1 / 10 : ℝ) / 2) 1 20 (1 / 10)| := by
  have ht := (tendsto_relError_diskSphericalShell_diskPlate
    (R_D := 1) (R_SS := 20) (h := 1 / 10) (by norm_num) (by norm_num) (by norm_num)).abs
  rw [← diskPlateRelErrorLimit_def] at ht
  exact ht.eventually (isOpen_Ioi.mem_nhds erratum_diskPlateRelErrorLimit_gt_one_percent)

/-! ### Section 5: Logarithmic True Scaling Factor and Short-Range Scaling Laws -/
/-- True scaling factor `(p / f p) * deriv f p` of a gap-dependent potential `f` at gap `p`. -/
def trueScalingFactor (f : ℝ → ℝ) (p : ℝ) : ℝ := (p / f p) * deriv f p
theorem trueScalingFactor_def (f : ℝ → ℝ) (p : ℝ) :
    trueScalingFactor f p = (p / f p) * deriv f p := by rfl
@[simp, grind =] theorem trueScalingFactor_apply (f : ℝ → ℝ) (p : ℝ) :
    trueScalingFactor f p = (p / f p) * deriv f p := by rfl
/-- Positive-convention scaling factor `-trueScalingFactor f p` for inverse-power gap potentials. -/
def scalingFactor (f : ℝ → ℝ) (p : ℝ) : ℝ := -trueScalingFactor f p
theorem scalingFactor_def (f : ℝ → ℝ) (p : ℝ) : scalingFactor f p = -trueScalingFactor f p := by rfl
@[simp, grind =] theorem scalingFactor_apply (f : ℝ → ℝ) (p : ℝ) :
    scalingFactor f p = -(p / f p * deriv f p) := by rfl
/-- Zero-order consistency as `ω → 1`: `f (ω * p) - ω ^ (trueScalingFactor f p) * f p → 0` for any
potential `f` differentiable at `p`. -/
theorem tendsto_sub_rpow_trueScalingFactor {f : ℝ → ℝ} {p : ℝ} (hdiff : DifferentiableAt ℝ f p) :
    Tendsto (fun ω : ℝ ↦ f (ω * p) - ω ^ (trueScalingFactor f p) * f p) (𝓝 1) (𝓝 0) := by
  have hc : Continuous (fun ω : ℝ ↦ ω * p) := by fun_prop
  have hmul : Tendsto (fun ω : ℝ ↦ ω * p) (𝓝 1) (𝓝 p) := by simpa [one_mul] using hc.tendsto 1
  have h1 : Tendsto (fun ω : ℝ ↦ f (ω * p)) (𝓝 1) (𝓝 (f p)) := hdiff.continuousAt.tendsto.comp hmul
  have h2_c : ContinuousAt (fun ω : ℝ ↦ ω ^ (trueScalingFactor f p) * f p) 1 :=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul continuousAt_const
  have h2 : Tendsto (fun ω : ℝ ↦ ω ^ (trueScalingFactor f p) * f p) (𝓝 1) (𝓝 (f p)) := by
    simpa [Real.one_rpow] using h2_c.tendsto
  simpa using h1.sub h2
/-- First-derivative characterization at `ω = 1`: for a potential `f` differentiable at `p` with
`f p ≠ 0`, `ω ↦ f (ω * p) - ω ^ s * f p` has zero derivative at `ω = 1` if and only if
`s = trueScalingFactor f p`. -/
theorem hasDerivAt_sub_rpow_zero_iff_eq_trueScalingFactor
    {f : ℝ → ℝ} {p s : ℝ} (hdiff : DifferentiableAt ℝ f p) (hf : f p ≠ 0) :
    HasDerivAt (fun ω : ℝ ↦ f (ω * p) - ω ^ s * f p) 0 1 ↔ s = trueScalingFactor f p := by
  have hd_left : HasDerivAt (fun ω : ℝ ↦ f (ω * p)) (deriv f p * p) 1 := by
    have hmul : HasDerivAt (fun ω : ℝ ↦ ω * p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const p
    have hfd : HasDerivAt f (deriv f p) (1 * p) := by simpa only [one_mul] using hdiff.hasDerivAt
    exact HasDerivAt.comp (h₂ := f) (h := fun ω : ℝ ↦ ω * p) 1 hfd hmul
  have hd_right : HasDerivAt (fun ω : ℝ ↦ ω ^ s * f p) (s * f p) 1 := by
    simpa [Real.one_rpow] using
      (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := s) (Or.inl one_ne_zero)).mul_const (f p)
  have hd := hd_left.sub hd_right; constructor
  · intro h0; have heq := hd.unique h0; rw [trueScalingFactor_def]; field_simp [hf]; linarith
  · rintro rfl; refine hd.congr_deriv ?_; rw [trueScalingFactor_def]; field_simp [hf]; ring
/-- On any pure inverse-power potential `r ↦ k_m * r ^ (-m)` (`k_m ≠ 0`, `0 < p`), the scaling
factor equals `m`. -/
theorem scalingFactor_inv_rpow {k_m m p : ℝ} (hk : k_m ≠ 0) (hp : 0 < p) :
    scalingFactor (fun r ↦ k_m * r ^ (-m)) p = m := by
  have hd : HasDerivAt (fun r : ℝ ↦ k_m * r ^ (-m)) (k_m * (-m * p ^ (-m - 1))) p :=
    (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul k_m
  rw [scalingFactor_apply, hd.deriv]
  have hp_rpow : p ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hp (-m)).ne'
  have hmul_pow : p * p ^ (-m - 1) = p ^ (-m) := by
    calc p * p ^ (-m - 1) = p ^ (1 : ℝ) * p ^ (-m - 1) := by rw [Real.rpow_one]
      _ = p ^ (1 + (-m - 1)) := (Real.rpow_add hp _ _).symm
      _ = p ^ (-m) := by congr 1; ring
  field_simp [hk, hp_rpow]; linear_combination m * hmul_pow
/-- Inverse-square force law `g ↦ C * g ^ (-2 : ℝ)` (`C ≠ 0`, `0 < g`) has exact scaling factor
`2`. -/
theorem scalingFactor_inv_sq {C g : ℝ} (hC : C ≠ 0) (hg : 0 < g) :
    scalingFactor (fun r ↦ C * r ^ (-2 : ℝ)) g = 2 := by
  simpa using scalingFactor_inv_rpow (m := 2) hC hg
private theorem tendsto_scalingFactor_sub_of_negligible {g₁ g₂ g₂' : ℝ → ℝ} {α L s : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hg₁_lim : Tendsto (fun x ↦ x ^ α * g₁ x) (𝓝[>] 0) (𝓝 L))
    (hsf_lim : Tendsto (scalingFactor g₁) (𝓝[>] 0) (𝓝 s))
    (hg₂_cont : ContinuousAt g₂ 0) (hg₂'_cont : ContinuousAt g₂' 0)
    (hd₁ : ∀ x > 0, DifferentiableAt ℝ g₁ x) (hd₂ : ∀ x > 0, HasDerivAt g₂ (g₂' x) x) :
    Tendsto (scalingFactor (fun x ↦ g₁ x - g₂ x)) (𝓝[>] 0) (𝓝 s) := by
  have hg₂_zero := tendsto_rpow_mul_zero_of_continuousAt hα hg₂_cont
  have hg₂'_zero : Tendsto (fun x ↦ x ^ α * (x * g₂' x)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_zero_of_continuousAt hα (continuousAt_id.mul hg₂'_cont)
  have hden : Tendsto (fun x ↦ x ^ α * g₁ x - x ^ α * g₂ x) (𝓝[>] 0) (𝓝 L) := by
    simpa using hg₁_lim.sub hg₂_zero
  have hnum : Tendsto (fun x ↦ scalingFactor g₁ x * (x ^ α * g₁ x) + x ^ α * (x * g₂' x))
      (𝓝[>] 0) (𝓝 (s * L)) := by simpa using (hsf_lim.mul hg₁_lim).add hg₂'_zero
  have hquot := hnum.div hden hL.ne'; rw [mul_div_cancel_right₀ s hL.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hg₁_lim.eventually (isOpen_Ioi.mem_nhds hL),
    hden.eventually (isOpen_Ioi.mem_nhds hL)] with x (hx : 0 < x) hpos1 hpos_den
  simp only [Pi.div_apply]; have hx_rpow : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hg₁_pos : 0 < g₁ x := pos_of_mul_pos_right hpos1 hx_rpow.le
  have hdiff_pos : 0 < g₁ x - g₂ x :=
    pos_of_mul_pos_right (by rwa [← mul_sub] at hpos_den) hx_rpow.le
  have hd_sub : HasDerivAt (fun y ↦ g₁ y - g₂ y) (deriv g₁ x - g₂' x) x :=
    (hd₁ x hx).hasDerivAt.sub (hd₂ x hx)
  simp only [scalingFactor_apply, hd_sub.deriv]
  field_simp [hx_rpow.ne', hg₁_pos.ne', hdiff_pos.ne']; ring
private theorem hasDerivAt_quad_gap (R_B g : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * x * R_B) (2 * g + 2 * R_B) g := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * g) g := by simpa using hasDerivAt_pow 2 g
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * R_B) (2 * R_B) g := by
    simpa [mul_assoc] using ((hasDerivAt_id g).mul_const R_B).const_mul 2
  exact h1.add h2
private theorem continuousAt_shifted_quad_rat {R_B h : ℝ} (hR : 0 < R_B) (hh : 0 < h)
    {p : ℝ → ℝ} (hp : Continuous p) (k : ℕ) :
    ContinuousAt (fun x : ℝ ↦ p x / (2 * √((x + h) ^ 2 + 2 * (x + h) * R_B) ^ k)) 0 := by
  have hq0 : 0 < (0 + h) ^ 2 + 2 * (0 + h) * R_B := by positivity
  exact ContinuousAt.div hp.continuousAt (ContinuousAt.mul continuousAt_const
    (ContinuousAt.pow (Continuous.sqrt (by fun_prop)).continuousAt k))
    (mul_ne_zero two_ne_zero (pow_ne_zero k (Real.sqrt_pos.mpr hq0).ne'))
private theorem hasDerivAt_diskHalfSpace_gap {R_B g : ℝ} (hR : 0 < R_B) (hg : 0 < g) :
    HasDerivAt (fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1)
      (-(π ^ 2 * R_B ^ 2 * (g + R_B)) / (2 * √(g ^ 2 + 2 * g * R_B) ^ 5)) g := by
  have hquad_pos : 0 < g ^ 2 + 2 * g * R_B := by positivity
  have hs_pos : 0 < √(g ^ 2 + 2 * g * R_B) := Real.sqrt_pos.mpr hquad_pos
  have hev : (fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1) =ᶠ[𝓝 g]
      fun x ↦ (π ^ 2 * R_B ^ 2) / (6 * √(x ^ 2 + 2 * x * R_B) ^ 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds hg] with x (hx : 0 < x); simp only [diskHalfSpaceLaw6_def]
    rw [show (x + R_B) ^ 2 - R_B ^ 2 * 1 ^ 2 = x ^ 2 + 2 * x * R_B by ring,
      rpow_three_halves_eq_sqrt_cube_local (by positivity)]
  have hden := (hasDerivAt_sqrt_pow 3 (hasDerivAt_quad_gap R_B g) hquad_pos).const_mul 6
  refine (((hasDerivAt_const g (π ^ 2 * R_B ^ 2)).div hden (by positivity)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  have hsq : √(g ^ 2 + 2 * g * R_B) ^ 2 = g ^ 2 + 2 * g * R_B := Real.sq_sqrt hquad_pos.le
  rw [show (3 : ℕ) - 1 = 2 from rfl, hsq,
    show (6 * √(g ^ 2 + 2 * g * R_B) ^ 3) ^ 2 = 36 * (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 3 by ring,
    show √(g ^ 2 + 2 * g * R_B) ^ 5 =
      √(g ^ 2 + 2 * g * R_B) * (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 2 by ring, hsq]
  field_simp [hs_pos.ne', hquad_pos.ne']; ring
/-- Exact closed-form scaling factor `3 * (g + R_B) / (g + 2 * R_B)` of the perpendicular
disk--half-space gap potential at any positive gap `g > 0`. -/
theorem scalingFactor_diskHalfSpace_gap_eq {R_B g : ℝ} (hR : 0 < R_B) (hg : 0 < g) :
    scalingFactor (fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1) g =
      3 * (g + R_B) / (g + 2 * R_B) := by
  rw [scalingFactor_apply, (hasDerivAt_diskHalfSpace_gap hR hg).deriv]
  simp only [diskHalfSpaceLaw6_def]; have hquad_pos : 0 < g ^ 2 + 2 * g * R_B := (by positivity)
  have hs_pos : 0 < √(g ^ 2 + 2 * g * R_B) := Real.sqrt_pos.mpr hquad_pos
  rw [show (g + R_B) ^ 2 - R_B ^ 2 * 1 ^ 2 = g ^ 2 + 2 * g * R_B by ring,
    rpow_three_halves_eq_sqrt_cube_local hquad_pos.le, show √(g ^ 2 + 2 * g * R_B) ^ 5 =
      √(g ^ 2 + 2 * g * R_B) ^ 3 * √(g ^ 2 + 2 * g * R_B) ^ 2 by ring, Real.sq_sqrt hquad_pos.le]
  have hg2 : g + 2 * R_B ≠ 0 := by positivity
  field_simp [hR.ne', hs_pos.ne', hquad_pos.ne', hg2, pi_ne_zero]; ring
/-- Short-range (`g → 0⁺`) scaling factor limit `3 / 2` for the perpendicular disk--half-space gap
potential. -/
theorem tendsto_scalingFactor_diskHalfSpace_gap {R_B : ℝ} (hR : 0 < R_B) :
    Tendsto (scalingFactor (fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1)) (𝓝[>] 0) (𝓝 (3 / 2)) := by
  have hcont : ContinuousAt (fun g : ℝ ↦ 3 * (g + R_B) / (g + 2 * R_B)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (by linarith))
  have ht : Tendsto (fun g : ℝ ↦ 3 * (g + R_B) / (g + 2 * R_B)) (𝓝[>] 0)
      (𝓝 (3 * (0 + R_B) / (0 + 2 * R_B))) := hcont.continuousWithinAt
  have h0 : 3 * ((0 : ℝ) + R_B) / (0 + 2 * R_B) = 3 / 2 := by field_simp [hR.ne']; ring
  rw [h0] at ht; exact ht.congr' (eventually_nhdsWithin_of_forall fun g hg ↦
    (scalingFactor_diskHalfSpace_gap_eq hR hg).symm)
private theorem hasDerivAt_diskHalfSpace_force {R_B g : ℝ} (hR : 0 < R_B) (hg : 0 < g) :
    HasDerivAt (fun x ↦ -deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) x)
      (-(π ^ 2 * R_B ^ 2 * (4 * g ^ 2 + 8 * g * R_B + 5 * R_B ^ 2)) /
        (2 * √(g ^ 2 + 2 * g * R_B) ^ 7)) g := by
  have hquad_pos : 0 < g ^ 2 + 2 * g * R_B := by positivity
  have hs_pos : 0 < √(g ^ 2 + 2 * g * R_B) := Real.sqrt_pos.mpr hquad_pos
  have hev : (fun x ↦ -deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) x) =ᶠ[𝓝 g]
      fun x ↦ (π ^ 2 * R_B ^ 2 * (x + R_B)) / (2 * √(x ^ 2 + 2 * x * R_B) ^ 5) := by
    filter_upwards [isOpen_Ioi.mem_nhds hg] with x (hx : 0 < x)
    rw [(hasDerivAt_diskHalfSpace_gap hR hx).deriv]; ring
  have hnum : HasDerivAt (fun x : ℝ ↦ π ^ 2 * R_B ^ 2 * (x + R_B)) (π ^ 2 * R_B ^ 2 * 1) g :=
    ((hasDerivAt_id g).add_const R_B).const_mul (π ^ 2 * R_B ^ 2)
  have hden := (hasDerivAt_sqrt_pow 5 (hasDerivAt_quad_gap R_B g) hquad_pos).const_mul 2
  refine ((hnum.div hden (by positivity)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsq : √(g ^ 2 + 2 * g * R_B) ^ 2 = g ^ 2 + 2 * g * R_B := Real.sq_sqrt hquad_pos.le
  rw [show (5 : ℕ) - 1 = 4 from rfl,
    show √(g ^ 2 + 2 * g * R_B) ^ 4 = (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 2 by ring,
    show (2 * √(g ^ 2 + 2 * g * R_B) ^ 5) ^ 2 = 4 * (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 5 by ring,
    show √(g ^ 2 + 2 * g * R_B) ^ 5 =
      √(g ^ 2 + 2 * g * R_B) * (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 2 by ring,
    show √(g ^ 2 + 2 * g * R_B) ^ 7 =
      √(g ^ 2 + 2 * g * R_B) * (√(g ^ 2 + 2 * g * R_B) ^ 2) ^ 3 by ring, hsq]
  field_simp [hs_pos.ne', hquad_pos.ne']; rw [Real.sq_sqrt (by positivity)]; ring
/-- Short-range (`g → 0⁺`) scaling factor limit `5 / 2` for the perpendicular disk--half-space gap
force `g ↦ -deriv (fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1) g`. -/
theorem tendsto_scalingFactor_diskHalfSpace_force {R_B : ℝ} (hR : 0 < R_B) :
    Tendsto (scalingFactor (fun x ↦ -deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) x))
      (𝓝[>] 0) (𝓝 (5 / 2)) := by
  let S_f : ℝ → ℝ := fun g ↦ (4 * g ^ 2 + 8 * g * R_B + 5 * R_B ^ 2) / ((g + R_B) * (g + 2 * R_B))
  have hcont : ContinuousAt S_f 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (ne_of_gt (by nlinarith))
  have ht : Tendsto S_f (𝓝[>] 0) (𝓝 (S_f 0)) := hcont.continuousWithinAt
  have h0 : S_f 0 = 5 / 2 := by
    simp only [S_f, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]; field_simp [hR.ne']; ring
  rw [h0] at ht; refine ht.congr' (eventually_nhdsWithin_of_forall fun g (hg : 0 < g) ↦ ?_)
  dsimp only [S_f]; rw [scalingFactor_apply, (hasDerivAt_diskHalfSpace_force hR hg).deriv,
    (hasDerivAt_diskHalfSpace_gap hR hg).deriv]
  have hquad_pos : 0 < g ^ 2 + 2 * g * R_B := by positivity
  have hs_pos : 0 < √(g ^ 2 + 2 * g * R_B) := Real.sqrt_pos.mpr hquad_pos
  rw [show √(g ^ 2 + 2 * g * R_B) ^ 7 =
    √(g ^ 2 + 2 * g * R_B) ^ 5 * √(g ^ 2 + 2 * g * R_B) ^ 2 by ring, Real.sq_sqrt hquad_pos.le]
  have hg1 : g + R_B ≠ 0 := (by positivity); have hg2 : g + 2 * R_B ≠ 0 := (by positivity)
  field_simp [hR.ne', hs_pos.ne', hquad_pos.ne', hg1, hg2, pi_ne_zero]
/-- Short-range (`g → 0⁺`) scaling factor limit `3 / 2` for the perpendicular disk--plate gap
potential `g ↦ diskPlateLaw6 R_B (g + R_B + h / 2) 1 h`. -/
theorem tendsto_scalingFactor_diskPlate_gap {R_B h : ℝ} (hR : 0 < R_B) (hh : 0 < h) :
    Tendsto (scalingFactor (fun x ↦ diskPlateLaw6 R_B (x + R_B + h / 2) 1 h))
      (𝓝[>] 0) (𝓝 (3 / 2)) := by
  rw [show (fun x ↦ diskPlateLaw6 R_B (x + R_B + h / 2) 1 h) =
    fun x ↦ diskHalfSpaceLaw6 R_B (x + R_B) 1 - diskHalfSpaceLaw6 R_B (x + R_B + h) 1 by
    ext x; rw [diskPlateLaw6_def]; congr 2 <;> ring]
  refine tendsto_scalingFactor_sub_of_negligible
    (g₂' := fun x ↦ -(π ^ 2 * R_B ^ 2 * (x + h + R_B)) /
      (2 * √((x + h) ^ 2 + 2 * (x + h) * R_B) ^ 5))
    (by norm_num) (by positivity) (tendsto_rpow_mul_diskHalfSpaceLaw6 hR)
    (tendsto_scalingFactor_diskHalfSpace_gap hR) (continuousAt_shifted_diskHalfSpaceLaw6 hR hh)
    (continuousAt_shifted_quad_rat hR hh (by fun_prop) 5)
    (fun x hx ↦ (hasDerivAt_diskHalfSpace_gap hR hx).differentiableAt) (fun x hx ↦ ?_)
  have hd := HasDerivAt.comp (h₂ := fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1)
    (h := fun y : ℝ ↦ y + h) x (hasDerivAt_diskHalfSpace_gap hR (by linarith))
    ((hasDerivAt_id x).add_const h)
  rw [show (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B + h) 1) =
    (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) ∘ fun y ↦ y + h by ext y; dsimp; congr 1; ring]
  exact hd.congr_deriv (mul_one _)
/-- Short-range (`g → 0⁺`) scaling factor limit `5 / 2` for the perpendicular disk--plate gap
force `g ↦ -deriv (fun x ↦ diskPlateLaw6 R_B (x + R_B + h / 2) 1 h) g`. -/
theorem tendsto_scalingFactor_diskPlate_force {R_B h : ℝ} (hR : 0 < R_B) (hh : 0 < h) :
    Tendsto (scalingFactor (fun x ↦ -deriv (fun y ↦ diskPlateLaw6 R_B (y + R_B + h / 2) 1 h) x))
      (𝓝[>] 0) (𝓝 (5 / 2)) := by
  let f_hs : ℝ → ℝ := fun x ↦ -deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) x
  have hf_rescaled : Tendsto (fun g ↦ g ^ ((5 : ℝ) / 2) * f_hs g) (𝓝[>] 0)
      (𝓝 ((π ^ 2 / (8 * √2)) * √R_B)) := by
    let H_F : ℝ → ℝ := fun g ↦ (π ^ 2 * R_B ^ 2 * (g + R_B)) / (2 * √(g + 2 * R_B) ^ 5)
    have hcont : ContinuousAt H_F 0 := ContinuousAt.div (by fun_prop)
      (ContinuousAt.mul continuousAt_const
        (ContinuousAt.pow (Continuous.sqrt (by fun_prop)).continuousAt 5))
      (mul_ne_zero two_ne_zero
        (pow_ne_zero 5 (Real.sqrt_pos.mpr (by linarith : 0 < (0 : ℝ) + 2 * R_B)).ne'))
    have h0 : H_F 0 = (π ^ 2 / (8 * √2)) * √R_B := by
      simp only [H_F, zero_add]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (√2 * √R_B) ^ 5 = (√2 ^ 2) ^ 2 * (√R_B ^ 2) ^ 2 * (√2 * √R_B) by ring,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hR.le]
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsR : √R_B ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      field_simp [hs2, hsR, hR.ne']; rw [Real.sq_sqrt hR.le]; ring
    have ht : Tendsto H_F (𝓝[>] 0) (𝓝 (H_F 0)) := hcont.continuousWithinAt; rw [h0] at ht
    refine ht.congr' (eventually_nhdsWithin_of_forall fun g (hg : 0 < g) ↦ ?_)
    dsimp only; simp only [f_hs, (hasDerivAt_diskHalfSpace_gap hR hg).deriv, H_F]
    rw [show g ^ ((5 : ℝ) / 2) = √g ^ 5 by
      rw [show (5 : ℝ) / 2 = (1 / 2 : ℝ) * (5 : ℕ) by norm_num,
        Real.rpow_mul hg.le, Real.rpow_natCast, Real.sqrt_eq_rpow],
      show g ^ 2 + 2 * g * R_B = g * (g + 2 * R_B) by ring, Real.sqrt_mul hg.le, mul_pow]
    have hsg : √g ^ 5 ≠ 0 := pow_ne_zero 5 (Real.sqrt_pos.mpr hg).ne'
    have hsg2 : √(g + 2 * R_B) ^ 5 ≠ 0 := pow_ne_zero 5 (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsg, hsg2]
  have hg₂_cont : ContinuousAt (fun x ↦ f_hs (x + h)) 0 := by
    have hev : (fun x : ℝ ↦ (π ^ 2 * R_B ^ 2 * (x + h + R_B)) /
        (2 * √((x + h) ^ 2 + 2 * (x + h) * R_B) ^ 5)) =ᶠ[𝓝 0] fun x ↦ f_hs (x + h) := by
      filter_upwards [isOpen_lt continuous_const (Continuous.add continuous_id continuous_const)
        |>.mem_nhds (by linarith : (0 : ℝ) < 0 + h)] with x hx_h
      change 0 < x + h at hx_h
      simp only [f_hs]; rw [(hasDerivAt_diskHalfSpace_gap hR hx_h).deriv, neg_div, neg_neg]
    exact (continuousAt_shifted_quad_rat hR hh (by fun_prop) 5).congr hev
  have hlim := tendsto_scalingFactor_sub_of_negligible (g₁ := f_hs) (g₂ := fun x ↦ f_hs (x + h))
    (g₂' := fun x ↦ -(π ^ 2 * R_B ^ 2 * (4 * (x + h) ^ 2 + 8 * (x + h) * R_B + 5 * R_B ^ 2)) /
      (2 * √((x + h) ^ 2 + 2 * (x + h) * R_B) ^ 7))
    (by norm_num) (by positivity) hf_rescaled (tendsto_scalingFactor_diskHalfSpace_force hR)
    hg₂_cont (continuousAt_shifted_quad_rat hR hh (by fun_prop) 7)
    (fun x hx ↦ (hasDerivAt_diskHalfSpace_force hR hx).differentiableAt)
    (fun x hx ↦ (HasDerivAt.comp (h₂ := f_hs) (h := fun y : ℝ ↦ y + h) x
      (hasDerivAt_diskHalfSpace_force hR (by linarith))
      ((hasDerivAt_id x).add_const h)).congr_deriv (mul_one _))
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun g (hg : 0 < g) ↦ ?_)
  have hev_f : (fun x ↦ -deriv (fun y ↦ diskPlateLaw6 R_B (y + R_B + h / 2) 1 h) x) =ᶠ[𝓝 g]
      fun x ↦ f_hs x - f_hs (x + h) := by
    filter_upwards [isOpen_Ioi.mem_nhds hg] with x (hx : 0 < x)
    have hd1 := hasDerivAt_diskHalfSpace_gap hR hx
    have hd2 : HasDerivAt (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B + h) 1)
        (deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) (x + h)) x := by
      have hc := HasDerivAt.comp (h₂ := fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1)
        (h := fun y : ℝ ↦ y + h) x (hasDerivAt_diskHalfSpace_gap hR (by linarith))
        ((hasDerivAt_id x).add_const h)
      rw [show (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B + h) 1) =
        (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) ∘ fun y ↦ y + h by ext y; dsimp; congr 1; ring,
        (hasDerivAt_diskHalfSpace_gap hR (by linarith : 0 < x + h)).deriv]
      exact hc.congr_deriv (mul_one _)
    have hd_sub : HasDerivAt (fun y ↦ diskPlateLaw6 R_B (y + R_B + h / 2) 1 h)
        (deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) x -
          deriv (fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1) (x + h)) x := by
      rw [show (fun y ↦ diskPlateLaw6 R_B (y + R_B + h / 2) 1 h) =
        fun y ↦ diskHalfSpaceLaw6 R_B (y + R_B) 1 - diskHalfSpaceLaw6 R_B (y + R_B + h) 1 by
        ext y; rw [diskPlateLaw6_def]; congr 2 <;> ring, hd1.deriv]
      exact hd1.sub hd2
    simp only [f_hs, hd_sub.deriv]; ring
  have hval : -deriv (fun y ↦ diskPlateLaw6 R_B (y + R_B + h / 2) 1 h) g =
      f_hs g - f_hs (g + h) := hev_f.self_of_nhds
  simp only [scalingFactor_apply]; rw [hev_f.deriv_eq, hval]

end Papers.arxiv_2602_24076
