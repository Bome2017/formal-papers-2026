module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Gaussian Lower Bounds for
   Distinct Subset Sums in Higher Dimensions", arXiv:2610.26970,
   https://arxiv.org/abs/2610.26970v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.Lattice.RademacherKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2610_26970.Defs
public import Papers.arxiv_2610_26970.QuadraticOptimality
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.Gaussian.Lattice.ThetaBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2610_26970.GaussianBound
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Optimised Variance Comparison and Transformed Lattice Second Moments

Euclidean ball volume and second-moment formulas, equal-volume ball minimality of the second
moment, comparison between the Euclidean variance benchmark $D_{k,2}$ and the Gaussian-comparison
constant $C_k$, and the positive-definite transformed-lattice variance bound leading to the
optimised variance constant $V_k = D_{k,2} C_k / C_1 < C_k$ (`arXiv:2610.26970v1`), proved under
standard Lean axioms.

## Main declarations

In namespace `Papers.arxiv_2610_26970`:
* **Euclidean ball volume and second moment**: `unitBallVolume`, `unitBallVolume_eq`,
  `unitBallVolume_pos`, `volume_real_closedBall_eq`, `setIntegral_closedBall_norm_sq`.
* **Equal-volume ball minimality and variance-constant comparison**:
  `setIntegral_closedBall_norm_sq_le_of_volume_real_eq`, `symmetricUnitCube`,
  `volume_real_symmetricUnitCube`, `setIntegral_symmetricUnitCube_norm_sq`,
  `varianceBenchmarkConst_le_one`, `varianceBenchmarkConst_one_lt_gaussianBoundConst_one`,
  `varianceBenchmarkConst_comparison_chain`, `varianceBenchmarkConst_lt_gaussianBoundConst`.
* **Transformed-lattice variance bound and optimised variance constant**:
  `ellipsoidalVarianceConst`, `ellipsoidalVarianceConst_eq_mul_quadFormConst`,
  `ellipsoidalVarianceConst_pos`, `ellipsoidalVarianceConst_one`, `optimisedVarianceConst`,
  `optimisedVarianceConst_pos`, `transformedLatticeCell`, `transformedLatticeUnion`,
  `pairwiseDisjoint_transformedLatticeCell`, `volume_real_transformedLatticeCell`,
  `volume_real_transformedLatticeUnion`, `transformedLatticeUnion_second_moment_ge`,
  `transformedLatticeUnion_second_moment_eq`,
  `integral_pi_rademacher_centeredSubsetSum_quadForm`, `avg_quadForm_centeredSubsetSum_eq`,
  `avg_quadForm_centeredSubsetSum_le`, `ellipsoidal_variance_raw_ineq`,
  `normalisedRatio_ge_ellipsoidalVarianceConst_rpow`,
  `normalisedRatio_ge_ellipsoidalVarianceConst_sqrt`,
  `exists_nat_maxCoord_ge_ellipsoidalVarianceConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst`,
  `exists_tendsto_zero_minMaxCoord_ge_ellipsoidalVarianceConst`,
  `exists_tendsto_zero_maxCoord_ge_varianceBenchmarkConst`, `sSup_ellipsoidalVarianceConst_eq`,
  `optimisedVarianceConst_eq`, `varianceBenchmarkConst_le_optimisedVarianceConst`,
  `optimisedVarianceConst_lt_gaussianBoundConst`, `optimisedVarianceConst_one`,
  `varianceBenchmarkConst_lt_optimisedVarianceConst`,
  `optimisedVarianceConst_div_varianceBenchmarkConst`,
  `quadFormConst_div_ellipsoidalVarianceConst`, `gaussianBoundConst_div_optimisedVarianceConst`,
  `axisBinarySeq_two_ellipsoidalVariance_witness`.

## Source correspondence

Corresponds to `Erdos_Distinct_Sum_Problem.tex`:
* `\label{sec:variance}`, `\label{thm:pnorm-surface}`:
  `unitBallVolume`, `unitBallVolume_eq`, `unitBallVolume_pos`, `volume_real_closedBall_eq`,
  `setIntegral_closedBall_norm_sq`.
* `\label{prop:variance-comparison}`,
  `\label{sec:introduction}`: `setIntegral_closedBall_norm_sq_le_of_volume_real_eq`,
  `symmetricUnitCube`, `volume_real_symmetricUnitCube`, `setIntegral_symmetricUnitCube_norm_sq`,
  `varianceBenchmarkConst_le_one`, `varianceBenchmarkConst_one_lt_gaussianBoundConst_one`,
  `varianceBenchmarkConst_comparison_chain`, `varianceBenchmarkConst_lt_gaussianBoundConst`.
* `\label{app:variance}`,
  `\label{eq:variance-bound}`: `ellipsoidalVarianceConst`, `optimisedVarianceConst`,
  `transformedLatticeCell`, `transformedLatticeUnion`, `pairwiseDisjoint_transformedLatticeCell`,
  `transformedLatticeUnion_second_moment_ge`, `transformedLatticeUnion_second_moment_eq`,
  `integral_pi_rademacher_centeredSubsetSum_quadForm`, `avg_quadForm_centeredSubsetSum_eq`,
  `avg_quadForm_centeredSubsetSum_le`, `ellipsoidal_variance_raw_ineq`,
  `normalisedRatio_ge_ellipsoidalVarianceConst_rpow`,
  `exists_nat_maxCoord_ge_ellipsoidalVarianceConst_sub`,
  `exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst`,
  `exists_tendsto_zero_minMaxCoord_ge_ellipsoidalVarianceConst`,
  `exists_tendsto_zero_maxCoord_ge_varianceBenchmarkConst`, `sSup_ellipsoidalVarianceConst_eq`,
  `optimisedVarianceConst_eq`, `varianceBenchmarkConst_le_optimisedVarianceConst`,
  `optimisedVarianceConst_lt_gaussianBoundConst`, `optimisedVarianceConst_one`,
  `varianceBenchmarkConst_lt_optimisedVarianceConst`,
  `optimisedVarianceConst_div_varianceBenchmarkConst`,
  `quadFormConst_div_ellipsoidalVarianceConst`, `gaussianBoundConst_div_optimisedVarianceConst`,
  `axisBinarySeq_two_ellipsoidalVariance_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_26970

open Filter MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal MatrixOrder

/-! ### 1. Euclidean ball volume and radial second moment -/

/-- Volume $v_{k,2} = \mathrm{vol}(B_{k,2}(1))$ of the closed Euclidean unit ball in `ℝ^k`. -/
noncomputable def unitBallVolume (k : ℕ) : ℝ :=
  volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)

/-- Definitional equation for `unitBallVolume`. -/
theorem unitBallVolume_def (k : ℕ) :
    unitBallVolume k = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  rw [unitBallVolume]

/-- Explicit gamma-function formula $v_{k,2} = \frac{\pi^{k/2}}{\Gamma(1 + k/2)}$. -/
theorem unitBallVolume_eq (k : ℕ) :
    unitBallVolume k = Real.pi ^ ((k : ℝ) / 2) / Real.Gamma (1 + (k : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ,
        show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 ↦ Set.univ) by
          ext; simp, volume_pi_pi]; simp
    simp [unitBallVolume_def, measureReal_def, huniv, hvol, Real.Gamma_one]
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    rw [unitBallVolume_def, measureReal_def,
      EuclideanSpace.volume_closedBall (Fin k) (0 : EuclideanSpace ℝ (Fin k)) 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hpi_pow : Real.sqrt Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]; ring_nf
    have hgamma_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [ENNReal.toReal_ofReal (by positivity), hpi_pow, add_comm ((k : ℝ) / 2) 1]

/-- For every `k : ℕ`, the Euclidean unit-ball volume `unitBallVolume k` is strictly positive. -/
theorem unitBallVolume_pos (k : ℕ) : 0 < unitBallVolume k := by
  rw [unitBallVolume_eq]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

private lemma nontrivial_euclideanSpace_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (EuclideanSpace ℝ (Fin k)) :=
  ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x ⟨0, hk⟩) h; norm_num at h0⟩

/-- Volume scaling $\mathrm{vol}(B_{k,2}(R)) = v_{k,2} R^k$ for `1 ≤ k` and `0 ≤ R`. -/
theorem volume_real_closedBall_eq {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) =
      unitBallVolume k * R ^ k := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := nontrivial_euclideanSpace_of_one_le hk
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [Metric.closedBall_zero, measureReal_def, zero_pow (by omega : k ≠ 0)]
  · rw [measureReal_def,
      EuclideanSpace.volume_closedBall (Fin k) (0 : EuclideanSpace ℝ (Fin k)) R,
      unitBallVolume_def, measureReal_def,
      EuclideanSpace.volume_closedBall (Fin k) (0 : EuclideanSpace ℝ (Fin k)) 1]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hc_nonneg : 0 ≤ Real.sqrt Real.pi ^ k / Real.Gamma ((k : ℝ) / 2 + 1) :=
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le
    rw [← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le k),
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR_pos.le k) hc_nonneg),
      ENNReal.toReal_ofReal hc_nonneg, mul_comm]

/-- Second-moment integral
$\int_{B_{k,2}(R)} \|x\|_2^2\,\mathrm{d}x = \frac{k}{k+2} v_{k,2} R^{k+2}$ for `1 ≤ k` and
`0 ≤ R`. -/
theorem setIntegral_closedBall_norm_sq {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ‖x‖ ^ 2) =
      ((k : ℝ) / ((k : ℝ) + 2)) * unitBallVolume k * R ^ (k + 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := nontrivial_euclideanSpace_of_one_le hk
  have hae : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R =ᵐ[volume] Metric.ball 0 R :=
    MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball volume 0 R
  have hball := TauCeti.integral_norm_sub_sq_ball (mu := volume) (R := R)
    (0 : EuclideanSpace ℝ (Fin k))
  simp only [sub_zero, finrank_euclideanSpace_fin] at hball
  rw [setIntegral_congr_set hae, hball, ← measureReal_congr hae, volume_real_closedBall_eq hk hR,
    pow_add]; ring

private lemma two_mul_unitBallVolume_rpow_div_sqrt {k : ℕ} (hk : 1 ≤ k) :
    2 * (unitBallVolume k) ^ (-(1 / (k : ℝ))) / Real.sqrt ((k : ℝ) + 2) =
      varianceBenchmarkConst k := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hgamma_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_rpow_pos : 0 < Real.pi ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hv_inv : (unitBallVolume k) ^ (-(1 / (k : ℝ))) =
      (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ)) / Real.sqrt Real.pi := by
    rw [unitBallVolume_eq, add_comm 1 ((k : ℝ) / 2), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow hgamma_pos.le hpi_rpow_pos.le,
      ← Real.rpow_mul Real.pi_nonneg,
      show ((k : ℝ) / 2) * (1 / (k : ℝ)) = (1 / 2 : ℝ) by field_simp [hk_pos.ne'],
      ← Real.sqrt_eq_rpow]
  rw [hv_inv, varianceBenchmarkConst_def, Real.sqrt_mul Real.pi_nonneg]; ring

/-! ### 2. Equal-volume ball second-moment minimality and variance-constant comparison -/

/-- Equal-volume ball second-moment minimality: among measurable finite-measure subsets of
`EuclideanSpace ℝ (Fin k)` of equal volume, the centred closed ball minimizes
$\int_E \|x\|_2^2\,\mathrm{d}x$. -/
theorem setIntegral_closedBall_norm_sq_le_of_volume_real_eq {k : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE_meas : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    (hE_int : IntegrableOn (fun x ↦ ‖x‖ ^ 2) E volume) {R : ℝ} (hR : 0 ≤ R)
    (hvol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) = volume.real E) :
    (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R, ‖x‖ ^ 2) ≤ ∫ x in E, ‖x‖ ^ 2 := by
  let B : Set (EuclideanSpace ℝ (Fin k)) := Metric.closedBall 0 R
  have hB_lt : volume B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R).measure_lt_top
  have hB_int : IntegrableOn (fun x ↦ ‖x‖ ^ 2) B volume :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hBE_meas : MeasurableSet (B \ E) := measurableSet_closedBall.diff hE_meas
  have hEB_meas : MeasurableSet (E \ B) := hE_meas.diff measurableSet_closedBall
  have hBE_lt : volume (B \ E) < ⊤ := (measure_mono Set.sdiff_subset).trans_lt hB_lt
  have hEB_lt : volume (E \ B) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hE_fin)
  have hBI_fin : volume (B ∩ E) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt hB_lt).ne
  have hE_union : (B ∩ E) ∪ (E \ B) = E := Set.inter_comm B E ▸ Set.inter_union_sdiff E B
  have hdisj_E : Disjoint (B ∩ E) (E \ B) := Set.inter_comm B E ▸ disjoint_inf_sdiff
  have hvol_B : volume.real B = volume.real (B ∩ E) + volume.real (B \ E) := by
    conv_lhs => rw [← Set.inter_union_sdiff B E]
    exact measureReal_union disjoint_inf_sdiff hBE_meas hBI_fin hBE_lt.ne
  have hvol_E : volume.real E = volume.real (B ∩ E) + volume.real (E \ B) := by
    conv_lhs => rw [← hE_union]; exact measureReal_union hdisj_E hEB_meas hBI_fin hEB_lt.ne
  have hvol_diff : volume.real (B \ E) = volume.real (E \ B) := by linarith
  have hint_B : (∫ x in B, ‖x‖ ^ 2) = (∫ x in B ∩ E, ‖x‖ ^ 2) + ∫ x in B \ E, ‖x‖ ^ 2 := by
    conv_lhs => rw [← Set.inter_union_sdiff B E]
    exact setIntegral_union disjoint_inf_sdiff hBE_meas (hB_int.mono_set Set.inter_subset_left)
      (hB_int.mono_set Set.sdiff_subset)
  have hint_E : (∫ x in E, ‖x‖ ^ 2) = (∫ x in B ∩ E, ‖x‖ ^ 2) + ∫ x in E \ B, ‖x‖ ^ 2 := by
    conv_lhs => rw [← hE_union]
    exact setIntegral_union hdisj_E hEB_meas (hE_int.mono_set Set.inter_subset_right)
      (hE_int.mono_set Set.sdiff_subset)
  have hupper_BE : (∫ x in B \ E, ‖x‖ ^ 2) ≤ volume.real (B \ E) * R ^ 2 :=
    (setIntegral_mono_on (hB_int.mono_set Set.sdiff_subset) (integrableOn_const hBE_lt.ne)
      hBE_meas fun x hx ↦ pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx.1)
      2).trans_eq (by rw [setIntegral_const, smul_eq_mul])
  have hlower_EB : volume.real (E \ B) * R ^ 2 ≤ ∫ x in E \ B, ‖x‖ ^ 2 :=
    (show volume.real (E \ B) * R ^ 2 = ∫ _x in E \ B, R ^ 2 by
      rw [setIntegral_const, smul_eq_mul]).trans_le <|
      setIntegral_mono_on (integrableOn_const hEB_lt.ne) (hE_int.mono_set Set.sdiff_subset)
        hEB_meas fun x hx ↦
          pow_le_pow_left₀ hR (not_le.mp (hx.2 ∘ mem_closedBall_zero_iff.mpr)).le 2
  rw [hvol_diff] at hupper_BE; change (∫ x in B, ‖x‖ ^ 2) ≤ ∫ x in E, ‖x‖ ^ 2; linarith

private lemma setIntegral_norm_sq_ge_of_volume_real {k : ℕ} (hk : 1 ≤ k)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE_meas : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    (hE_int : IntegrableOn (fun x ↦ ‖x‖ ^ 2) E volume) (hV : 0 < volume.real E) :
    ((k : ℝ) / ((k : ℝ) + 2)) * volume.real E *
        (volume.real E / unitBallVolume k) ^ (2 / (k : ℝ)) ≤ ∫ x in E, ‖x‖ ^ 2 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv_pos : 0 < unitBallVolume k := unitBallVolume_pos k
  let R : ℝ := (volume.real E / unitBallVolume k) ^ (1 / (k : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV hv_pos) _
  have hR_pow : R ^ k = volume.real E / unitBallVolume k := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hvol_B :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) = volume.real E := by
    rw [volume_real_closedBall_eq hk hR_pos.le, hR_pow, mul_div_cancel₀ _ hv_pos.ne']
  have hcmp := setIntegral_closedBall_norm_sq_le_of_volume_real_eq hE_meas hE_fin hE_int hR_pos.le
    hvol_B
  have hR2 : R ^ 2 = (volume.real E / unitBallVolume k) ^ (2 / (k : ℝ)) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / (k : ℝ)) * ((2 : ℕ) : ℝ) = 2 / (k : ℝ) by push_cast; ring]
  rwa [setIntegral_closedBall_norm_sq hk hR_pos.le, pow_add,
    mul_assoc ((k : ℝ) / ((k : ℝ) + 2)) (unitBallVolume k), ← mul_assoc (unitBallVolume k),
    hR_pow, mul_div_cancel₀ _ hv_pos.ne', ← mul_assoc, hR2] at hcmp

/-- Symmetric cube $Q = [-1, 1]^k$ inside `EuclideanSpace ℝ (Fin k)`. -/
def symmetricUnitCube (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional equation for `symmetricUnitCube`. -/
theorem symmetricUnitCube_def (k : ℕ) :
    symmetricUnitCube k = {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1} := by rw [symmetricUnitCube]

/-- Membership characterization for `symmetricUnitCube k`. -/
@[simp, grind =] theorem mem_symmetricUnitCube {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ symmetricUnitCube k ↔ ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1 := by rw [symmetricUnitCube_def]; rfl

private lemma preimage_toLp_symmetricUnitCube (k : ℕ) :
    (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' symmetricUnitCube k =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) := by
  ext y; simp only [Set.mem_preimage, mem_symmetricUnitCube, Set.mem_pi, Set.mem_univ,
    forall_true_left]

private lemma isCompact_symmetricUnitCube (k : ℕ) : IsCompact (symmetricUnitCube k) := by
  have heq : symmetricUnitCube k = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm ''
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; rw [mem_symmetricUnitCube]
    exact ⟨fun hx ↦ ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩, fun ⟨_, hv, h⟩ j ↦ h ▸ hv j (Set.mem_univ j)⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous

/-- The Lebesgue volume of `symmetricUnitCube k` equals $2^k$. -/
theorem volume_real_symmetricUnitCube (k : ℕ) :
    volume.real (symmetricUnitCube k) = (2 : ℝ) ^ k := by
  have hvol : volume (symmetricUnitCube k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
      (isCompact_symmetricUnitCube k).isClosed.measurableSet.nullMeasurableSet,
      preimage_toLp_symmetricUnitCube, volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by ring, ENNReal.ofReal_pow zero_le_two]
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]

private lemma setIntegral_Icc_symm_sq : (∫ t : ℝ in Set.Icc (-1 : ℝ) 1, t ^ 2) = 2 / 3 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]; norm_num

/-- Second-moment integral $\int_{[-1, 1]^k} \|x\|_2^2\,\mathrm{d}x = \frac{k}{3}\,2^k$. -/
theorem setIntegral_symmetricUnitCube_norm_sq (k : ℕ) :
    (∫ x in symmetricUnitCube k, ‖x‖ ^ 2) = ((k : ℝ) / 3) * (2 : ℝ) ^ k := by
  let Q₀ : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1)
  have hQ₀_comp : IsCompact Q₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have htrans : (∫ x in symmetricUnitCube k, ‖x‖ ^ 2) = ∫ y in Q₀, ∑ j : Fin k, y j ^ 2 := by
    rw [← (PiLp.volume_preserving_toLp (Fin k)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding (fun x ↦ ‖x‖ ^ 2)
      (symmetricUnitCube k), preimage_toLp_symmetricUnitCube]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq_abs]
  have hcoord (j : Fin k) : (∫ y in Q₀, y j ^ 2) = (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
    have hfun : (fun y : Fin k → ℝ ↦ y j ^ 2) =
        fun y : Fin k → ℝ ↦ ∏ m : Fin k, if m = j then y m ^ 2 else 1 := by ext y; simp
    rw [show Q₀ = Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1) from rfl,
      volume_pi, Measure.restrict_pi_pi, hfun,
      integral_fintype_prod_eq_prod (fun m (t : ℝ) ↦ if m = j then t ^ 2 else 1),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [↓reduceIte, setIntegral_Icc_symm_sq]
    have herase : (∏ m ∈ Finset.univ.erase j,
          ∫ t : ℝ in Set.Icc (-1 : ℝ) 1, (if m = j then t ^ 2 else 1)) =
        ∏ _m ∈ Finset.univ.erase j, (2 : ℝ) :=
      Finset.prod_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]; norm_num
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt j.isLt))
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  rw [htrans, integral_finsetSum _ fun j _ ↦
    (by fun_prop : Continuous fun y : Fin k → ℝ ↦ y j ^ 2).continuousOn.integrableOn_compact
      hQ₀_comp]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- For every `1 ≤ k`, the Euclidean variance benchmark satisfies
$D_{k,2} \le D_{1,2} = 1/\sqrt{3}$. -/
theorem varianceBenchmarkConst_le_one {k : ℕ} (hk : 1 ≤ k) :
    varianceBenchmarkConst k ≤ varianceBenchmarkConst 1 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hv_pos : 0 < unitBallVolume k := unitBallVolume_pos k
  have hQ_comp : IsCompact (symmetricUnitCube k) := isCompact_symmetricUnitCube k
  have hcmp := setIntegral_norm_sq_ge_of_volume_real hk hQ_comp.isClosed.measurableSet
    hQ_comp.measure_lt_top.ne
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hQ_comp)
    (by rw [volume_real_symmetricUnitCube]; positivity)
  rw [volume_real_symmetricUnitCube, setIntegral_symmetricUnitCube_norm_sq] at hcmp
  have hrpow_eq : ((2 : ℝ) ^ k / unitBallVolume k) ^ (2 / (k : ℝ)) =
      (2 * (unitBallVolume k) ^ (-(1 / (k : ℝ)))) ^ 2 := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hv_pos.le),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
      mul_div_cancel₀ _ hk_pos.ne', Real.rpow_ofNat, Real.inv_rpow hv_pos.le,
      ← Real.rpow_neg hv_pos.le,
      show -(2 / (k : ℝ)) = -(1 / (k : ℝ)) * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hv_pos.le, Real.rpow_natCast, mul_pow]
  have hsq_le : varianceBenchmarkConst k ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
    rw [← two_mul_unitBallVolume_rpow_div_sqrt hk, div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 2), ← hrpow_eq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact le_of_mul_le_mul_left ((by ring : _ = ((k : ℝ) / ((k : ℝ) + 2)) * (2 : ℝ) ^ k *
      ((2 : ℝ) ^ k / unitBallVolume k) ^ (2 / (k : ℝ))).trans_le (hcmp.trans_eq (by ring)))
      (by positivity : 0 < (k : ℝ) * (2 : ℝ) ^ k)
  rw [varianceBenchmarkConst_one]
  exact (sq_le_sq₀ (varianceBenchmarkConst_pos hk).le (by positivity)).mp hsq_le

/-- Scalar kernel improvement $D_{1,2} = 1/\sqrt{3} < \sqrt{2/\pi} = C_1$. -/
theorem varianceBenchmarkConst_one_lt_gaussianBoundConst_one :
    varianceBenchmarkConst 1 < gaussianBoundConst 1 := by
  rw [varianceBenchmarkConst_one, gaussianBoundConst_one,
    show (1 : ℝ) / Real.sqrt 3 = Real.sqrt (1 / 3) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]

/-- Full variance-vs-Gaussian constant comparison chain
$D_{k,2} \le D_{1,2} = 1/\sqrt{3} < C_1 = \sqrt{2/\pi} \le C_k$ for every `1 ≤ k`. -/
theorem varianceBenchmarkConst_comparison_chain {k : ℕ} (hk : 1 ≤ k) :
    varianceBenchmarkConst k ≤ varianceBenchmarkConst 1 ∧
      varianceBenchmarkConst 1 = 1 / Real.sqrt 3 ∧
      1 / Real.sqrt 3 < gaussianBoundConst 1 ∧
      gaussianBoundConst 1 = Real.sqrt (2 / Real.pi) ∧
      gaussianBoundConst 1 ≤ gaussianBoundConst k :=
  ⟨varianceBenchmarkConst_le_one hk, varianceBenchmarkConst_one,
    varianceBenchmarkConst_one ▸ varianceBenchmarkConst_one_lt_gaussianBoundConst_one,
    gaussianBoundConst_one, gaussianBoundConst_one_le hk⟩

/-- Strict improvement $D_{k,2} < C_k$ in every positive dimension `1 ≤ k`. -/
theorem varianceBenchmarkConst_lt_gaussianBoundConst {k : ℕ} (hk : 1 ≤ k) :
    varianceBenchmarkConst k < gaussianBoundConst k := by
  obtain ⟨h1, h2, h3, _, h5⟩ := varianceBenchmarkConst_comparison_chain hk; linarith

/-! ### 3. Transformed-lattice variance bound and optimised variance constant -/

/-- Ellipsoidal variance constant
$V_k(A) = D_{k,2}\,\frac{\sqrt{k}(\det A)^{1/(2k)}}{\sqrt{b_A}}$. -/
noncomputable def ellipsoidalVarianceConst {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  varianceBenchmarkConst k *
    (Real.sqrt (k : ℝ) * A.det ^ (1 / (2 * (k : ℝ))) / Real.sqrt (cubeQuadMax A))

/-- Definitional equation for `ellipsoidalVarianceConst`. -/
theorem ellipsoidalVarianceConst_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ellipsoidalVarianceConst A = varianceBenchmarkConst k *
      (Real.sqrt (k : ℝ) * A.det ^ (1 / (2 * (k : ℝ))) / Real.sqrt (cubeQuadMax A)) := by
  rw [ellipsoidalVarianceConst]

/-- Proportionality $V_k(A) = \frac{D_{k,2}}{C_1} C(A)$. -/
theorem ellipsoidalVarianceConst_eq_mul_quadFormConst {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ellipsoidalVarianceConst A =
      varianceBenchmarkConst k / gaussianBoundConst 1 * quadFormConst A := by
  rw [ellipsoidalVarianceConst_def, quadFormConst_def, gaussianBoundConst_one,
    show 2 * (k : ℝ) / Real.pi = (2 / Real.pi) * (k : ℝ) by ring, Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)).ne']

/-- For `1 ≤ k` and positive definite `A`, `ellipsoidalVarianceConst A` is strictly positive. -/
theorem ellipsoidalVarianceConst_pos {k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) : 0 < ellipsoidalVarianceConst A := by
  rw [ellipsoidalVarianceConst_eq_mul_quadFormConst]
  exact mul_pos (div_pos (varianceBenchmarkConst_pos hk) (gaussianBoundConst_pos (by omega)))
    (quadFormConst_pos hk hA)

/-- At `A = I_k`, `ellipsoidalVarianceConst` recovers `varianceBenchmarkConst k` (`1 ≤ k`). -/
theorem ellipsoidalVarianceConst_one {k : ℕ} (hk : 1 ≤ k) :
    ellipsoidalVarianceConst (1 : Matrix (Fin k) (Fin k) ℝ) = varianceBenchmarkConst k := by
  rw [ellipsoidalVarianceConst_eq_mul_quadFormConst, quadFormConst_one hk,
    div_mul_cancel₀ _ (gaussianBoundConst_pos (by omega)).ne']

/-- Optimised variance constant $V_k = V_k(H)$ evaluated at `optimalMatrix k`. -/
noncomputable def optimisedVarianceConst (k : ℕ) : ℝ := ellipsoidalVarianceConst (optimalMatrix k)

/-- Definitional equation for `optimisedVarianceConst`. -/
theorem optimisedVarianceConst_def (k : ℕ) :
    optimisedVarianceConst k = ellipsoidalVarianceConst (optimalMatrix k) := by
  rw [optimisedVarianceConst]

/-- For `1 ≤ k`, `optimisedVarianceConst k` is strictly positive. -/
theorem optimisedVarianceConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < optimisedVarianceConst k :=
  optimisedVarianceConst_def k ▸ ellipsoidalVarianceConst_pos hk (optimalMatrix_posDef k)

/-- Transformed half-open unit cube $A^{1/2}(X(S) + [-1/2, 1/2)^k)$ in `ℝ^k`. -/
noncomputable def transformedLatticeCell {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin k)) :=
  Matrix.toEuclideanLin (CFC.sqrt A) ''
    {x : EuclideanSpace ℝ (Fin k) |
      ∀ j, x j - centeredSubsetSum a S j ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}

/-- Definitional equation for `transformedLatticeCell`. -/
theorem transformedLatticeCell_def {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    transformedLatticeCell A a S = Matrix.toEuclideanLin (CFC.sqrt A) ''
      {x : EuclideanSpace ℝ (Fin k) |
        ∀ j, x j - centeredSubsetSum a S j ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)} := by
  rw [transformedLatticeCell]

/-- Union $E = \bigcup_{S \subseteq \{0, \dots, n-1\}} A^{1/2}(X(S) + [-1/2, 1/2)^k)$ of all `2^n`
transformed lattice cells. -/
noncomputable def transformedLatticeUnion {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃ S : Finset (Fin n), transformedLatticeCell A a S

/-- Definitional equation for `transformedLatticeUnion`. -/
theorem transformedLatticeUnion_def {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) :
    transformedLatticeUnion A a = ⋃ S : Finset (Fin n), transformedLatticeCell A a S := by
  rw [transformedLatticeUnion]

private def shiftedHalfOpenCube {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x : EuclideanSpace ℝ (Fin k) |
    ∀ j, x j - centeredSubsetSum a S j ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)}

private lemma preimage_toLp_shiftedHalfOpenCube {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' shiftedHalfOpenCube a S =
      Set.pi Set.univ (fun j : Fin k ↦
        Set.Ico (centeredSubsetSum a S j - 1 / 2) (centeredSubsetSum a S j + 1 / 2)) := by
  ext y
  simp only [shiftedHalfOpenCube, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Ico]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩

private lemma measurableSet_shiftedHalfOpenCube {n k : ℕ} (a : Fin n → Fin k → ℕ)
    (S : Finset (Fin n)) : MeasurableSet (shiftedHalfOpenCube a S) := by
  have heq : shiftedHalfOpenCube a S = (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹'
      Set.pi Set.univ (fun j : Fin k ↦
        Set.Ico (centeredSubsetSum a S j - 1 / 2) (centeredSubsetSum a S j + 1 / 2)) := by
    rw [← preimage_toLp_shiftedHalfOpenCube]; ext x; rfl
  rw [heq]; exact (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

private lemma volume_shiftedHalfOpenCube {n k : ℕ} (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    volume (shiftedHalfOpenCube a S) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
    (measurableSet_shiftedHalfOpenCube a S).nullMeasurableSet,
    preimage_toLp_shiftedHalfOpenCube, volume_pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Real.volume_Ico, show (centeredSubsetSum a S j + 1 / 2) -
    (centeredSubsetSum a S j - 1 / 2) = 1 by ring, ENNReal.ofReal_one]

private lemma det_toEuclideanLin_sqrt {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) :
    LinearMap.det (Matrix.toEuclideanLin (CFC.sqrt A)) = Real.sqrt A.det := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hpsd : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hdet_sq : (CFC.sqrt A).det ^ 2 = A.det := by rw [sq, ← Matrix.det_mul, hsq]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, ← hdet_sq,
    Real.sqrt_sq hpsd.det_nonneg]

private lemma injective_toEuclideanLin_sqrt {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) : Function.Injective (Matrix.toEuclideanLin (CFC.sqrt A)) := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  intro x y hxy
  have hmul0 : CFC.sqrt A *ᵥ (x - y).ofLp = 0 := by
    have hsub : Matrix.toEuclideanLin (CFC.sqrt A) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hsub
  have hA0 : A *ᵥ (x - y).ofLp = 0 := by
    rw [← hsq, ← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
  by_contra hne
  have hpos := hA.dotProduct_mulVec_pos (x := (x - y).ofLp) fun h0 ↦
    hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  rw [hA0, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

private noncomputable def sqrtContinuousLinearEquiv {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (LinearEquiv.ofBijective (Matrix.toEuclideanLin (CFC.sqrt A))
    ⟨injective_toEuclideanLin_sqrt hA,
      LinearMap.injective_iff_surjective.mp (injective_toEuclideanLin_sqrt hA)⟩
    ).toContinuousLinearEquiv

private lemma measurableSet_transformedLatticeCell {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    MeasurableSet (transformedLatticeCell A a S) := by
  rw [transformedLatticeCell_def]
  change MeasurableSet ((sqrtContinuousLinearEquiv hA :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) '' shiftedHalfOpenCube a S)
  exact (sqrtContinuousLinearEquiv hA).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_shiftedHalfOpenCube a S)

private lemma integrableOn_transformedLatticeUnion_norm_sq {n k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (a : Fin n → Fin k → ℕ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2)
      (transformedLatticeUnion A a) volume := by
  let box (S : Finset (Fin n)) : Set (EuclideanSpace ℝ (Fin k)) :=
    Matrix.toEuclideanLin (CFC.sqrt A) ''
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm ''
        Set.pi Set.univ (fun j : Fin k ↦
          Set.Icc (centeredSubsetSum a S j - 1 / 2) (centeredSubsetSum a S j + 1 / 2)))
  have hcomp : IsCompact (⋃ S : Finset (Fin n), box S) := isCompact_iUnion fun _ ↦
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous).image
      (Matrix.toEuclideanLin (CFC.sqrt A)).continuous_of_finiteDimensional
  refine ((continuous_norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set ?_
  rw [transformedLatticeUnion_def]; refine Set.iUnion_mono fun S ↦ ?_
  rw [transformedLatticeCell_def]; exact Set.image_mono fun x hx ↦ ⟨x.ofLp, fun j _ ↦
    Set.Ico_subset_Icc_self ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩, rfl⟩

private lemma integrableOn_transformedLatticeCell_norm_sq {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2)
      (transformedLatticeCell A a S) volume :=
  (integrableOn_transformedLatticeUnion_norm_sq A a).mono_set
    (transformedLatticeUnion_def A a ▸ Set.subset_iUnion (transformedLatticeCell A a) S)

/-- For positive definite `A` and admissible `a`, the `2^n` transformed cells
`transformedLatticeCell A a S` are pairwise disjoint. -/
theorem pairwiseDisjoint_transformedLatticeCell {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    (Set.univ : Set (Finset (Fin n))).PairwiseDisjoint (transformedLatticeCell A a) := by
  intro S _ T _ hST; rw [Function.onFun, Set.disjoint_left]; intro y hyS hyT
  rw [transformedLatticeCell_def] at hyS hyT
  obtain ⟨x₁, hx₁, rfl⟩ := hyS; obtain ⟨x₂, hx₂, hx_eq⟩ := hyT
  have hx12 : x₁ = x₂ := injective_toEuclideanLin_sqrt hA hx_eq.symm; subst hx12
  refine hST (centeredSubsetSum_injective ha ?_); ext j
  have h1 := Set.mem_Ico.mp (hx₁ j); have h2 := Set.mem_Ico.mp (hx₂ j)
  let dz : ℤ := (∑ i ∈ S, (a i j : ℤ)) - ∑ i ∈ T, (a i j : ℤ)
  have hdiff_eq : centeredSubsetSum a S j - centeredSubsetSum a T j = (dz : ℝ) := by
    have hsub : centeredSubsetSum a S - centeredSubsetSum a T =
        (∑ i ∈ S, toEuclidean (a i)) - ∑ i ∈ T, toEuclidean (a i) := by
      rw [centeredSubsetSum_eq_sub_half_sum, centeredSubsetSum_eq_sub_half_sum]; abel
    have hj := congrArg (fun u : EuclideanSpace ℝ (Fin k) ↦ u j) hsub
    simp only [dz, PiLp.sub_apply, ← toEuclidean_sum, toEuclidean_apply, Finset.sum_apply,
      Nat.cast_sum, Int.cast_sub, Int.cast_sum, Int.cast_natCast] at hj ⊢; exact hj
  have hint_lt : dz < 1 := by exact_mod_cast (by linarith : (dz : ℝ) < 1)
  have hint_gt : -1 < dz := by exact_mod_cast (by linarith : (-1 : ℝ) < (dz : ℝ))
  have hz0 : dz = 0 := by omega
  linarith [show (dz : ℝ) = 0 by exact_mod_cast hz0]

private lemma volume_transformedLatticeCell {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    volume (transformedLatticeCell A a S) = ENNReal.ofReal (Real.sqrt A.det) := by
  rw [transformedLatticeCell_def]
  change volume (Matrix.toEuclideanLin (CFC.sqrt A) '' shiftedHalfOpenCube a S) = _
  rw [Measure.addHaar_image_linearMap volume (Matrix.toEuclideanLin (CFC.sqrt A))
    (shiftedHalfOpenCube a S), det_toEuclideanLin_sqrt hA.posSemidef,
    abs_of_nonneg (Real.sqrt_nonneg _), volume_shiftedHalfOpenCube, mul_one]

/-- Each transformed lattice cell `transformedLatticeCell A a S` has Lebesgue volume
$\sqrt{\det A}$ (`A.PosDef`). -/
theorem volume_real_transformedLatticeCell {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    volume.real (transformedLatticeCell A a S) = Real.sqrt A.det := by
  rw [measureReal_def, volume_transformedLatticeCell hA,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma volume_transformedLatticeUnion {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    volume (transformedLatticeUnion A a) = ENNReal.ofReal ((2 : ℝ) ^ n * Real.sqrt A.det) := by
  have hbunion : transformedLatticeUnion A a =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), transformedLatticeCell A a S := by
    rw [transformedLatticeUnion_def]; simp
  rw [hbunion, measure_biUnion_finset
    (by simpa using pairwiseDisjoint_transformedLatticeCell hA ha)
    (fun S _ ↦ measurableSet_transformedLatticeCell hA a S)]
  simp only [volume_transformedLatticeCell hA, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]

/-- For positive definite `A` and admissible `a`, the disjoint union `transformedLatticeUnion A a`
has Lebesgue volume $2^n \sqrt{\det A}$. -/
theorem volume_real_transformedLatticeUnion {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    volume.real (transformedLatticeUnion A a) = (2 : ℝ) ^ n * Real.sqrt A.det := by
  rw [measureReal_def, volume_transformedLatticeUnion hA ha,
    ENNReal.toReal_ofReal (by positivity)]

/-- Equal-volume ball lower bound on the normalised second moment over
`transformedLatticeUnion A a`. -/
theorem transformedLatticeUnion_second_moment_ge {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {a : Fin n → Fin k → ℕ}
    (ha : IsAdmissible a) :
    ((k : ℝ) / ((k : ℝ) + 2)) *
        (((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (2 / (k : ℝ)) ≤
      (((2 : ℝ) ^ n * Real.sqrt A.det)⁻¹) * ∫ x in transformedLatticeUnion A a, ‖x‖ ^ 2 := by
  let V : ℝ := (2 : ℝ) ^ n * Real.sqrt A.det
  have hV_pos : 0 < V := mul_pos (by positivity) (Real.sqrt_pos.mpr hA.det_pos)
  have hE_meas : MeasurableSet (transformedLatticeUnion A a) :=
    transformedLatticeUnion_def A a ▸
      MeasurableSet.iUnion (measurableSet_transformedLatticeCell hA a)
  have hE_fin : volume (transformedLatticeUnion A a) ≠ ⊤ := by
    rw [volume_transformedLatticeUnion hA ha]; exact ENNReal.ofReal_ne_top
  have hcmp := setIntegral_norm_sq_ge_of_volume_real hk hE_meas hE_fin
    (integrableOn_transformedLatticeUnion_norm_sq A a)
    (by rw [volume_real_transformedLatticeUnion hA ha]; exact hV_pos)
  rw [volume_real_transformedLatticeUnion hA ha] at hcmp
  calc ((k : ℝ) / ((k : ℝ) + 2)) * (V / unitBallVolume k) ^ (2 / (k : ℝ))
      = V⁻¹ * (((k : ℝ) / ((k : ℝ) + 2)) * V * (V / unitBallVolume k) ^ (2 / (k : ℝ))) := by
        field_simp [hV_pos.ne']
    _ ≤ V⁻¹ * ∫ x in transformedLatticeUnion A a, ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr hV_pos.le)

private lemma norm_sq_toEuclideanLin_sqrt {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin k)) :
    ‖Matrix.toEuclideanLin (CFC.sqrt A) x‖ ^ 2 = x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin k, ‖(Matrix.toEuclideanLin (CFC.sqrt A) x) i‖ ^ 2) =
      (CFC.sqrt A *ᵥ x.ofLp) ⬝ᵥ (CFC.sqrt A *ᵥ x.ofLp) := by
    simp [Matrix.toLpLin_apply, dotProduct, Real.norm_eq_abs, sq]
  rw [hsum]; conv_lhs => arg 1; rw [← Matrix.vecMul_transpose, hsymm]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsq, ← Matrix.dotProduct_mulVec]

private lemma setIntegral_shiftedHalfOpenCube_quadForm {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    (∫ x in shiftedHalfOpenCube a S, x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) =
      (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp) + A.trace / 12 := by
  let ξ : Fin k → ℝ := (centeredSubsetSum a S).ofLp
  let C₀ : Set (Fin k → ℝ) :=
    Set.pi Set.univ (fun _ : Fin k ↦ Set.Ico (-(1 : ℝ) / 2) ((1 : ℝ) / 2))
  let C_ξ : Set (Fin k → ℝ) :=
    Set.pi Set.univ (fun j : Fin k ↦ Set.Ico (ξ j - 1 / 2) (ξ j + 1 / 2))
  have hpre_add : (fun u : Fin k → ℝ ↦ ξ + u) ⁻¹' C_ξ = C₀ := by
    ext u; simp only [C_ξ, C₀, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Ico, Pi.add_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hvol_C₀ : volume.real C₀ = 1 := by
    have hv : volume C₀ = 1 := by
      rw [volume_pi_pi]; refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Real.volume_Ico, show (1 : ℝ) / 2 - -(1 : ℝ) / 2 = 1 by ring, ENNReal.ofReal_one]
    rw [measureReal_def, hv, ENNReal.toReal_one]
  have havg := PaperLib.ProbabilityTheory.setAverage_centeredCube_quadForm A zero_lt_one ξ
  rw [MeasureTheory.setAverage_eq, hvol_C₀, inv_one, one_smul, one_pow] at havg
  have h1 :
      (∫ x in shiftedHalfOpenCube a S, x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) = ∫ v in C_ξ, v ⬝ᵥ (A *ᵥ v) := by
    rw [← (PiLp.volume_preserving_toLp (Fin k)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) (shiftedHalfOpenCube a S),
      preimage_toLp_shiftedHalfOpenCube]
  have h2 : (∫ v in C_ξ, v ⬝ᵥ (A *ᵥ v)) = ∫ u in C₀, (ξ + u) ⬝ᵥ (A *ᵥ (ξ + u)) := by
    rw [← hpre_add, ← (measurePreserving_add_left volume ξ).setIntegral_preimage_emb
      (Homeomorph.addLeft ξ).measurableEmbedding (fun v : Fin k → ℝ ↦ v ⬝ᵥ (A *ᵥ v)) C_ξ]
  rw [h1, h2, havg]; ring

private lemma setIntegral_transformedLatticeCell_norm_sq {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (a : Fin n → Fin k → ℕ) (S : Finset (Fin n)) :
    (∫ y in transformedLatticeCell A a S, ‖y‖ ^ 2) =
      Real.sqrt A.det *
        ((centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp) + A.trace / 12) := by
  let L := Matrix.toEuclideanLin (CFC.sqrt A)
  have hcoe : ((sqrtContinuousLinearEquiv hA).toHomeomorph :
      EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) = L := rfl
  have hdet_pos : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  have hdetL : LinearMap.det L = Real.sqrt A.det := det_toEuclideanLin_sqrt hA.posSemidef
  have hmap : Measure.map L volume = ENNReal.ofReal (Real.sqrt A.det)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (f := L) (μ := volume)
      (by rw [hdetL]; exact hdet_pos.ne'), hdetL, abs_of_pos (inv_pos.mpr hdet_pos)]
  have hint_map := (sqrtContinuousLinearEquiv hA).toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := volume) (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) (L '' shiftedHalfOpenCube a S)
  rw [hcoe, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hdet_pos.le), smul_eq_mul,
    (injective_toEuclideanLin_sqrt hA).preimage_image] at hint_map
  have hcell : transformedLatticeCell A a S = L '' shiftedHalfOpenCube a S :=
    transformedLatticeCell_def A a S
  rw [hcell, show (∫ y in L '' shiftedHalfOpenCube a S, ‖y‖ ^ 2) =
    Real.sqrt A.det * ((Real.sqrt A.det)⁻¹ * ∫ y in L '' shiftedHalfOpenCube a S, ‖y‖ ^ 2) by
      field_simp [hdet_pos.ne'], hint_map]; congr 1
  rw [setIntegral_congr_fun (measurableSet_shiftedHalfOpenCube a S) fun x _ ↦
    norm_sq_toEuclideanLin_sqrt hA.posSemidef x, setIntegral_shiftedHalfOpenCube_quadForm]

/-- Exact cube-average decomposition of the normalised second moment over
`transformedLatticeUnion A a`. -/
theorem transformedLatticeUnion_second_moment_eq {n k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    (((2 : ℝ) ^ n * Real.sqrt A.det)⁻¹) * (∫ x in transformedLatticeUnion A a, ‖x‖ ^ 2) =
      ((2 : ℝ) ^ n)⁻¹ * (∑ S : Finset (Fin n),
        (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp)) + A.trace / 12 := by
  have hdet_ne : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hA.det_pos).ne'
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [transformedLatticeUnion_def,
    integral_iUnion_fintype (measurableSet_transformedLatticeCell hA a)
      (Set.pairwise_univ.mp (pairwiseDisjoint_transformedLatticeCell hA ha))
      (integrableOn_transformedLatticeCell_norm_sq A a)]
  simp only [setIntegral_transformedLatticeCell_norm_sq hA, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hdet_ne, h2_ne]

/-- Expectation bridge identifying the `n`-fold independent Rademacher expectation
$\mathbb E[X^{\mathsf T} A X]$ with the uniform `2^{-n}` subset average. -/
theorem integral_pi_rademacher_centeredSubsetSum_quadForm {n k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (a : Fin n → Fin k → ℕ) :
    (∫ r : Fin n → ℝ,
        (((1 / 2 : ℝ) • ∑ i : Fin n, r i • toEuclidean (a i)).ofLp ⬝ᵥ
          (A *ᵥ ((1 / 2 : ℝ) • ∑ i : Fin n, r i • toEuclidean (a i)).ofLp))
        ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ S : Finset (Fin n),
        (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp) := by
  rw [integral_pi_rademacher_eq_sum_signIndicator]; congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by rw [← centeredSubsetSum_def]

private lemma sum_signIndicator_mul {n : ℕ} (i j : Fin n) :
    (∑ S : Finset (Fin n), signIndicator S i * signIndicator S j) =
      if i = j then (2 : ℝ) ^ n else 0 := by
  classical
  split_ifs with hij
  · subst hij
    have hsq (S : Finset (Fin n)) : signIndicator S i * signIndicator S i = 1 := by
      rw [← sq, signIndicator_sq]
    simp [hsq]
  · let toggle : Finset (Fin n) → Finset (Fin n) := fun S ↦
      if i ∈ S then S.erase i else insert i S
    have hinv (S : Finset (Fin n)) : toggle (toggle S) = S := by
      by_cases hi : i ∈ S <;> simp [toggle, hi]
    have hflip_i (S : Finset (Fin n)) : signIndicator (toggle S) i = -signIndicator S i := by
      by_cases hi : i ∈ S <;> simp [toggle, hi]
    have hkeep_j (S : Finset (Fin n)) : signIndicator (toggle S) j = signIndicator S j := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [toggle, hi, hj, Ne.symm hij]
    have hneg : (∑ S : Finset (Fin n), signIndicator S i * signIndicator S j) =
        -(∑ S : Finset (Fin n), signIndicator S i * signIndicator S j) := by
      conv_lhs => rw [← Equiv.sum_comp (Function.Involutive.toPerm toggle hinv)]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      change signIndicator (toggle S) i * signIndicator (toggle S) j = _
      rw [hflip_i, hkeep_j, neg_mul]
    linarith

/-- Sign-orthogonality variance identity
$\frac{1}{2^n} \sum_{S} X(S)^{\mathsf T} A X(S) = \frac{1}{4} \sum_{i=1}^n a_i^{\mathsf T} A a_i$.
-/
theorem avg_quadForm_centeredSubsetSum_eq {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ S : Finset (Fin n),
        (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp)) =
      (1 / 4 : ℝ) * ∑ i : Fin n, (toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a i)).ofLp) := by
  have hexp (S : Finset (Fin n)) :
      (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp) =
        (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (signIndicator S i * signIndicator S j) *
          ((toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a j)).ofLp)) := by
    have hofLp : (centeredSubsetSum a S).ofLp =
        (1 / 2 : ℝ) • ∑ i : Fin n, signIndicator S i • (toEuclidean (a i)).ofLp := by
      ext m; simp [centeredSubsetSum_apply, Finset.sum_apply]
    rw [hofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      Matrix.mulVec_sum, dotProduct_sum,
      show (1 / 2 : ℝ) * ((1 / 2 : ℝ) * _) = (1 / 4 : ℝ) * _ by ring]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl fun S _ ↦ hexp S, ← Finset.mul_sum, Finset.sum_comm]
  have hinner (i : Fin n) : (∑ S : Finset (Fin n), ∑ j : Fin n,
        (signIndicator S i * signIndicator S j) *
          ((toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a j)).ofLp))) =
      (2 : ℝ) ^ n * ((toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a i)).ofLp)) := by
    rw [Finset.sum_comm]
    have hj (j : Fin n) : (∑ S : Finset (Fin n), (signIndicator S i * signIndicator S j) *
          ((toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a j)).ofLp))) =
        if i = j then (2 : ℝ) ^ n * ((toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a j)).ofLp))
        else 0 := by rw [← Finset.sum_mul, sum_signIndicator_mul]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hj j]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]
  field_simp [pow_ne_zero n two_ne_zero]

/-- Coordinate-bound estimate $\frac{1}{2^n} \sum_{S} X(S)^{\mathsf T} A X(S) \le
\frac{n M(\Sigma)^2 b_A}{4}$. -/
theorem avg_quadForm_centeredSubsetSum_le {n k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k → ℕ) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ S : Finset (Fin n),
        (centeredSubsetSum a S).ofLp ⬝ᵥ (A *ᵥ (centeredSubsetSum a S).ofLp)) ≤
      (n : ℝ) * (maxCoord a : ℝ) ^ 2 * cubeQuadMax A / 4 := by
  rw [avg_quadForm_centeredSubsetSum_eq]
  rcases Nat.eq_zero_or_pos (maxCoord a) with hM0 | hM
  · have ha0 (i : Fin n) : toEuclidean (a i) = 0 := by
      ext j; simp [Nat.eq_zero_of_le_zero ((coord_le_maxCoord a i j).trans_eq hM0)]
    simp [hM0, ha0]
  · have hterm (i : Fin n) : (toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a i)).ofLp) ≤
        (maxCoord a : ℝ) ^ 2 * cubeQuadMax A := by
      have hM_ne : (maxCoord a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hscale : (toEuclidean (a i)).ofLp = (maxCoord a : ℝ) • (normalisedVec a i).ofLp := by
        ext j; simp [normalisedVec_apply, mul_inv_cancel_left₀ hM_ne]
      rw [hscale, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left
        (quadForm_le_cubeQuadMax A (normalisedVec_mem_unitCube hM i)) (sq_nonneg _)
    calc (1 / 4 : ℝ) * ∑ i : Fin n, (toEuclidean (a i)).ofLp ⬝ᵥ (A *ᵥ (toEuclidean (a i)).ofLp)
        ≤ (1 / 4 : ℝ) * ∑ _i : Fin n, (maxCoord a : ℝ) ^ 2 * cubeQuadMax A :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
      _ = (n : ℝ) * (maxCoord a : ℝ) ^ 2 * cubeQuadMax A / 4 := by simp; ring

/-- Raw ellipsoidal second-moment inequality combining ball moment and cube variance bounds. -/
theorem ellipsoidal_variance_raw_ineq {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) {a : Fin n → Fin k → ℕ} (ha : IsAdmissible a) :
    ((k : ℝ) / ((k : ℝ) + 2)) *
        (((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (2 / (k : ℝ)) ≤
      (n : ℝ) * (maxCoord a : ℝ) ^ 2 * cubeQuadMax A / 4 + A.trace / 12 := by
  linarith [transformedLatticeUnion_second_moment_ge hk hA ha,
    transformedLatticeUnion_second_moment_eq hA ha, avg_quadForm_centeredSubsetSum_le A a]

/-- Finite-`n` ellipsoidal variance lower bound in $(\max\{\dots, 0\})^{1/2}$ form. -/
theorem normalisedRatio_ge_ellipsoidalVarianceConst_rpow {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {a : Fin n → Fin k → ℕ}
    (ha : IsAdmissible a) :
    (max (ellipsoidalVarianceConst A ^ 2 -
        A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) 0) ^
      (1 / 2 : ℝ) ≤
      (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < (maxCoord a : ℝ) := Nat.cast_pos.mpr (one_le_maxCoord hk hn ha)
  have hb_pos : 0 < cubeQuadMax A := cubeQuadMax_pos hk hA
  have hv_pos : 0 < unitBallVolume k := unitBallVolume_pos k
  let P : ℝ := (2 : ℝ) ^ ((n : ℝ) / (k : ℝ))
  have hP_pos : 0 < P := Real.rpow_pos_of_pos zero_lt_two _
  let R : ℝ := (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / P
  have hR_pos : 0 < R := div_pos (mul_pos hM_pos (Real.sqrt_pos.mpr hn_pos)) hP_pos
  have hraw := ellipsoidal_variance_raw_ineq hk hA ha
  have hlhs_root : (((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (1 / (k : ℝ)) =
      P * A.det ^ (1 / (2 * (k : ℝ))) * (unitBallVolume k) ^ (-(1 / (k : ℝ))) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hv_pos.le),
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_mul zero_le_two, show (n : ℝ) * (1 / (k : ℝ)) = (n : ℝ) / (k : ℝ) by ring,
      Real.sqrt_eq_rpow A.det, ← Real.rpow_mul hA.det_pos.le,
      show (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) by ring,
      Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le]
  have hlhs_sq : ((k : ℝ) / ((k : ℝ) + 2)) *
        (((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (2 / (k : ℝ)) =
      ellipsoidalVarianceConst A ^ 2 * (P ^ 2 * cubeQuadMax A / 4) := by
    have hrpow2 : (((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (2 / (k : ℝ)) =
        ((((2 : ℝ) ^ n * Real.sqrt A.det) / unitBallVolume k) ^ (1 / (k : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [hrpow2, hlhs_root, ellipsoidalVarianceConst_def,
      ← two_mul_unitBallVolume_rpow_div_sqrt hk]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (k : ℝ) + 2)).ne',
      (Real.sqrt_pos.mpr hb_pos).ne', hb_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]
    rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 2),
      Real.sq_sqrt hb_pos.le]; ring
  have hrhs_sq : (n : ℝ) * (maxCoord a : ℝ) ^ 2 * cubeQuadMax A / 4 + A.trace / 12 =
      (R ^ 2 + A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) *
        (P ^ 2 * cubeQuadMax A / 4) := by
    have hP_inv : (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ))) * P ^ 2 = 1 := by
      dsimp [P]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two,
        show -(2 * (n : ℝ) / (k : ℝ)) + (n : ℝ) / (k : ℝ) * ((2 : ℕ) : ℝ) = 0 by push_cast; ring,
        Real.rpow_zero]
    have hR2P2 : R ^ 2 * P ^ 2 = (n : ℝ) * (maxCoord a : ℝ) ^ 2 := by
      dsimp [R]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hP_pos.ne'), mul_pow,
        Real.sq_sqrt hn_pos.le, mul_comm]
    calc (n : ℝ) * (maxCoord a : ℝ) ^ 2 * cubeQuadMax A / 4 + A.trace / 12
        = R ^ 2 * P ^ 2 * cubeQuadMax A / 4 + A.trace / (3 * cubeQuadMax A) *
            ((2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ))) * P ^ 2) * cubeQuadMax A / 4 := by
          rw [hR2P2, hP_inv]; field_simp [hb_pos.ne']; ring
      _ = (R ^ 2 + A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) *
            (P ^ 2 * cubeQuadMax A / 4) := by ring
  rw [hlhs_sq, hrhs_sq] at hraw
  have hdiv := le_of_mul_le_mul_right hraw (by positivity : 0 < P ^ 2 * cubeQuadMax A / 4)
  have hmax_le := max_le (by linarith : ellipsoidalVarianceConst A ^ 2 -
    A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ))) ≤ R ^ 2)
    (pow_nonneg hR_pos.le 2)
  have hrpow := Real.rpow_le_rpow (le_max_right _ _) hmax_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow

/-- Finite-`n` ellipsoidal variance lower bound written with `Real.sqrt`. -/
theorem normalisedRatio_ge_ellipsoidalVarianceConst_sqrt {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {a : Fin n → Fin k → ℕ}
    (ha : IsAdmissible a) :
    Real.sqrt (max (ellipsoidalVarianceConst A ^ 2 -
        A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) 0) ≤
      (maxCoord a : ℝ) * Real.sqrt (n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
  rw [Real.sqrt_eq_rpow]; exact normalisedRatio_ge_ellipsoidalVarianceConst_rpow hk hn hA ha

private lemma tendsto_ellipsoidalVariance_rhs {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    Filter.Tendsto (fun n : ℕ ↦ (max (ellipsoidalVarianceConst A ^ 2 -
      A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) 0) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds (ellipsoidalVarianceConst A)) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hV_pos : 0 < ellipsoidalVarianceConst A := ellipsoidalVarianceConst_pos hk hA
  have hexp_atTop :
      Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) / (k : ℝ)) Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (div_pos zero_lt_two hk_pos)
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by ring
  have hpow_zero : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ))))
      Filter.atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) =
      fun n : ℕ ↦ ((2 : ℝ) ^ (2 * (n : ℝ) / (k : ℝ)))⁻¹ by ext n; rw [Real.rpow_neg zero_le_two]]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) one_lt_two).comp hexp_atTop)
  have hinner : Filter.Tendsto (fun n : ℕ ↦ ellipsoidalVarianceConst A ^ 2 -
      A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ))))
      Filter.atTop (nhds (ellipsoidalVarianceConst A ^ 2)) := by
    simpa using (tendsto_const_nhds (x := ellipsoidalVarianceConst A ^ 2)).sub
      ((tendsto_const_nhds (x := A.trace / (3 * cubeQuadMax A))).mul hpow_zero)
  have hmax : Filter.Tendsto (fun n : ℕ ↦ max (ellipsoidalVarianceConst A ^ 2 -
      A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) 0)
      Filter.atTop (nhds (ellipsoidalVarianceConst A ^ 2)) := by
    simpa [max_eq_left (sq_nonneg (ellipsoidalVarianceConst A))] using
      hinner.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hlim_eq : (ellipsoidalVarianceConst A ^ 2) ^ (1 / 2 : ℝ) = ellipsoidalVarianceConst A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]; norm_num
  have hrpow := hmax.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rwa [hlim_eq] at hrpow

/-- Uniform `δ`-`n₀` asymptotic ellipsoidal variance lower bound. -/
theorem exists_nat_maxCoord_ge_ellipsoidalVarianceConst_sub {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
      (ellipsoidalVarianceConst A - δ) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt (n : ℝ) ≤
        (maxCoord a : ℝ) := by
  have hev := ((tendsto_ellipsoidalVariance_rhs hk hA).eventually
    (Ioi_mem_nhds (sub_lt_self (ellipsoidalVarianceConst A) hδ))).and
    (Filter.eventually_ge_atTop (1 : ℕ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨n₀, fun n hn a ha ↦ ?_⟩
  obtain ⟨hgt, hn1⟩ := hn₀ n hn
  have hle_R := (Set.mem_Ioi.mp hgt).le.trans
    (normalisedRatio_ge_ellipsoidalVarianceConst_rpow hk hn1 hA ha)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))]
  rwa [le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)] at hle_R

/-- Uniform $o(1)$ error-sequence formulation of the ellipsoidal variance lower bound. -/
theorem exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
        (ellipsoidalVarianceConst A - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) /
            Real.sqrt (n : ℝ) ≤ (maxCoord a : ℝ) := by
  let Bnd : ℕ → ℝ := fun n ↦ (max (ellipsoidalVarianceConst A ^ 2 -
    A.trace / (3 * cubeQuadMax A) * (2 : ℝ) ^ (-(2 * (n : ℝ) / (k : ℝ)))) 0) ^ (1 / 2 : ℝ)
  refine ⟨fun n ↦ ellipsoidalVarianceConst A - Bnd n, ?_, fun n hn a ha ↦ ?_⟩
  · rw [← sub_self (ellipsoidalVarianceConst A)]
    exact (tendsto_const_nhds (x := ellipsoidalVarianceConst A)).sub
      (tendsto_ellipsoidalVariance_rhs hk hA)
  · rw [sub_sub_cancel, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mp
      (normalisedRatio_ge_ellipsoidalVarianceConst_rpow hk hn hA ha)

/-- Uniform $o(1)$ error-sequence lower bound on $m_k(n)$ for `ellipsoidalVarianceConst A`. -/
theorem exists_tendsto_zero_minMaxCoord_ge_ellipsoidalVarianceConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧ ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (ellipsoidalVarianceConst A - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) /
          Real.sqrt (n : ℝ) ≤ (minMaxCoord k n : ℝ) := by
  obtain ⟨err, herr, hbound⟩ := exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst hk hA
  exact ⟨err, herr, fun n hn ↦
    let ⟨a, ha, h_eq⟩ := exists_isAdmissible_maxCoord_eq_minMaxCoord hk n
    h_eq ▸ hbound hn a ha⟩

/-- At `A = I_k`, recovers $M(\Sigma) \ge (D_{k,2} - o(1))\,2^{n/k}/\sqrt{n}$ uniformly. -/
theorem exists_tendsto_zero_maxCoord_ge_varianceBenchmarkConst {k : ℕ} (hk : 1 ≤ k) :
    ∃ err : ℕ → ℝ, Filter.Tendsto err Filter.atTop (nhds 0) ∧
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ a : Fin n → Fin k → ℕ, IsAdmissible a →
        (varianceBenchmarkConst k - err n) * (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) /
            Real.sqrt (n : ℝ) ≤ (maxCoord a : ℝ) :=
  ellipsoidalVarianceConst_one hk ▸
    exists_tendsto_zero_maxCoord_ge_ellipsoidalVarianceConst hk Matrix.PosDef.one

private lemma ellipsoidalVarianceConst_le_optimised {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ellipsoidalVarianceConst A ≤ optimisedVarianceConst k := by
  rw [optimisedVarianceConst_def, ellipsoidalVarianceConst_eq_mul_quadFormConst A,
    ellipsoidalVarianceConst_eq_mul_quadFormConst (optimalMatrix k),
    quadFormConst_optimalMatrix hk]
  exact mul_le_mul_of_nonneg_left (quadFormConst_le_gaussianBoundConst hk hA)
    (div_nonneg (varianceBenchmarkConst_pos hk).le (gaussianBoundConst_pos (by omega)).le)

/-- Supremum formula $\sup_{A \succ 0} V_k(A) = V_k$ over positive definite matrices (`1 ≤ k`). -/
theorem sSup_ellipsoidalVarianceConst_eq {k : ℕ} (hk : 1 ≤ k) :
    sSup (ellipsoidalVarianceConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}) =
      optimisedVarianceConst k := by
  have hbdd : BddAbove (ellipsoidalVarianceConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}) :=
    ⟨optimisedVarianceConst k, by
      rintro _ ⟨A, hA, rfl⟩; exact ellipsoidalVarianceConst_le_optimised hk hA⟩
  have hne : (ellipsoidalVarianceConst '' {A : Matrix (Fin k) (Fin k) ℝ | A.PosDef}).Nonempty :=
    ⟨ellipsoidalVarianceConst (optimalMatrix k), optimalMatrix k, optimalMatrix_posDef k, rfl⟩
  refine le_antisymm ((csSup_le_iff hbdd hne).mpr <| Set.forall_mem_image.mpr
    fun _ hA ↦ ellipsoidalVarianceConst_le_optimised hk hA) ?_
  rw [optimisedVarianceConst_def]
  exact le_csSup hbdd ⟨optimalMatrix k, optimalMatrix_posDef k, rfl⟩

/-- Closed-form identity $V_k = D_{k,2}\,\frac{C_k}{C_1}$ for `1 ≤ k`. -/
theorem optimisedVarianceConst_eq {k : ℕ} (hk : 1 ≤ k) :
    optimisedVarianceConst k =
      varianceBenchmarkConst k * (gaussianBoundConst k / gaussianBoundConst 1) := by
  rw [optimisedVarianceConst_def, ellipsoidalVarianceConst_eq_mul_quadFormConst,
    quadFormConst_optimalMatrix hk]; ring

/-- Optimised variance improvement $D_{k,2} \le V_k$ for every `1 ≤ k`. -/
theorem varianceBenchmarkConst_le_optimisedVarianceConst {k : ℕ} (hk : 1 ≤ k) :
    varianceBenchmarkConst k ≤ optimisedVarianceConst k :=
  ellipsoidalVarianceConst_one hk ▸ ellipsoidalVarianceConst_le_optimised hk Matrix.PosDef.one

/-- Strict kernel gap $V_k < C_k$ in every positive dimension `1 ≤ k`. -/
theorem optimisedVarianceConst_lt_gaussianBoundConst {k : ℕ} (hk : 1 ≤ k) :
    optimisedVarianceConst k < gaussianBoundConst k := by
  have hD_lt : varianceBenchmarkConst k < gaussianBoundConst 1 :=
    (varianceBenchmarkConst_le_one hk).trans_lt
      varianceBenchmarkConst_one_lt_gaussianBoundConst_one
  have hrat_lt : varianceBenchmarkConst k / gaussianBoundConst 1 < 1 :=
    (div_lt_one (gaussianBoundConst_pos (by omega))).mpr hD_lt
  rw [optimisedVarianceConst_eq hk,
    show varianceBenchmarkConst k * (gaussianBoundConst k / gaussianBoundConst 1) =
      (varianceBenchmarkConst k / gaussianBoundConst 1) * gaussianBoundConst k by ring]
  exact mul_lt_of_lt_one_left (gaussianBoundConst_pos hk) hrat_lt

/-- In dimension `k = 1`, `optimisedVarianceConst 1 = varianceBenchmarkConst 1`. -/
theorem optimisedVarianceConst_one : optimisedVarianceConst 1 = varianceBenchmarkConst 1 := by
  rw [optimisedVarianceConst_eq (by omega), div_self (gaussianBoundConst_pos (by omega)).ne',
    mul_one]

/-- For every `2 ≤ k`, optimising the quadratic form strictly improves $D_{k,2} < V_k$. -/
theorem varianceBenchmarkConst_lt_optimisedVarianceConst {k : ℕ} (hk : 2 ≤ k) :
    varianceBenchmarkConst k < optimisedVarianceConst k := by
  have hk1 : 1 ≤ k := by omega
  rw [optimisedVarianceConst_eq hk1]
  exact lt_mul_of_one_lt_right (varianceBenchmarkConst_pos hk1)
    ((one_lt_div (gaussianBoundConst_pos (by omega))).mpr
      (gaussianBoundConst_one_lt_of_two_le hk))

/-- Quadratic-form improvement ratio $V_k / D_{k,2} = C_k / C_1$ (`1 ≤ k`). -/
theorem optimisedVarianceConst_div_varianceBenchmarkConst {k : ℕ} (hk : 1 ≤ k) :
    optimisedVarianceConst k / varianceBenchmarkConst k =
      gaussianBoundConst k / gaussianBoundConst 1 := by
  rw [optimisedVarianceConst_eq hk, mul_div_cancel_left₀ _ (varianceBenchmarkConst_pos hk).ne']

/-- Universal Gaussian-over-variance ratio $\frac{C(A)}{V_k(A)} = \frac{C_1}{D_{k,2}} > 1$. -/
theorem quadFormConst_div_ellipsoidalVarianceConst {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    quadFormConst A / ellipsoidalVarianceConst A =
        gaussianBoundConst 1 / varianceBenchmarkConst k ∧
      1 < quadFormConst A / ellipsoidalVarianceConst A := by
  have hD_pos : 0 < varianceBenchmarkConst k := varianceBenchmarkConst_pos hk
  have hC1_pos : 0 < gaussianBoundConst 1 := gaussianBoundConst_pos (by omega)
  have hCA_ne : quadFormConst A ≠ 0 := (quadFormConst_pos hk hA).ne'
  have hrat : quadFormConst A / ellipsoidalVarianceConst A =
      gaussianBoundConst 1 / varianceBenchmarkConst k := by
    rw [ellipsoidalVarianceConst_eq_mul_quadFormConst]
    field_simp [hD_pos.ne', hC1_pos.ne', hCA_ne]
  have hgt1 : 1 < gaussianBoundConst 1 / varianceBenchmarkConst k :=
    (one_lt_div hD_pos).mpr ((varianceBenchmarkConst_le_one hk).trans_lt
      varianceBenchmarkConst_one_lt_gaussianBoundConst_one)
  exact ⟨hrat, hrat ▸ hgt1⟩

/-- Optimised Gaussian-over-variance ratio $\frac{C_k}{V_k} = \frac{C_1}{D_{k,2}} > 1$. -/
theorem gaussianBoundConst_div_optimisedVarianceConst {k : ℕ} (hk : 1 ≤ k) :
    gaussianBoundConst k / optimisedVarianceConst k =
        gaussianBoundConst 1 / varianceBenchmarkConst k ∧
      1 < gaussianBoundConst k / optimisedVarianceConst k := by
  rw [← quadFormConst_optimalMatrix hk, optimisedVarianceConst_def]
  exact quadFormConst_div_ellipsoidalVarianceConst hk (optimalMatrix_posDef k)

/-- Concrete intended-domain witness in dimension `k = 2` on `axisBinarySeq 2 n`: certifies the
strict hierarchy $D_{2,2} < V_2 < C_2$, the finite-`n` ellipsoidal variance bound at
`optimalMatrix 2` for all `n ≥ 1`, and an explicit asymptotic lower bound for large `n`. -/
theorem axisBinarySeq_two_ellipsoidalVariance_witness :
    (varianceBenchmarkConst 2 < optimisedVarianceConst 2 ∧
      optimisedVarianceConst 2 < gaussianBoundConst 2) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n → IsAdmissible (axisBinarySeq 2 n) ∧
      (max (optimisedVarianceConst 2 ^ 2 -
          (optimalMatrix 2).trace / (3 * cubeQuadMax (optimalMatrix 2)) *
            (2 : ℝ) ^ (-(2 * (n : ℝ) / ((2 : ℕ) : ℝ)))) 0) ^ (1 / 2 : ℝ) ≤
        ((2 ^ ((n - 1) / 2) : ℕ) : ℝ) * Real.sqrt (n : ℝ) /
          (2 : ℝ) ^ ((n : ℝ) / ((2 : ℕ) : ℝ))) ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      (2 / 5 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) <
        (optimisedVarianceConst 2 - 1 / 10) * (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) ∧
      (optimisedVarianceConst 2 - 1 / 10) * (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n : ℝ) ≤
        ((2 ^ ((n - 1) / 2) : ℕ) : ℝ) := by
  refine ⟨⟨varianceBenchmarkConst_lt_optimisedVarianceConst (by omega),
    optimisedVarianceConst_lt_gaussianBoundConst (by omega)⟩, fun n hn ↦ ?_, ?_⟩
  · have hadm : IsAdmissible (axisBinarySeq 2 n) := isAdmissible_axisBinarySeq (by omega)
    refine ⟨hadm, ?_⟩
    have hfin := normalisedRatio_ge_ellipsoidalVarianceConst_rpow (k := 2) (by omega) hn
      (optimalMatrix_posDef 2) hadm
    rwa [← optimisedVarianceConst_def, maxCoord_axisBinarySeq (by omega) hn] at hfin
  · obtain ⟨n₀, hn₀⟩ := exists_nat_maxCoord_ge_ellipsoidalVarianceConst_sub (k := 2) (by omega)
      (optimalMatrix_posDef 2) (δ := 1 / 10) (by norm_num)
    have hD2_gt : (1 / 2 : ℝ) < varianceBenchmarkConst 2 := by
      rw [varianceBenchmarkConst_def]
      have hg : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
        rw [show ((2 : ℕ) : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hg, Real.one_rpow, mul_one, show Real.pi * (((2 : ℕ) : ℝ) + 2) = 4 * Real.pi by ring,
        Real.sqrt_mul (by norm_num), hsq4,
        div_lt_div_iff₀ zero_lt_two (mul_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos))]
      linarith [show Real.sqrt Real.pi < 2 from
        hsq4 ▸ Real.sqrt_lt_sqrt Real.pi_nonneg Real.pi_lt_four]
    have hV2_gt : (2 / 5 : ℝ) < optimisedVarianceConst 2 - 1 / 10 := by
      linarith [varianceBenchmarkConst_lt_optimisedVarianceConst (k := 2) (by omega)]
    refine ⟨max n₀ 1, le_max_right n₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right n₀ 1).trans hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have h2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
    refine ⟨div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hV2_gt h2_pos) hsq_pos, ?_⟩
    have hmain := hn₀ ((le_max_left n₀ 1).trans hn) (axisBinarySeq 2 n)
      (isAdmissible_axisBinarySeq (by omega))
    rwa [← optimisedVarianceConst_def, maxCoord_axisBinarySeq (by omega) hn1,
      Nat.cast_ofNat] at hmain

end Papers.arxiv_2610_26970
