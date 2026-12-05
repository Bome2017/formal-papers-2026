module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2610_16208.Defs
import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Radial mollifiers, smoothed maps, and half-space intersection numbers

This module proves the mollifier and transversality properties from Section 1 of Alexis Drouot,
*Geometric bulk conductances in even dimensions* (`arXiv:2610.16208v1`), under standard Lean axioms:
canonical mollifier construction, `C^∞` regularity and global Lipschitz property of smoothed
indicators and `smoothedMap`, compact support and integrability of `smoothedJacobian`, mapping
of large spheres into the frontier of `[0, 1]^d`, transversality of the coordinate half-space
family, and `intersectionNumber (halfSpaceFamily d) = 1`.

## Main declarations

* `Papers.«arxiv-2610.16208».isRadialMollifier_canonicalMollifier`
* `Papers.«arxiv-2610.16208».contDiff_smoothedIndicator`,
  `Papers.«arxiv-2610.16208».contDiff_smoothedMap`,
  `Papers.«arxiv-2610.16208».contDiff_smoothedJacobian`
* `Papers.«arxiv-2610.16208».smoothedIndicator_nonneg`,
  `Papers.«arxiv-2610.16208».smoothedIndicator_le_one`,
  `Papers.«arxiv-2610.16208».norm_smoothedMap_le`,
  `Papers.«arxiv-2610.16208».norm_vecG_le`,
  `Papers.«arxiv-2610.16208».lipschitzWith_smoothedMap`
* `Papers.«arxiv-2610.16208».mem_iff_of_forall_infEdist_ge_one`,
  `Papers.«arxiv-2610.16208».smoothedIndicator_eq_const_of_forall_infEdist_ge_one`,
  `Papers.«arxiv-2610.16208».fderiv_smoothedIndicator_eq_zero_of_one_le_infEdist`
* `Papers.«arxiv-2610.16208».exists_norm_le_of_transverse`,
  `Papers.«arxiv-2610.16208».indicator_eq_const_on_ball_of_one_le_infEdist`,
  `Papers.«arxiv-2610.16208».smoothedIndicator_eventuallyEq_of_one_le_infEdist`,
  `Papers.«arxiv-2610.16208».smoothedIndicator_eq_zero_or_one_of_one_le_infEdist`
* `Papers.«arxiv-2610.16208».hasCompactSupport_smoothedJacobian`,
  `Papers.«arxiv-2610.16208».integrable_smoothedJacobian`
* `Papers.«arxiv-2610.16208».isTransverse_halfSpaceFamily`,
  `Papers.«arxiv-2610.16208».intersectionNumberWith_halfSpaceFamily`,
  `Papers.«arxiv-2610.16208».intersectionNumber_halfSpaceFamily`
* `Papers.«arxiv-2610.16208».smoothedMap_mem_unitCube`,
  `Papers.«arxiv-2610.16208».interior_unitCube_eq`,
  `Papers.«arxiv-2610.16208».frontier_unitCube_eq`,
  `Papers.«arxiv-2610.16208».smoothedMap_exists_coord_eq_zero_or_one_of_norm_ge`,
  `Papers.«arxiv-2610.16208».smoothedMap_notMem_openCube_of_norm_ge`,
  `Papers.«arxiv-2610.16208».smoothedMap_mem_frontier_unitCube_of_norm_ge`

## Source correspondence

* `cochain_note.tex:242-257`: regularity, compact support of `J_U`, `F_U(S_R) ⊆ ∂[0, 1]^d`
* `cochain_note.tex:264`: `X_H = 1`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Convolution RealInnerProductSpace Topology

namespace Papers.arxiv_2610_16208

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Canonical radial mollifier -/

private lemma contDiffAt_norm_of_ne_zero {d : ℕ} {x : Euc d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Euc d ↦ ‖y‖) x := by
  have hsq : ContDiffAt ℝ ∞ (fun y : Euc d ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hrt : ContDiffAt ℝ ∞ Real.sqrt (‖x‖ ^ 2) := Real.contDiffAt_sqrt (by positivity)
  exact (hrt.comp x hsq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)

private lemma contDiff_canonicalRadialUnnorm (d : ℕ) :
    ContDiff ℝ ∞ (canonicalRadialUnnorm d) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : ‖x‖ < (1 / 4 : ℝ)
  · have hev : canonicalRadialUnnorm d =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (by linarith : (0 : ℝ) < 1 / 4 - ‖x‖)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [canonicalRadialUnnorm_def]
      exact Real.smoothTransition.one_of_one_le (by linarith [norm_le_norm_sub_add y x])
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := fun h0 ↦ by
      subst h0; simp only [norm_zero, not_lt] at hx; norm_num at hx
    rw [show canonicalRadialUnnorm d = fun y ↦ Real.smoothTransition (2 - 4 * ‖y‖) from
      funext (canonicalRadialUnnorm_def d)]
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm_of_ne_zero hx0)))

private lemma tsupport_canonicalRadialUnnorm_subset (d : ℕ) :
    tsupport (canonicalRadialUnnorm d) ⊆ Metric.ball 0 1 := by
  refine (closure_minimal (fun x hx ↦ ?_)
    (Metric.isClosed_closedBall (x := (0 : Euc d)) (ε := (1 / 2 : ℝ)))).trans
    (Metric.closedBall_subset_ball (by norm_num))
  rw [Function.mem_support, canonicalRadialUnnorm_def] at hx
  by_contra hmem
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hmem
  exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))

private lemma integral_canonicalRadialUnnorm_pos (d : ℕ) :
    0 < ∫ y : Euc d, canonicalRadialUnnorm d y := by
  have hc : HasCompactSupport (canonicalRadialUnnorm d) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport _)
      ((tsupport_canonicalRadialUnnorm_subset d).trans Metric.ball_subset_closedBall)
  have hint : Integrable (canonicalRadialUnnorm d) :=
    (contDiff_canonicalRadialUnnorm d).continuous.integrable_of_hasCompactSupport hc
  have hball_pos : 0 < (volume (Metric.ball (0 : Euc d) (1 / 4))).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hle_ball : (volume (Metric.ball (0 : Euc d) (1 / 4))).toReal ≤
      ∫ y in Metric.ball (0 : Euc d) (1 / 4), canonicalRadialUnnorm d y := by
    have h1 : (volume (Metric.ball (0 : Euc d) (1 / 4))).toReal =
        ∫ _ in Metric.ball (0 : Euc d) (1 / 4), (1 : ℝ) := by simp [Measure.real]
    rw [h1]
    refine setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
      hint.integrableOn measurableSet_ball fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [canonicalRadialUnnorm_def, Real.smoothTransition.one_of_one_le (by linarith)]
  exact hball_pos.trans_le (hle_ball.trans (setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun y ↦ by
      rw [canonicalRadialUnnorm_def]; exact Real.smoothTransition.nonneg _)))

/-- The canonical radial mollifier `canonicalMollifier d` satisfies `IsRadialMollifier`. -/
theorem isRadialMollifier_canonicalMollifier (d : ℕ) :
    IsRadialMollifier (canonicalMollifier d) := by
  rw [isRadialMollifier_iff]
  have hpos := integral_canonicalRadialUnnorm_pos d
  refine ⟨?_, ?_, fun x y hxy ↦ by simp [canonicalMollifier_def, canonicalRadialUnnorm_def, hxy],
    fun x ↦ ?_, ?_⟩
  · rw [show canonicalMollifier d = fun x ↦
        (∫ y : Euc d, canonicalRadialUnnorm d y)⁻¹ * canonicalRadialUnnorm d x from
      funext (canonicalMollifier_def d)]
    exact contDiff_const.mul (contDiff_canonicalRadialUnnorm d)
  · refine (closure_mono fun x hx ↦ ?_).trans (tsupport_canonicalRadialUnnorm_subset d)
    rw [Function.mem_support, canonicalMollifier_def] at hx
    rw [Function.mem_support]; exact right_ne_zero_of_mul hx
  · rw [canonicalMollifier_def]
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (by rw [canonicalRadialUnnorm_def]; exact Real.smoothTransition.nonneg _)
  · simp_rw [canonicalMollifier_def]; rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-! ### Regularity, bounds, and Lipschitz property of smoothed maps -/

private lemma IsRadialMollifier.contDiff {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) : ContDiff ℝ ∞ η := ((isRadialMollifier_iff η).mp hη).1

private lemma IsRadialMollifier.tsupport_subset {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) : tsupport η ⊆ Metric.ball 0 1 :=
  ((isRadialMollifier_iff η).mp hη).2.1

private lemma IsRadialMollifier.hasCompactSupport {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) : HasCompactSupport η :=
  IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport _)
    (hη.tsupport_subset.trans Metric.ball_subset_closedBall)

private lemma IsRadialMollifier.nonneg {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) (x : Euc d) : 0 ≤ η x :=
  ((isRadialMollifier_iff η).mp hη).2.2.2.1 x

private lemma IsRadialMollifier.integral_eq_one {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) : ∫ x, η x = 1 := ((isRadialMollifier_iff η).mp hη).2.2.2.2

private lemma IsRadialMollifier.integrable {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) : Integrable η :=
  hη.contDiff.continuous.integrable_of_hasCompactSupport hη.hasCompactSupport

private lemma lsmul_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp

private lemma locallyIntegrable_indicator_one {d : ℕ} {S : Set (Euc d)} (hS : MeasurableSet S) :
    LocallyIntegrable (S.indicator (fun _ ↦ (1 : ℝ))) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator hS

/-- The smoothed indicator `1_S * η` is `C^∞` whenever `S` is measurable and `η` is a radial
mollifier. -/
theorem contDiff_smoothedIndicator {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    ContDiff ℝ ∞ (smoothedIndicator η S) := by
  rw [smoothedIndicator_def]
  exact hη.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_indicator_one hS) (hη.contDiff : ContDiff ℝ (⊤ : ℕ∞) η)

/-- The smoothed map `F_U` is `C^∞` whenever each `U j` is measurable and `η` is a radial
mollifier. -/
theorem contDiff_smoothedMap {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, MeasurableSet (U j)) :
    ContDiff ℝ ∞ (smoothedMap η U) := by
  have heq : smoothedMap η U =
      fun x ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ smoothedIndicator η (U j) x) := by
    funext x; ext j; simp
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun j ↦ contDiff_smoothedIndicator hη (hU j))

private lemma linearMap_det_eq_matrix_det {d : ℕ} (A : Euc d →L[ℝ] Euc d) :
    LinearMap.det A.toLinearMap =
      Matrix.det (fun i j : Fin d ↦ (A (EuclideanSpace.single j 1) i : ℝ)) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b A.toLinearMap]
  congr 1

/-- The smoothed Jacobian `J_U = det(DF_U)` is `C^∞` whenever each `U j` is measurable and `η` is
a radial mollifier. -/
theorem contDiff_smoothedJacobian {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, MeasurableSet (U j)) :
    ContDiff ℝ ∞ (smoothedJacobian η U) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ (smoothedMap η U)) :=
    (contDiff_smoothedMap hη hU).fderiv_right (by simp)
  rw [show smoothedJacobian η U = fun x ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d,
        ((fderiv ℝ (smoothedMap η U) x) (EuclideanSpace.single i 1) (σ i) : ℝ) from
      funext fun x ↦ by
    rw [smoothedJacobian_def, linearMap_det_eq_matrix_det,
      Matrix.det_apply (M := fun i j : Fin d ↦
        ((fderiv ℝ (smoothedMap η U) x) (EuclideanSpace.single j 1) i : ℝ))]
    exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul _ _]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦
    (EuclideanSpace.proj (σ i) : Euc d →L[ℝ] ℝ).contDiff.comp (hdf.clm_apply contDiff_const))

/-- `smoothedIndicator η S` is nonnegative for any radial mollifier `η`. -/
theorem smoothedIndicator_nonneg {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ smoothedIndicator η S x := by
  rw [smoothedIndicator_def, convolution_def]
  refine integral_nonneg fun t ↦ mul_nonneg ?_ (hη.nonneg _)
  by_cases ht : t ∈ S
  · simp [Set.indicator_of_mem ht]
  · simp [Set.indicator_of_notMem ht]

/-- `smoothedIndicator η S` is bounded above by `1` for any radial mollifier `η`. -/
theorem smoothedIndicator_le_one {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : smoothedIndicator η S x ≤ 1 := by
  rw [smoothedIndicator_def, convolution_def]
  conv_rhs => rw [← hη.integral_eq_one, ← integral_sub_left_eq_self η volume x]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ ?_)
    (hη.integrable.comp_sub_left x) (Filter.Eventually.of_forall fun t ↦ ?_) <;>
  · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : t ∈ S
    · simp [Set.indicator_of_mem ht, hη.nonneg]
    · simp [Set.indicator_of_notMem ht, hη.nonneg]

/-- Uniform norm bound `‖smoothedMap η U x‖ ≤ √d`. -/
theorem norm_smoothedMap_le {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ‖smoothedMap η U x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt <|
    (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (show (∑ _j : Fin d, (1 : ℝ)) = d by simp)
  rw [smoothedMap_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [smoothedIndicator_nonneg hη (U j) x, smoothedIndicator_le_one hη (U j) x]

/-- Uniform norm bound `‖vecG U x‖ ≤ √d`. -/
theorem norm_vecG_le {d : ℕ} (U : Fin d → Set (EuclideanSpace ℝ (Fin d))) (x : Fin d → ℤ) :
    ‖vecG U x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt <|
    (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (show (∑ _j : Fin d, (1 : ℝ)) = d by simp)
  rw [vecG_apply]; by_cases hx : zToEuc d x ∈ U j <;> simp [hx]

/-- The smoothed map `smoothedMap η U` is globally Lipschitz whenever each `U j` is measurable and
`η` is a radial mollifier. -/
theorem lipschitzWith_smoothedMap {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : ∀ j, MeasurableSet (U j)) :
    LipschitzWith (Real.sqrt d * ∫ y, ‖fderiv ℝ η y‖).toNNReal (smoothedMap η U) := by
  have hlip (j : Fin d) :
      LipschitzWith (1 * ∫ y, ‖fderiv ℝ η y‖).toNNReal (smoothedIndicator η (U j)) := by
    rw [smoothedIndicator_def, ← lsmul_flip_eq, convolution_flip]
    refine hη.hasCompactSupport.lipschitzWith_convolution_left (hη.contDiff.of_le (by simp))
      (locallyIntegrable_indicator_one (hU j)) fun y ↦ ?_
    by_cases hy : y ∈ U j <;> simp [hy]
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hc0 : 0 ≤ ∫ z, ‖fderiv ℝ η z‖ := integral_nonneg fun z ↦ norm_nonneg _
  have hsq : ∑ j : Fin d, ‖(smoothedMap η U x - smoothedMap η U y) j‖ ^ 2 ≤
      ((Real.sqrt d * ∫ z, ‖fderiv ℝ η z‖) * ‖x - y‖) ^ 2 := by
    calc ∑ j : Fin d, ‖(smoothedMap η U x - smoothedMap η U y) j‖ ^ 2
        ≤ ∑ _j : Fin d, ((∫ z, ‖fderiv ℝ η z‖) * ‖x - y‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := (hlip j).norm_sub_le x y
          simp only [Real.norm_eq_abs, one_mul, Real.coe_toNNReal _ hc0] at hj
          rw [PiLp.sub_apply, smoothedMap_apply, smoothedMap_apply, Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (smoothedIndicator η (U j) x -
            smoothedIndicator η (U j) y)]) hj
      _ = ((Real.sqrt d * ∫ z, ‖fderiv ℝ η z‖) * ‖x - y‖) ^ 2 := by
          simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  exact (Real.sqrt_le_sqrt hsq).trans <|
    (Real.sqrt_sq (by positivity)).le.trans (by gcongr; exact Real.le_coe_toNNReal _)

/-! ### Localization away from boundaries and compact support of `smoothedJacobian` -/

private lemma ball_subset_of_one_le_infEdist {d : ℕ} {S : Set (Euc d)} {z : Euc d}
    (hz : 1 ≤ Metric.infEDist z (frontier S)) :
    (z ∈ S → Metric.ball z 1 ⊆ interior S) ∧ (z ∉ S → Metric.ball z 1 ⊆ (closure S)ᶜ) := by
  have hdisj : Metric.ball z 1 ⊆ interior S ∪ (closure S)ᶜ := fun y hy ↦ by
    have hnf : y ∉ frontier S := fun hyf ↦ by
      have hle := Metric.infEDist_le_edist_of_mem (x := z) hyf
      rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal, ENNReal.ofReal_one] at hy
      exact not_lt_of_ge hz (hle.trans_lt hy)
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hnf
    exact hnf.elim Or.inr Or.inl
  have hdo : Disjoint (interior S) (closure S)ᶜ :=
    Set.disjoint_iff_inter_eq_empty.mpr <| Set.ext fun y ↦
      ⟨fun ⟨h1, h2⟩ ↦ h2 (interior_subset_closure h1), False.elim⟩
  have hsplit := (convex_ball z 1).isPreconnected.subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl hdo hdisj
  have hz_b : z ∈ Metric.ball z 1 := Metric.mem_ball_self zero_lt_one
  exact ⟨fun hzS ↦ hsplit.elim id fun hc ↦ False.elim (hc hz_b (subset_closure hzS)),
    fun hznS ↦ hsplit.elim (fun hi ↦ False.elim (hznS (interior_subset (hi hz_b)))) id⟩

/-- Points in a convex set separated by `≥ 1` from `frontier S` have the same membership in `S`.
-/
theorem mem_iff_of_forall_infEdist_ge_one {d : ℕ} {S K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) {p₀ p : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ K) (hp : p ∈ K)
    (hsep : ∀ z ∈ K, 1 ≤ Metric.infEDist z (frontier S)) :
    p ∈ S ↔ p₀ ∈ S := by
  have hcov : K ⊆ interior S ∪ (closure S)ᶜ := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact Or.inl ((ball_subset_of_one_le_infEdist (hsep z hz)).1 hzS
        (Metric.mem_ball_self zero_lt_one))
    · exact Or.inr ((ball_subset_of_one_le_infEdist (hsep z hz)).2 hzS
        (Metric.mem_ball_self zero_lt_one))
  have hdo : Disjoint (interior S) (closure S)ᶜ :=
    Set.disjoint_iff_inter_eq_empty.mpr <| Set.ext fun y ↦
      ⟨fun ⟨h1, h2⟩ ↦ h2 (interior_subset_closure h1), False.elim⟩
  rcases hK.isPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      hdo hcov with h1 | h2
  · exact iff_of_true (interior_subset (h1 hp)) (interior_subset (h1 hp₀))
  · exact iff_of_false (fun h ↦ h2 hp (subset_closure h)) (fun h ↦ h2 hp₀ (subset_closure h))

private lemma smoothedIndicator_eq_of_forall_tsupport {d : ℕ} {η : Euc d → ℝ}
    (hη : IsRadialMollifier η) {S : Set (Euc d)} {z : Euc d} (c : ℝ)
    (hc : ∀ t, z - t ∈ tsupport η → S.indicator (fun _ ↦ (1 : ℝ)) t = c) :
    smoothedIndicator η S z = c := by
  rw [smoothedIndicator_def, convolution_def]
  have heq : (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ) (S.indicator (fun _ ↦ 1) t) (η (z - t))) =
      fun t ↦ c * η (z - t) := funext fun t ↦ by
    by_cases ht : z - t ∈ tsupport η
    · simp [hc t ht]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp ht).self_of_nhds]
  rw [heq, integral_const_mul, integral_sub_left_eq_self η volume z, hη.integral_eq_one, mul_one]

/-- On any convex set separated by `≥ 1` from `frontier S`, `smoothedIndicator η S` is constant
equal to the indicator at a basepoint `p₀`. -/
theorem smoothedIndicator_eq_const_of_forall_infEdist_ge_one {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {S K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K)
    {p₀ p : EuclideanSpace ℝ (Fin d)} (hp₀ : p₀ ∈ K) (hp : p ∈ K)
    (hsep : ∀ z ∈ K, 1 ≤ Metric.infEDist z (frontier S)) :
    smoothedIndicator η S p = by classical exact if p₀ ∈ S then 1 else 0 := by
  have hiff := mem_iff_of_forall_infEdist_ge_one hK hp₀ hp hsep
  have hball := ball_subset_of_one_le_infEdist (hsep p hp)
  refine smoothedIndicator_eq_of_forall_tsupport hη _ fun t ht ↦ ?_
  have ht_ball : t ∈ Metric.ball p 1 := by
    have hb := hη.tsupport_subset ht
    rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hb
    rwa [Metric.mem_ball, dist_eq_norm]
  by_cases hp₀S : p₀ ∈ S
  · have htS : t ∈ S := interior_subset (hball.1 (hiff.mpr hp₀S) ht_ball)
    simp [Set.indicator_of_mem htS, hp₀S]
  · have htn : t ∉ S := fun h ↦ hball.2 (fun hpS ↦ hp₀S (hiff.mp hpS)) ht_ball (subset_closure h)
    simp [Set.indicator_of_notMem htn, hp₀S]

/-- If the indicator `1_S` equals `c` on `Metric.ball x 1`, then `smoothedIndicator η S` equals `c`
on an open ball around `x`. -/
theorem smoothedIndicator_eventuallyEq_of_one_le_infEdist {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : ∀ t ∈ Metric.ball x 1, S.indicator (fun _ ↦ (1 : ℝ)) t = c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball x δ, smoothedIndicator η S z = c := by
  obtain ⟨r, hr1, hts⟩ : ∃ r : ℝ, r < 1 ∧ tsupport η ⊆ Metric.closedBall 0 r := by
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨y₀, hy₀, hmax⟩ :=
        hη.hasCompactSupport.exists_isMaxOn hne continuous_norm.continuousOn
      have hb := hη.tsupport_subset hy₀; rw [Metric.mem_ball, dist_zero_right] at hb
      exact ⟨‖y₀‖, hb, fun z hz ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hmax hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨0, zero_lt_one, by simp [hne]⟩
  refine ⟨1 - r, sub_pos.mpr hr1, fun z hz ↦
    smoothedIndicator_eq_of_forall_tsupport hη c fun t ht ↦ hc t ?_⟩
  have hrt := hts ht; rw [Metric.mem_closedBall, dist_zero_right] at hrt
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz ⊢
  calc ‖x - t‖ = ‖(x - z) + (z - t)‖ := by abel_nf
    _ ≤ ‖x - z‖ + ‖z - t‖ := norm_add_le _ _
    _ < (1 - r) + r := add_lt_add_of_lt_of_le hz hrt
    _ = 1 := sub_add_cancel 1 r

/-- If `x` has distance at least `1` from `frontier S`, then `1_S` is constant `1` on
`Metric.ball x 1` when `x ∈ S` and constant `0` on `Metric.ball x 1` when `x ∉ S`. -/
theorem indicator_eq_const_on_ball_of_one_le_infEdist {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ Metric.infEDist x (frontier S)) :
    (x ∈ S → ∀ t ∈ Metric.ball x 1, S.indicator (fun _ ↦ (1 : ℝ)) t = 1) ∧
      (x ∉ S → ∀ t ∈ Metric.ball x 1, S.indicator (fun _ ↦ (1 : ℝ)) t = 0) :=
  ⟨fun hxS _ ht ↦ Set.indicator_of_mem
      (interior_subset ((ball_subset_of_one_le_infEdist hx).1 hxS ht)) _,
    fun hxnS _ ht ↦ Set.indicator_of_notMem
      (fun h ↦ (ball_subset_of_one_le_infEdist hx).2 hxnS ht (subset_closure h)) _⟩

/-- If `x` has distance at least `1` from `frontier S`, then `smoothedIndicator η S x` equals `1`
when `x ∈ S` and `0` when `x ∉ S`. -/
theorem smoothedIndicator_eq_zero_or_one_of_one_le_infEdist {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ Metric.infEDist x (frontier S)) :
    (x ∈ S → smoothedIndicator η S x = 1) ∧ (x ∉ S → smoothedIndicator η S x = 0) := by
  have hind := indicator_eq_const_on_ball_of_one_le_infEdist hx
  refine ⟨fun hxS ↦ ?_, fun hxnS ↦ ?_⟩
  · obtain ⟨δ, hδ, hc⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.1 hxS)
    exact hc x (Metric.mem_ball_self hδ)
  · obtain ⟨δ, hδ, hc⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.2 hxnS)
    exact hc x (Metric.mem_ball_self hδ)

/-- If `x` has distance at least `1` from `frontier S`, then
`fderiv ℝ (smoothedIndicator η S) x = 0`. -/
theorem fderiv_smoothedIndicator_eq_zero_of_one_le_infEdist {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {S : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 1 ≤ Metric.infEDist x (frontier S)) :
    fderiv ℝ (smoothedIndicator η S) x = 0 := by
  have hind := indicator_eq_const_on_ball_of_one_le_infEdist hx
  by_cases hxS : x ∈ S
  · obtain ⟨δ, hδ, hconst⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.1 hxS)
    have hev : smoothedIndicator η S =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with z hz; exact hconst z hz
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  · obtain ⟨δ, hδ, hconst⟩ := smoothedIndicator_eventuallyEq_of_one_le_infEdist hη (hind.2 hxS)
    have hev : smoothedIndicator η S =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with z hz; exact hconst z hz
    rw [hev.fderiv_eq]; exact fderiv_const_apply _

/-- For a transverse family `U`, every point simultaneously within distance `< 1` of all
boundaries `frontier (U j)` lies in a closed ball of positive radius `R`. -/
theorem exists_norm_le_of_transverse {d : ℕ}
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      (∀ j : Fin d, Metric.infEDist x (frontier (U j)) < 1) → ‖x‖ ≤ R := by
  obtain ⟨-, c, hc0, _, hcbound⟩ := (isTransverse_iff U).mp hU
  refine ⟨max 1 (max c⁻¹ ((d + 2 : ℝ) ^ c⁻¹)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hlt ↦ ?_⟩
  have hpsi : psiU U x ≤ (d + 1 : ℕ) := by
    rw [psiU_def]
    calc 1 + ∑ j : Fin d, Metric.infEDist x (frontier (U j))
        ≤ 1 + ∑ _j : Fin d, (1 : ℝ≥0∞) := by gcongr with j; exact (hlt j).le
      _ = (d + 1 : ℕ) := by simp [add_comm]
  by_contra! hRx
  have h1 : ((d + 2 : ℕ) : ℝ) ≤ ‖x‖ ^ c := by
    calc ((d + 2 : ℕ) : ℝ) = ((d + 2 : ℝ) ^ c⁻¹) ^ c := by
          simp [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ d + 2), inv_mul_cancel₀ hc0.ne']
      _ ≤ ‖x‖ ^ c := Real.rpow_le_rpow (by positivity)
          (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hRx).le hc0.le
  have h2 : (d + 2 : ℕ) ≤ d + 1 := by
    exact_mod_cast (ENNReal.ofReal_natCast (d + 2) ▸
      (ENNReal.ofReal_le_ofReal h1).trans
        (hcbound x (((le_max_left _ _).trans (le_max_right _ _)).trans hRx.le))).trans hpsi
  omega

/-- For a transverse family `U` and a radial mollifier `η`, `smoothedJacobian η U` has compact
support. -/
theorem hasCompactSupport_smoothedJacobian {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) : HasCompactSupport (smoothedJacobian η U) := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_transverse hU
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine hR x fun j ↦ ?_; by_contra! hge; apply Function.mem_support.mp hx
  rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]
  refine Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ ?_
  have hUm : ∀ i, MeasurableSet (U i) := fun i ↦ (((isTransverse_iff U).mp hU).1 i).measurableSet
  have hdiff := ((contDiff_smoothedMap hη hUm).differentiable (by simp) x).hasFDerivAt
  have hproj := ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).hasFDerivAt.comp x hdiff).fderiv
  have heq : (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) ∘ smoothedMap η U =
      smoothedIndicator η (U j) := funext fun z ↦ by simp
  rw [heq, fderiv_smoothedIndicator_eq_zero_of_one_le_infEdist hη hge] at hproj
  simpa using (congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1)) hproj).symm

/-- The smoothed Jacobian `smoothedJacobian η U` is integrable for transverse `U` and a radial
mollifier `η`. -/
theorem integrable_smoothedJacobian {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) {U : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsTransverse U) : Integrable (smoothedJacobian η U) :=
  (contDiff_smoothedJacobian hη
    fun j ↦ (((isTransverse_iff U).mp hU).1 j).measurableSet).continuous
      |>.integrable_of_hasCompactSupport (hasCompactSupport_smoothedJacobian hη hU)

/-! ### Mapping large spheres into the frontier of `[0, 1]^d` -/

/-- Every value of `smoothedMap η U` lies in the closed unit cube `[0, 1]^d`. -/
theorem smoothedMap_mem_unitCube {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) (U : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedMap η U x ∈
      {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1} :=
  fun j ↦ by
    rw [smoothedMap_apply]
    exact ⟨smoothedIndicator_nonneg hη (U j) x, smoothedIndicator_le_one hη (U j) x⟩

/-- The interior of the closed unit cube `[0, 1]^d` is the open unit cube `(0, 1)^d`. -/
theorem interior_unitCube_eq (d : ℕ) :
    interior {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1} =
      {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1} := by
  let C : Set (Euc d) := {z | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1}
  let O : Set (Euc d) := {z | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1}
  have hO_open : IsOpen O := by
    rw [show O = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Ioo (0 : ℝ) 1 from by
      ext z; simp [O]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous
  refine Subset.antisymm (fun z hz j ↦ ?_)
    (interior_maximal (fun z hz j ↦ Set.Ioo_subset_Icc_self (hz j)) hO_open)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hmem_add : z + (ε / 2) • EuclideanSpace.single j (1 : ℝ) ∈ C :=
    interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (by positivity), show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
      linarith
  have hmem_sub : z - (ε / 2) • EuclideanSpace.single j (1 : ℝ) ∈ C :=
    interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity),
        show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
      linarith
  have h1 := (hmem_add j).2
  have h2 := (hmem_sub j).1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The frontier of the closed unit cube `[0, 1]^d` consists of points in `[0, 1]^d` with at
least one coordinate equal to `0` or `1`. -/
theorem frontier_unitCube_eq (d : ℕ) :
    frontier {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1} =
      {z : EuclideanSpace ℝ (Fin d) |
        (∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ j : Fin d, z j = 0 ∨ z j = 1} := by
  let C : Set (Euc d) := {z | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1}
  have hC_closed : IsClosed C := by
    rw [show C = ⋂ j : Fin d, (EuclideanSpace.proj j) ⁻¹' Set.Icc (0 : ℝ) 1 from by
      ext z; simp [C]]
    exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
  ext z
  rw [frontier, Set.mem_sdiff, hC_closed.closure_eq, interior_unitCube_eq d]
  simp only [Set.mem_ofPred_eq, not_forall, Set.mem_Ioo, not_and_or, not_lt]
  refine ⟨fun ⟨hzC, j, hj⟩ ↦ ⟨hzC, j, ?_⟩, fun ⟨hzC, j, hj⟩ ↦ ⟨hzC, j, ?_⟩⟩
  · exact hj.imp (fun h ↦ le_antisymm h (hzC j).1) (fun h ↦ le_antisymm (hzC j).2 h)
  · exact hj.imp (fun h ↦ h.le) (fun h ↦ h.ge)

/-- For a transverse family `U` and a radial mollifier `η`, outside a ball of positive radius `R`,
at least one coordinate of `smoothedMap η U x` equals `0` or `1`. -/
theorem smoothedMap_exists_coord_eq_zero_or_one_of_norm_ge {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      ∃ j : Fin d, smoothedMap η U x j = 0 ∨ smoothedMap η U x j = 1 := by
  obtain ⟨R₀, hR₀, hbound⟩ := exists_norm_le_of_transverse hU
  refine ⟨R₀ + 1, by linarith, fun x hx ↦ ?_⟩
  have hnot : ¬ (∀ j : Fin d, Metric.infEDist x (frontier (U j)) < 1) := fun hlt ↦ by
    linarith [hbound x hlt]
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hval := smoothedIndicator_eq_zero_or_one_of_one_le_infEdist hη hj
  refine ⟨j, ?_⟩
  by_cases hxU : x ∈ U j
  · exact Or.inr (by simpa [smoothedMap_apply] using hval.1 hxU)
  · exact Or.inl (by simpa [smoothedMap_apply] using hval.2 hxU)

/-- For a transverse family `U` and a radial mollifier `η`, outside a ball of positive radius `R`,
`smoothedMap η U x` does not lie in the open unit cube `(0, 1)^d`. -/
theorem smoothedMap_notMem_openCube_of_norm_ge {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      smoothedMap η U x ∉
        {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Ioo (0 : ℝ) 1} := by
  obtain ⟨R, hR, hcoord⟩ := smoothedMap_exists_coord_eq_zero_or_one_of_norm_ge hη hU
  refine ⟨R, hR, fun x hx hmem ↦ ?_⟩
  obtain ⟨j, hj0 | hj1⟩ := hcoord x hx
  · exact absurd (hj0 ▸ (hmem j).1) (lt_irrefl 0)
  · exact absurd (hj1 ▸ (hmem j).2) (lt_irrefl 1)

/-- For a transverse family `U` and a radial mollifier `η`, outside a ball of positive radius `R`,
`smoothedMap η U x` lies in the frontier `∂([0, 1]^d)` of the closed unit cube. -/
theorem smoothedMap_mem_frontier_unitCube_of_norm_ge {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη : IsRadialMollifier η)
    {U : Fin d → Set (EuclideanSpace ℝ (Fin d))} (hU : IsTransverse U) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      smoothedMap η U x ∈
        frontier {z : EuclideanSpace ℝ (Fin d) | ∀ j : Fin d, z j ∈ Set.Icc (0 : ℝ) 1} := by
  obtain ⟨R, hR, hcoord⟩ := smoothedMap_exists_coord_eq_zero_or_one_of_norm_ge hη hU
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  rw [frontier_unitCube_eq]
  exact ⟨smoothedMap_mem_unitCube hη U x, hcoord x hx⟩

/-! ### Coordinate half-spaces and `X_H = 1` -/

private lemma infEDist_frontier_halfSpace (d : ℕ) (j : Fin d) (x : Euc d) :
    Metric.infEDist x (frontier (halfSpace d j)) = ENNReal.ofReal |x j| := by
  have hopen : IsOpen (halfSpace d j) := by
    rw [show halfSpace d j = (EuclideanSpace.proj j) ⁻¹' Ioi 0 from by ext y; simp]
    exact isOpen_Ioi.preimage (EuclideanSpace.proj j).continuous
  have hfr : frontier (halfSpace d j) = {y : Euc d | y j = 0} := by
    have hcl : closure (halfSpace d j) = {y : Euc d | 0 ≤ y j} := by
      refine Subset.antisymm (closure_minimal (fun y hy ↦ le_of_lt ((mem_halfSpace j y).mp hy))
        (by rw [show {y : Euc d | 0 ≤ y j} = (EuclideanSpace.proj j) ⁻¹' Ici 0 from by ext y; simp]
            exact isClosed_Ici.preimage (EuclideanSpace.proj j).continuous))
        fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨y + (ε / 2) • EuclideanSpace.single j 1,
          by simp [mem_halfSpace]; linarith [Set.mem_ofPred_eq.mp hy],
          by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
              (by positivity), show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
             linarith⟩
    ext y
    rw [frontier, Set.mem_sdiff, hopen.interior_eq, hcl, Set.mem_ofPred_eq, mem_halfSpace,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1,
      fun hy ↦ ⟨hy ▸ le_rfl, fun hlt ↦ lt_irrefl (0 : ℝ) (hy ▸ hlt)⟩⟩
  rw [hfr]
  refine le_antisymm ((Metric.infEDist_le_edist_of_mem (x := x)
      (y := x - (x j) • EuclideanSpace.single j 1) (by simp)).trans_eq ?_)
    (Metric.le_infEDist.mpr fun y hy ↦ ?_)
  · rw [edist_dist, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one]
  · rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (by rw [show |x j| = |(x - y) j| by simp [Set.mem_ofPred_eq.mp hy]]
          exact PiLp.norm_apply_le (x - y) j)

/-- The coordinate half-space family `halfSpaceFamily d` is transverse for all `d : ℕ`. -/
theorem isTransverse_halfSpaceFamily (d : ℕ) : IsTransverse (halfSpaceFamily d) := by
  rw [isTransverse_iff]
  refine ⟨fun j ↦ ?_, 1 / 2, by norm_num, by norm_num, fun x hx ↦ ?_⟩
  · rw [show halfSpaceFamily d j = (EuclideanSpace.proj j) ⁻¹' Ioi 0 from by ext y; simp]
    exact isOpen_Ioi.preimage (EuclideanSpace.proj j).continuous
  · have hx1 : (1 : ℝ) ≤ ‖x‖ := by norm_num at hx; linarith
    have hrpow : ‖x‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one ‖x‖)
    have hnorm_le : ‖x‖ ≤ ∑ j : Fin d, |x j| := by
      have hsq : ‖x‖ ^ 2 ≤ (∑ j : Fin d, |x j|) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          fun j _ ↦ abs_nonneg (x j)
      nlinarith [norm_nonneg x, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (x j)]
    rw [psiU_def]; simp_rw [halfSpaceFamily_apply, infEDist_frontier_halfSpace]
    calc ENNReal.ofReal (‖x‖ ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal (1 + ∑ j : Fin d, |x j|) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 + ∑ j : Fin d, ENNReal.ofReal |x j| := by
          rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
            ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]

/-- For any radial mollifier `η`, the half-space intersection number equals `1`. -/
theorem intersectionNumberWith_halfSpaceFamily {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : IsRadialMollifier η) : intersectionNumberWith η (halfSpaceFamily d) = 1 := by
  rw [intersectionNumberWith_def]
  rcases d with _ | k
  · rw [show smoothedJacobian η (halfSpaceFamily 0) = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
        rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]; exact Matrix.det_isEmpty,
      integral_const, smul_eq_mul, mul_one,
      show (Set.univ : Set (Euc 0)) = TauCeti.fullSimplex 0 from by ext z; simp,
      TauCeti.volume_real_fullSimplex 0]
    simp
  · rw [show halfSpaceFamily (k + 1) = halfSpace (k + 1) from
      funext (halfSpaceFamily_apply (k + 1))]
    let g (j : Fin (k + 1)) (t : ℝ) : ℝ :=
      smoothedIndicator η (halfSpace (k + 1) j) (t • EuclideanSpace.single j 1)
    have hopen (j : Fin (k + 1)) : MeasurableSet (halfSpace (k + 1) j) := by
      rw [← halfSpaceFamily_apply]
      exact (((isTransverse_iff (halfSpaceFamily (k + 1))).mp
        (isTransverse_halfSpaceFamily (k + 1))).1 j).measurableSet
    have hcoord (j : Fin (k + 1)) (x : Euc (k + 1)) :
        smoothedIndicator η (halfSpace (k + 1) j) x = g j (x j) := by
      dsimp only [g]; rw [smoothedIndicator_def, ← lsmul_flip_eq, convolution_flip]
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      congr 1; funext y; congr 1
      have hmem : x - y ∈ halfSpace (k + 1) j ↔
          x j • EuclideanSpace.single j (1 : ℝ) - y ∈ halfSpace (k + 1) j := by
        simp [mem_halfSpace]
      by_cases h : x - y ∈ halfSpace (k + 1) j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]
    have hg_cd (j : Fin (k + 1)) : ContDiff ℝ ∞ (g j) :=
      (contDiff_smoothedIndicator hη (hopen j)).comp (contDiff_id.smul contDiff_const)
    have hjac (x : Euc (k + 1)) :
        smoothedJacobian η (halfSpace (k + 1)) x = ∏ j : Fin (k + 1), deriv (g j) (x j) := by
      rw [smoothedJacobian_def, linearMap_det_eq_matrix_det]
      have hFdiff := ((contDiff_smoothedMap hη hopen).differentiable (by simp) x).hasFDerivAt
      have hmat : (fun i j : Fin (k + 1) ↦
          ((fderiv ℝ (smoothedMap η (halfSpace (k + 1))) x)
            (EuclideanSpace.single j 1) i : ℝ)) =
          Matrix.diagonal (fun j ↦ deriv (g j) (x j)) := by
        ext i j
        have hproj :=
          ((EuclideanSpace.proj i : Euc (k + 1) →L[ℝ] ℝ).hasFDerivAt.comp x hFdiff).fderiv
        have heq : (EuclideanSpace.proj i : Euc (k + 1) →L[ℝ] ℝ) ∘
            smoothedMap η (halfSpace (k + 1)) =
            g i ∘ (EuclideanSpace.proj i : Euc (k + 1) →L[ℝ] ℝ) :=
          funext fun y ↦ by simp [hcoord]
        rw [heq] at hproj
        have hchain := (((hg_cd i).differentiable (by simp) (x i)).hasDerivAt.comp_hasFDerivAt x
          (EuclideanSpace.proj i : Euc (k + 1) →L[ℝ] ℝ).hasFDerivAt).fderiv
        have heval := congrArg (fun L : Euc (k + 1) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
          (hproj.symm.trans hchain)
        simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
          Matrix.diagonal_apply] at heval ⊢
        rw [heval]; by_cases hij : i = j <;> simp [hij]
      rw [hmat, Matrix.det_diagonal]
    have hg_pt (j : Fin (k + 1)) (t : ℝ) (ht : 1 ≤ |t|) :
        g j t = by classical exact if 0 < t then 1 else 0 := by
      have hsep : ∀ z ∈ ({t • EuclideanSpace.single j (1 : ℝ)} : Set _),
          1 ≤ Metric.infEDist z (frontier (halfSpace (k + 1) j)) := by
        rintro z rfl; rw [infEDist_frontier_halfSpace]; simpa [PiLp.single_apply] using ht
      have h := smoothedIndicator_eq_const_of_forall_infEdist_ge_one hη (convex_singleton _)
        (mem_singleton _) (mem_singleton _) hsep
      have hm : t • EuclideanSpace.single j (1 : ℝ) ∈ halfSpace (k + 1) j ↔ 0 < t := by
        simp [mem_halfSpace]
      simpa [g, hm] using h
    have hint_j (j : Fin (k + 1)) : ∫ t : ℝ, deriv (g j) t = 1 := by
      have hsupp : ∀ t ∉ Icc (-1 : ℝ) 1, deriv (g j) t = 0 := fun t ht ↦ by
        have hge : 1 ≤ Metric.infEDist (t • EuclideanSpace.single j (1 : ℝ))
            (frontier (halfSpace (k + 1) j)) := by
          rw [infEDist_frontier_halfSpace]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
            ENNReal.one_le_ofReal]
          rcases not_and_or.mp (mem_Icc.not.mp ht) with h | h
          · exact le_trans (by linarith [not_le.mp h]) (neg_le_abs t)
          · exact le_trans (not_le.mp h).le (le_abs_self t)
        have hf0 := fderiv_smoothedIndicator_eq_zero_of_one_le_infEdist hη hge
        have hdiff := ((contDiff_smoothedIndicator hη (hopen j)).differentiable (by simp)
          (t • EuclideanSpace.single j 1)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j 1) t := by
          simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))
        have hd := (hdiff.comp_hasDerivAt t hline).deriv
        change deriv (g j) t = _ at hd; rw [hd, hf0]; simp
      have hcont : Continuous (deriv (g j)) := (hg_cd j).continuous_deriv (by simp)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ ((hg_cd j).differentiable (by simp) t).hasDerivAt)
          (hcont.intervalIntegrable (-1) 1),
        hg_pt j 1 (by norm_num), hg_pt j (-1) (by norm_num)]
      norm_num
    simp_rw [hjac]
    rw [← (PiLp.volume_preserving_toLp (Fin (k + 1))).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))
      (fun x : Euc (k + 1) ↦ ∏ j, deriv (g j) (x j))]
    simp only [MeasurableEquiv.toLp_apply]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]; simp [hint_j]

/-- The canonical half-space intersection number equals `1`. -/
theorem intersectionNumber_halfSpaceFamily (d : ℕ) :
    intersectionNumber (halfSpaceFamily d) = 1 := by
  rw [intersectionNumber_def]
  exact intersectionNumberWith_halfSpaceFamily (isRadialMollifier_canonicalMollifier d)

end Papers.arxiv_2610_16208

end
