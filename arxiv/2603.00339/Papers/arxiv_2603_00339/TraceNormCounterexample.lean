module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamel Benameur, Chokri Elhechmi, Gmar
   Benhenda, "Laplace problem with an exponential nonlinear boundary condition",
   arXiv:2603.00339, https://arxiv.org/abs/2603.00339. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.00339/README.md.
-/

public import Papers.arxiv_2603_00339.VariationalSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexample to Uniform Trace Norm Bound and Admissible Data Non-Vacuity

This module proves that the uniform trace-norm bound `‖τ‖ ≤ 1` and the resulting inequality
`β_p ≤ λ_p` asserted in Section 2 of *Laplace problem with an exponential nonlinear boundary
condition* by Jamel Benameur, Chokri Elhechmi, and Gmar Benhenda (`arXiv:2603.00339`) do not
hold uniformly over admissible boundary partitions, together with non-vacuity of the standing
hypotheses, under standard Lean axioms.

## Main Results

- `exists_partition_betaConst_gt`: for every `p ≥ 2` and `M : ℝ`, there exists an admissible
  boundary partition `P` satisfying `M < betaConst P p`, constructed via `C¹` logarithmic cutoffs
  around a shrinking Dirichlet arc.
- `exists_partition_traceOpNorm_gt`, `not_forall_partition_traceOpNorm_le_one`, and
  `not_forall_partition_betaConst_le_lambdaConst`: refutation of the paper's claim `‖τ‖ ≤ 1` and
  `β_p ≤ λ_p` independent of `Γ_D`.
- `exists_admissible_robinBoundaryData`: explicit non-vacuity witness on
  `canonicalBoundaryPartition` with nonzero `φ_N`, `g`, and `φ_R` satisfying
  `AdmissibleRobinWeight`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology Gradient ContDiff InnerProductSpace

namespace Papers.arxiv_2603_00339

local instance factTwoPiPosCtr : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def ctrBasePoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma norm_sq_sub_ctrBasePoint {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCircle) :
    ‖x - ctrBasePoint‖ ^ 2 = 2 - 2 * x 0 := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hnorm_x : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq x
    rw [hx1, one_pow, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, ctrBasePoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  linarith

private def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

private def hermiteStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

private lemma abs_hermiteStepDeriv_le (t : ℝ) : |hermiteStepDeriv t| ≤ 3 / 2 := by
  dsimp [hermiteStepDeriv]; split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1; rw [abs_of_nonneg (by nlinarith)]; nlinarith [sq_nonneg (t - 1 / 2)]

private lemma continuous_hermiteStepDeriv : Continuous hermiteStepDeriv := by
  have h1 : Continuous (fun t : ℝ ↦ if t ≤ 1 then 6 * t * (1 - t) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun t ht ↦ by
      have ht1 : t = 1 := ht
      rw [ht1]; ring
  have h2 : Continuous (fun t : ℝ ↦ if t ≤ 0 then (0 : ℝ) else
      if t ≤ 1 then 6 * t * (1 - t) else 0) :=
    Continuous.if_le continuous_const h1 continuous_id continuous_const fun t ht ↦ by
      have ht0 : t = 0 := ht
      rw [ht0]; norm_num
  refine h2.congr fun t ↦ ?_
  dsimp [hermiteStepDeriv]
  by_cases h0 : t ≤ 0
  · simp [h0]
  · by_cases h1 : 1 ≤ t
    · by_cases hle : t ≤ 1
      · have ht1 : t = 1 := le_antisymm hle h1
        subst ht1; simp [h0]
      · simp [h0, h1, hle]
    · simp [h0, h1, le_of_not_ge h1]

private lemma hasDerivAt_hermiteStep (t : ℝ) : HasDerivAt hermiteStep (hermiteStepDeriv t) t := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * s * (1 - s)) s :=
    fun s ↦ by
      convert ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2) using 1
      ring
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · refine by
      simpa [hermiteStepDeriv, hlt0.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hlt0] with s hs; simp [hermiteStep, hs.le])
  · have hleft : HasDerivWithinAt hermiteStep 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by simp [hermiteStep, Set.mem_Iic.mp hs]) (by simp [hermiteStep])
    have hright : HasDerivWithinAt hermiteStep 0 (Ici 0) 0 :=
      (by simpa using (hpoly 0).hasDerivWithinAt (s := Ici 0) :
        HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Ici 0) 0).congr_of_eventuallyEq
        (by
          filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds zero_lt_one)] with s ⟨hs0, hs1⟩
          by_cases h0 : s = 0
          · subst h0; simp [hermiteStep]
          · simp [hermiteStep, not_le.mpr (lt_of_le_of_ne hs0 (Ne.symm h0)), not_le.mpr hs1])
        (by simp [hermiteStep])
    simpa [hermiteStepDeriv, Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
    · simpa [hermiteStepDeriv, not_le.mpr hgt0, not_le.mpr hlt1] using
        (hpoly t).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hgt0 hlt1] with s ⟨hs0, hs1⟩
          simp [hermiteStep, not_le.mpr hs0, not_le.mpr hs1])
    · have hleft : HasDerivWithinAt hermiteStep 0 (Iic 1) 1 :=
        (by simpa using (hpoly 1).hasDerivWithinAt (s := Iic 1) :
          HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Iic 1) 1).congr_of_eventuallyEq
          (by
            filter_upwards [inter_mem_nhdsWithin (Iic 1) (Ioi_mem_nhds zero_lt_one)]
              with s ⟨hs1, hs0⟩
            by_cases h1 : s = 1
            · subst h1; simp [hermiteStep]; norm_num
            · simp [hermiteStep, not_le.mpr hs0, not_le.mpr (lt_of_le_of_ne hs1 h1)])
          (by simp [hermiteStep]; norm_num)
      have hright : HasDerivWithinAt hermiteStep 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) (1 : ℝ)).congr
          (fun s hs ↦ by
            have hs1 : 1 ≤ s := Set.mem_Ici.mp hs
            simp [hermiteStep, show ¬ s ≤ 0 by linarith, hs1]) (by simp [hermiteStep])
      simpa [hermiteStepDeriv, Set.Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · simpa [hermiteStepDeriv, show ¬ t ≤ 0 by linarith, hgt1.le] using
        (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hgt1] with s hs
          have hs1 : 1 < s := hs; simp [hermiteStep, show ¬ s ≤ 0 by linarith, hs1.le])

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_hermiteStep t).differentiableAt,
    continuous_hermiteStepDeriv.congr fun t ↦ (hasDerivAt_hermiteStep t).deriv.symm⟩

private def logCutoff (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖x - ctrBasePoint‖ < ε then 0
  else hermiteStep (Real.log (‖x - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε))

private lemma logCutoff_eventuallyEq_of_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ε ≤ ‖x - ctrBasePoint‖) :
    logCutoff ε =ᶠ[𝓝 x]
      fun y ↦ hermiteStep (Real.log (‖y - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε)) := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ε / 2 < ‖y - ctrBasePoint‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [hopen.mem_nhds (by linarith : ε / 2 < ‖x - ctrBasePoint‖)] with y hy
  dsimp only [logCutoff]
  split_ifs with hylt
  · have hratio : ‖y - ctrBasePoint‖ ^ 2 / ε ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hε0)).mpr (pow_le_pow_left₀ (norm_nonneg _) hylt.le 2)
    have hpos_r : 0 < ‖y - ctrBasePoint‖ ^ 2 / ε ^ 2 := by
      have : 0 < ‖y - ctrBasePoint‖ := by linarith
      positivity
    have harg : Real.log (‖y - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos_r.le hratio) hlog_pos.le
    simp only [hermiteStep, harg, ↓reduceIte]
  · rfl

private lemma contDiff_logCutoff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ContDiff ℝ 1 (logCutoff ε) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hlt : ‖x - ctrBasePoint‖ < ε
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - ctrBasePoint‖ < ε} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (by filter_upwards [hopen.mem_nhds hlt] with y hy; simp [logCutoff, hy])
  · have hx_ge : ε ≤ ‖x - ctrBasePoint‖ := not_lt.mp hlt
    have hcd_ratio : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y - ctrBasePoint‖ ^ 2 / ε ^ 2) x :=
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (ε ^ 2)).contDiffAt
    have hne0 : ‖x - ctrBasePoint‖ ^ 2 / ε ^ 2 ≠ 0 := by
      have : 0 < ‖x - ctrBasePoint‖ := lt_of_lt_of_le hε0 hx_ge; positivity
    exact (contDiff_hermiteStep.contDiffAt.comp x
      ((hcd_ratio.log hne0).div_const (Real.log (1 / ε)))).congr_of_eventuallyEq
      (logCutoff_eventuallyEq_of_ge hε0 hε1 hx_ge)

private lemma norm_gradient_logCutoff_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (logCutoff ε) x‖ ^ 2 ≤
      if ε < ‖x - ctrBasePoint‖ ∧ ‖x - ctrBasePoint‖ < Real.sqrt ε then
        9 / (Real.log (1 / ε) ^ 2 * ‖x - ctrBasePoint‖ ^ 2)
      else 0 := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  by_cases hlt : ‖x - ctrBasePoint‖ < ε
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ‖y - ctrBasePoint‖ < ε} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    have hfd : HasFDerivAt (logCutoff ε) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (by filter_upwards [hopen.mem_nhds hlt] with y hy; simp [logCutoff, hy])
    have hg0 : ∇ (logCutoff ε) x = 0 :=
      (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfd)).gradient
    rw [hg0, norm_zero, zero_pow two_ne_zero]; split_ifs <;> positivity
  · have hge_eps : ε ≤ ‖x - ctrBasePoint‖ := not_lt.mp hlt
    have hx_pos : 0 < ‖x - ctrBasePoint‖ := lt_of_lt_of_le hε0 hge_eps
    let arg : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ Real.log (‖y - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε)
    have hfd_sq := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const ctrBasePoint).norm_sq
    have hfd_ratio := (HasFDerivAt.const_mul hfd_sq (ε ^ 2)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ div_eq_inv_mul (‖y - ctrBasePoint‖ ^ 2) (ε ^ 2))
    have hfd_arg := (HasFDerivAt.const_mul (hfd_ratio.log (by positivity))
      (Real.log (1 / ε))⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ div_eq_inv_mul _ (Real.log (1 / ε)))
    have hfd_full := ((hasDerivAt_hermiteStep (arg x)).comp_hasFDerivAt x
      hfd_arg).congr_of_eventuallyEq (logCutoff_eventuallyEq_of_ge hε0 hε1 hge_eps)
    have hgrad_eq : ∇ (logCutoff ε) x =
        (hermiteStepDeriv (arg x) * 2 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖ ^ 2)) •
          (x - ctrBasePoint) := by
      refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
      convert hfd_full using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left,
        nsmul_eq_mul, Nat.cast_ofNat, id_eq]
      field_simp [hε0.ne', hx_pos.ne', hlog_pos.ne']
    rw [hgrad_eq]
    split_ifs with hmid
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < Real.log (1 / ε) * ‖x - ctrBasePoint‖ ^ 2)]
      have hhd := abs_hermiteStepDeriv_le (arg x)
      have hbound :
          |hermiteStepDeriv (arg x)| * 2 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖ ^ 2) *
            ‖x - ctrBasePoint‖ ≤ 3 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖) := by
        calc
          |hermiteStepDeriv (arg x)| * 2 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖ ^ 2) *
              ‖x - ctrBasePoint‖
              ≤ (3 / 2) * 2 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖ ^ 2) *
                  ‖x - ctrBasePoint‖ := by gcongr
          _ = 3 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖) := by
                field_simp [hx_pos.ne', hlog_pos.ne']
      have hsq := pow_le_pow_left₀ (by positivity) hbound 2
      have heq : (3 / (Real.log (1 / ε) * ‖x - ctrBasePoint‖)) ^ 2 =
          9 / (Real.log (1 / ε) ^ 2 * ‖x - ctrBasePoint‖ ^ 2) := by
        field_simp [hx_pos.ne', hlog_pos.ne']; ring
      linarith
    · have hderiv0 : hermiteStepDeriv (arg x) = 0 := by
        by_cases heq_eps : ‖x - ctrBasePoint‖ = ε
        · simp [hermiteStepDeriv, arg, heq_eps, div_self (sq_pos_of_pos hε0).ne']
        · have hge_sq : Real.sqrt ε ≤ ‖x - ctrBasePoint‖ :=
            not_lt.mp fun hlt_sq ↦ hmid ⟨lt_of_le_of_ne hge_eps (Ne.symm heq_eps), hlt_sq⟩
          have harg1 : 1 ≤ arg x := by
            dsimp [arg]; rw [one_le_div hlog_pos]
            refine Real.log_le_log (by positivity) ?_
            have hsq_ge : ε ≤ ‖x - ctrBasePoint‖ ^ 2 := by
              have h := pow_le_pow_left₀ (Real.sqrt_nonneg ε) hge_sq 2
              rwa [Real.sq_sqrt hε0.le] at h
            rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
          simp [hermiteStepDeriv, not_le.mpr (lt_of_lt_of_le zero_lt_one harg1), harg1]
      simp [hderiv0]

private lemma diskSurfaceMeasure_leftSemicircle :
    ENNReal.ofReal Real.pi ≤ diskSurfaceMeasure {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0} := by
  let Sneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0}
  let Spos : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  have hSneg_m : MeasurableSet Sneg :=
    isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const |>.measurableSet
  have hSpos_m : MeasurableSet Spos :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous |>.measurableSet
  have hsymm : diskSurfaceMeasure Spos = diskSurfaceMeasure Sneg := by
    rw [diskSurfaceMeasure_eq_map_haarAddCircle,
      Measure.map_apply measurable_circleParam hSpos_m,
      Measure.map_apply measurable_circleParam hSneg_m,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    let shift : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
      fun t ↦ t + ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
    have hpre : shift ⁻¹' (circleParam ⁻¹' Sneg) = circleParam ⁻¹' Spos := by
      ext t
      induction t using QuotientAddGroup.induction_on with
      | H θ =>
        change (circleParam (((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi)))) 0 ≤ 0 ↔
          0 ≤ (circleParam ((θ : ℝ) : AddCircle (2 * Real.pi))) 0
        rw [circleParam_coe, circleParam_coe]; simp [Real.cos_add_pi]
    rw [← hpre]
    exact (measurePreserving_add_right
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) _).measure_preimage
      (hSneg_m.preimage measurable_circleParam).nullMeasurableSet
  have hle : 2 * ENNReal.ofReal Real.pi ≤ 2 * diskSurfaceMeasure Sneg := by
    calc
      2 * ENNReal.ofReal Real.pi = ENNReal.ofReal (2 * Real.pi) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = diskSurfaceMeasure Set.univ := diskSurfaceMeasure_univ.symm
      _ ≤ diskSurfaceMeasure (Sneg ∪ Spos) := measure_mono (fun x _ ↦ le_total (x 0) 0)
      _ ≤ diskSurfaceMeasure Sneg + diskSurfaceMeasure Spos := measure_union_le Sneg Spos
      _ = 2 * diskSurfaceMeasure Sneg := by rw [hsymm, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hle

private lemma setIntegral_logCutoff_gradient_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (logCutoff ε) x‖ ^ 2 ≤
      9 * Real.pi / Real.log (1 / ε) := by
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hsq_eps_lt : Real.sqrt ε < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsq_eps_gt : ε < Real.sqrt ε := by rw [Real.lt_sqrt hε0.le]; nlinarith
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    if ε < ‖z‖ ∧ ‖z‖ < Real.sqrt ε then 9 / (Real.log (1 / ε) ^ 2 * ‖z‖ ^ 2) else 0
  have hF_meas : Measurable F := Measurable.ite
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)
    (measurable_const.div (measurable_const.mul (continuous_norm.measurable.pow_const 2)))
    measurable_const
  have hF_int : IntegrableOn F (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have : IsFiniteMeasure (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ, unitDisk_coe]; exact measure_ball_lt_top⟩
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (9 / (Real.log (1 / ε) ^ 2 * ε ^ 2)) (ae_of_all _ fun z ↦ ?_)
    dsimp [F]; split_ifs with hz
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0.le hz.1.le 2) (sq_nonneg _))
    · rw [abs_zero]; positivity
  have hgrad_cont : Continuous (∇ (logCutoff ε)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      ((contDiff_logCutoff hε0 hε1).continuous_fderiv (by simp))
  have hgrad_int : IntegrableOn (fun x ↦ ‖∇ (logCutoff ε) x‖ ^ 2)
      (unitDisk : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((hgrad_cont.norm.pow 2).continuousOn.integrableOn_compact
      (by rw [closure_unitDisk]; exact isCompact_closedBall 0 1)).mono_set subset_closure
  have hF_int_all : Integrable F volume := by
    refine (integrableOn_iff_integrable_of_support_subset fun z hz ↦ ?_).mp hF_int
    rw [Function.mem_support] at hz
    have hmid : ε < ‖z‖ ∧ ‖z‖ < Real.sqrt ε := by by_contra h; exact hz (by simp [F, h])
    rw [unitDisk_coe, mem_ball_zero_iff]; linarith
  have hshift_le :
      ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (logCutoff ε) x‖ ^ 2 ≤
        ∫ z in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), F z := by
    have h1 := setIntegral_mono_on hgrad_int ((hF_int_all.comp_sub_right ctrBasePoint).integrableOn)
      unitDisk.isOpen.measurableSet fun x _ ↦ norm_gradient_logCutoff_le hε0 hε1 x
    have h2 : ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), F (x - ctrBasePoint) ≤
        ∫ x, F (x - ctrBasePoint) :=
      setIntegral_le_integral (hF_int_all.comp_sub_right ctrBasePoint)
        (ae_of_all _ fun x ↦ by dsimp [F]; split_ifs <;> positivity)
    have h3 : ∫ x, F (x - ctrBasePoint) = ∫ z, F z :=
      (measurePreserving_sub_right volume ctrBasePoint).integral_comp
        (MeasurableEquiv.subRight ctrBasePoint).measurableEmbedding F
    have h4 : ∫ z, F z = ∫ z in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), F z := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
      rw [unitDisk_coe, mem_ball_zero_iff, not_lt] at hz
      simp [F, show ¬ (ε < ‖z‖ ∧ ‖z‖ < Real.sqrt ε) from fun ⟨_, hlt⟩ ↦ by linarith]
    linarith
  have hpolar :
      ∫ z in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), F z = 9 * Real.pi / Real.log (1 / ε) := by
    rw [integral_unitDisk_polar hF_int]
    have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        r * ∫ t, F (r • circleParam t) ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)) =
          Set.indicator (Set.Ioo ε (Real.sqrt ε))
            (fun r ↦ (9 / Real.log (1 / ε) ^ 2) * r⁻¹) r := by
      intro r ⟨hr0, _⟩
      have hnorm : ∀ t, ‖r • circleParam t‖ = r := fun t ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_circleParam, mul_one]
      simp_rw [F, hnorm]
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      by_cases hmid : r ∈ Set.Ioo ε (Real.sqrt ε)
      · simp only [Set.indicator_of_mem hmid, hmid.1, hmid.2, and_self, ↓reduceIte]
        field_simp [hr0.ne', hlog_pos.ne']
      · have hnot : ¬ (ε < r ∧ r < Real.sqrt ε) := hmid
        simp only [Set.indicator_of_notMem hmid, hnot, ↓reduceIte, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ioo]
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo ε (Real.sqrt ε) = Set.Ioo ε (Real.sqrt ε) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨lt_trans hε0 h.1, lt_trans h.2 (by linarith)⟩, h⟩⟩
    rw [hinter, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hsq_eps_gt.le,
      integral_inv_of_pos hε0 (Real.sqrt_pos.mpr hε0)]
    have hlog_eq : Real.log (Real.sqrt ε / ε) = Real.log (1 / ε) / 2 := by
      rw [Real.log_div (Real.sqrt_pos.mpr hε0).ne' hε0.ne', Real.log_sqrt hε0.le,
        Real.log_div one_ne_zero hε0.ne', Real.log_one]
      ring
    rw [hlog_eq]; field_simp [hlog_pos.ne']
  linarith

/-- For every `p ≥ 2` and every `M : ℝ`, there exists an admissible boundary partition `P` whose
trace constant satisfies `M < betaConst P p`. -/
theorem exists_partition_betaConst_gt {p : ℝ} (hp : 2 ≤ p) (M : ℝ) :
    ∃ P : BoundaryPartition, M < betaConst P p := by
  let M' : ℝ := max M 1 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 1]
  have hM_lt : M < M' := by dsimp [M']; linarith [le_max_left M 1]
  let ε : ℝ := min (1 / 8) (Real.exp (-(9 * Real.pi * M' ^ 2)))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_ge : 9 * Real.pi * M' ^ 2 ≤ Real.log (1 / ε) := by
    have hinv : Real.exp (9 * Real.pi * M' ^ 2) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h1 := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε ≤ _)
        (Real.exp_pos (9 * Real.pi * M' ^ 2)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hinv
  have hlog_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (by positivity) hlog_ge
  let P : BoundaryPartition := smallDirichletPartition ε hε0 (by linarith)
  refine ⟨P, ?_⟩
  have hcd := contDiff_logCutoff hε0 hε1
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitDisk) (p := 2) isOpen_univ hcd.contDiffOn
      (by rw [closure_unitDisk]; exact isCompact_closedBall 0 1) subset_closure (subset_univ _)
  have htr_ae :
      (diskTraceL w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure] logCutoff ε := by
    rw [diskTraceL_apply]
    exact TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn zero_lt_two
      isBoundedLipschitzDomain_unitDisk hcd.continuous.continuousOn hw_val
  have hw_mem : w ∈ TauCeti.PDE.scalarMixedDirichletSubmodule zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D := by
    rw [TauCeti.PDE.mem_scalarMixedDirichletSubmodule_iff]
    refine Lp.ext ?_
    have hpart := TauCeti.PDE.partialBoundaryTraceL_ae_eq zero_lt_two
      isBoundedLipschitzDomain_unitDisk P.Γ_D w
    rw [← diskTraceL_apply] at hpart
    filter_upwards [hpart, ae_restrict_of_ae htr_ae,
      ae_restrict_mem P.measurableSet_D, Lp.coeFn_zero ℝ 2 (diskSurfaceMeasure.restrict P.Γ_D)]
      with x h1 h2 hxD h0
    rw [h1, h2, h0]
    have hxD' : x ∈ unitCircle ∩ ball ctrBasePoint ε := by
      simpa [P, ctrBasePoint] using hxD
    simp [logCutoff, show ‖x - ctrBasePoint‖ < ε by simpa [mem_ball, dist_eq_norm] using hxD'.2]
  let u : DirichletSpace P := ⟨⟨w, hw_mem⟩⟩
  have hu_norm_sq : ‖u‖ ^ 2 ≤ 9 * Real.pi / Real.log (1 / ε) := by
    rw [norm_dirichletSpace_eq, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
    have hcongr :
        ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖TauCeti.W1p.gradient w x‖ ^ 2 =
          ∫ x in (unitDisk : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (logCutoff ε) x‖ ^ 2 :=
      integral_congr_ae (hw_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]; exact setIntegral_logCutoff_gradient_le hε0 hε1
  have hu_norm_le : ‖u‖ ≤ 1 / M' := by
    have hdiv : 9 * Real.pi / Real.log (1 / ε) ≤ (1 / M') ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hlog_pos (sq_pos_of_pos hM'_pos), one_mul]
      exact hlog_ge
    nlinarith [norm_nonneg u, show 0 ≤ 1 / M' by positivity]
  have hu_Lp_ge : 1 ≤ (MeasureTheory.eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ENNReal.ofReal p) diskSurfaceMeasure).toReal := by
    have hp_pos : 0 < p := by linarith
    have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
    have hmem := memLp_dirichletTrace P hp u
    let Sneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0}
    have hSneg_m : MeasurableSet Sneg :=
      isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const |>.measurableSet
    have hsupp_ae : ∀ᵐ x ∂diskSurfaceMeasure, x ∈ unitCircle := by
      have hU : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x ∈ unitCircle} :=
        isClosed_sphere.measurableSet
      rw [diskSurfaceMeasure_eq_map_haarAddCircle,
        ae_map_iff measurable_circleParam.aemeasurable hU]
      exact ae_of_all _ circleParam_mem_unitCircle
    have hge1_ae : ∀ᵐ x ∂(diskSurfaceMeasure.restrict Sneg), (1 : ℝ≥0∞) ≤ ‖logCutoff ε x‖ₑ ^ p := by
      filter_upwards [ae_restrict_of_ae hsupp_ae, ae_restrict_mem hSneg_m] with x hxC hxS
      have hsq := norm_sq_sub_ctrBasePoint hxC
      have hsq_ge2 : 2 ≤ ‖x - ctrBasePoint‖ ^ 2 := by have hx0 : x 0 ≤ 0 := hxS; linarith
      have hge_eps : ¬ ‖x - ctrBasePoint‖ < ε := fun hlt ↦ by
        have : ‖x - ctrBasePoint‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - ctrBasePoint)]
        linarith
      have harg1 : 1 ≤ Real.log (‖x - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε) := by
        rw [one_le_div hlog_pos]; refine Real.log_le_log (by positivity) ?_
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]; nlinarith
      have hnot0 : ¬ Real.log (‖x - ctrBasePoint‖ ^ 2 / ε ^ 2) / Real.log (1 / ε) ≤ 0 :=
        not_le.mpr (lt_of_lt_of_le zero_lt_one harg1)
      have hval : logCutoff ε x = 1 := by
        simp only [logCutoff, hermiteStep, hge_eps, hnot0, harg1, ↓reduceIte]
      rw [hval, eNorm_one, ENNReal.one_rpow]
    have htr_u : (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        diskSurfaceMeasure] logCutoff ε := by simpa only [dirichletTraceL2L_apply] using htr_ae
    have heLp_ge : (1 : ℝ≥0∞) ≤ eLpNorm (dirichletTraceL2L P u : EuclideanSpace ℝ (Fin 2) → ℝ)
        (ENNReal.ofReal p) diskSurfaceMeasure := by
      rw [eLpNorm_congr_ae htr_u,
        eLpNorm_eq_eLpNorm' hp_ne ENNReal.ofReal_ne_top hcd.continuous.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
      have hlint : (1 : ℝ≥0∞) ≤ ∫⁻ x, ‖logCutoff ε x‖ₑ ^ p ∂diskSurfaceMeasure := by
        calc
          (1 : ℝ≥0∞) ≤ ENNReal.ofReal Real.pi := by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
          _ ≤ diskSurfaceMeasure Sneg := diskSurfaceMeasure_leftSemicircle
          _ = ∫⁻ _x in Sneg, (1 : ℝ≥0∞) ∂diskSurfaceMeasure := by rw [setLIntegral_const, one_mul]
          _ ≤ ∫⁻ x in Sneg, ‖logCutoff ε x‖ₑ ^ p ∂diskSurfaceMeasure := lintegral_mono_ae hge1_ae
          _ ≤ ∫⁻ x, ‖logCutoff ε x‖ₑ ^ p ∂diskSurfaceMeasure := setLIntegral_le_lintegral _ _
      simpa using ENNReal.rpow_le_rpow hlint (show 0 ≤ 1 / p by positivity)
    simpa using ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne heLp_ge
  have hM'_le : M' ≤ betaConst P p := by
    have h1 : 1 ≤ betaConst P p * (1 / M') :=
      hu_Lp_ge.trans ((eLpNorm_dirichletTrace_le P hp u).trans
        (mul_le_mul_of_nonneg_left hu_norm_le (betaConst_pos P hp).le))
    rwa [mul_one_div, one_le_div hM'_pos] at h1
  linarith

/-- For every `M : ℝ`, there exists an admissible boundary partition `P` whose trace operator
norm satisfies `M < traceOpNorm P`. -/
theorem exists_partition_traceOpNorm_gt (M : ℝ) : ∃ P : BoundaryPartition, M < traceOpNorm P := by
  obtain ⟨lam2, hlam2, hbound⟩ :=
    exists_lipschitz_trace_Lp_embedding isBoundedLipschitzDomain_unitDisk (le_refl 2)
  obtain ⟨P, hP⟩ := exists_partition_betaConst_gt (le_refl 2) (lam2 * max M 1)
  refine ⟨P, ?_⟩
  have hcmp : betaConst P 2 ≤ lam2 * traceOpNorm P :=
    betaConst_le_mul_traceOpNorm P (le_refl 2) hlam2 fun u ↦ by
      simpa only [diskTraceL_apply] using (hbound u).2.1
  have hlt : lam2 * M < lam2 * traceOpNorm P := by
    have hle : lam2 * M ≤ lam2 * max M 1 := mul_le_mul_of_nonneg_left (le_max_left M 1) hlam2.le
    linarith
  exact lt_of_mul_lt_mul_left hlt hlam2.le

/-- Refutation of the uniform bound `∀ P, traceOpNorm P ≤ 1` (Section 2, line 258). -/
theorem not_forall_partition_traceOpNorm_le_one :
    ¬ ∀ P : BoundaryPartition, traceOpNorm P ≤ 1 := by
  intro hall; obtain ⟨P, hP⟩ := exists_partition_traceOpNorm_gt 1; linarith [hall P]

/-- Refutation of the uniform bound `∀ P, betaConst P p ≤ lambdaConst p` for every `p ≥ 2`
(Section 2, line 258). -/
theorem not_forall_partition_betaConst_le_lambdaConst {p : ℝ} (hp : 2 ≤ p) :
    ¬ ∀ P : BoundaryPartition, betaConst P p ≤ lambdaConst p := by
  intro hall
  obtain ⟨P, hP⟩ := exists_partition_betaConst_gt hp (lambdaConst p)
  linarith [hall P]

/-- Non-vacuity of the standing hypotheses: on `canonicalBoundaryPartition`, there exist boundary
data `D` (with `α = 1 / 2` and strictly nonzero `φ_N`, `g`, `φ_R`) and `ξ = 1 / 2 ∈ (0, 1)`
satisfying `AdmissibleRobinWeight`. -/
theorem exists_admissible_robinBoundaryData :
    ∃ (P : BoundaryPartition) (D : RobinBoundaryData P) (ξ : ℝ),
      AdmissibleRobinWeight P D ξ ∧ D.φ_R ≠ 0 ∧ D.g ≠ 0 := by
  let P : BoundaryPartition := canonicalBoundaryPartition
  have hfin_N : IsFiniteMeasure (diskSurfaceMeasure.restrict P.Γ_N) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)⟩
  have hfin_R : IsFiniteMeasure (diskSurfaceMeasure.restrict P.Γ_R) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (by
        rw [diskSurfaceMeasure_univ]; exact ENNReal.ofReal_lt_top)⟩
  have h1N : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (diskSurfaceMeasure.restrict P.Γ_N) := memLp_const 1
  have h1R : MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2
      (diskSurfaceMeasure.restrict P.Γ_R) := memLp_const 1
  let φN : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_N) := h1N.toLp _
  let gR : MeasureTheory.Lp ℝ 2 (diskSurfaceMeasure.restrict P.Γ_R) := h1R.toLp _
  have hφN_ne : φN ≠ 0 := by
    intro h0
    have h0ae : (h1N.toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_N] 0 := by
      change (φN : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure.restrict P.Γ_N] 0
      rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_N] 0 := h1N.coeFn_toLp.symm.trans h0ae
    have hzero : diskSurfaceMeasure P.Γ_N = 0 := by
      have hset : {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≠ 0} = Set.univ := by ext; simp
      have hnull := MeasureTheory.ae_iff.mp hae
      change diskSurfaceMeasure.restrict P.Γ_N {x | ¬ (1 : ℝ) = 0} = 0 at hnull
      rwa [hset, Measure.restrict_apply_univ] at hnull
    exact P.pos_N.ne' hzero
  have hgR_ne : gR ≠ 0 := by
    intro h0
    have h0ae : (h1R.toLp _ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_R] 0 := by
      change (gR : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[diskSurfaceMeasure.restrict P.Γ_R] 0
      rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    have hae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[
        diskSurfaceMeasure.restrict P.Γ_R] 0 := h1R.coeFn_toLp.symm.trans h0ae
    have hzero : diskSurfaceMeasure P.Γ_R = 0 := by
      have hset : {x : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≠ 0} = Set.univ := by ext; simp
      have hnull := MeasureTheory.ae_iff.mp hae
      change diskSurfaceMeasure.restrict P.Γ_R {x | ¬ (1 : ℝ) = 0} = 0 at hnull
      rwa [hset, Measure.restrict_apply_univ] at hnull
    exact P.pos_R.ne' hzero
  let D0 : RobinBoundaryData P :=
    ⟨1 / 2, by norm_num, by norm_num, φN, hφN_ne, gR, ContinuousMap.const _ 0⟩
  let c : ℝ := (1 / 4) * constantLambda P D0
  have hc_pos : 0 < c := mul_pos (by norm_num) (constantLambda_pos P D0)
  let D : RobinBoundaryData P :=
    ⟨1 / 2, by norm_num, by norm_num, φN, hφN_ne, gR, ContinuousMap.const _ c⟩
  have hLam_eq : constantLambda P D = constantLambda P D0 := by simp [D, D0]
  refine ⟨P, D, 1 / 2, ?_, ?_, hgR_ne⟩
  · rw [admissibleRobinWeight_def]
    refine ⟨by norm_num, by norm_num, fun y ↦ ?_⟩
    change 0 ≤ c ∧ c ≤ (1 / 2) * constantLambda P D
    rw [hLam_eq]
    exact ⟨hc_pos.le, by dsimp [c]; linarith [constantLambda_pos P D0]⟩
  · intro h0
    obtain ⟨xR, hxR⟩ := P.nonempty_R
    have hv : D.φ_R ⟨xR, subset_closure hxR⟩ = 0 := by rw [h0]; rfl
    exact hc_pos.ne' hv

end Papers.arxiv_2603_00339

end
