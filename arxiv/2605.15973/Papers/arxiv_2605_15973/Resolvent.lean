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

public import Papers.arxiv_2605_15973.Energy
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Resolvent Existence, Maximal Dissipativity, and Compactness for the TMB Operator

Variation-of-parameters solvability of `(s • I - A) u = φ` for `s > 0`, maximal dissipativity
(`IsMDissipative`) of `tmbOperatorReal v R P`, contraction resolvent norm bound `‖(s • I - A)⁻¹‖
≤ s⁻¹`, graph-to-zone `H¹` continuous linear projections, and compactness of the resolvent on
`TMBRealSpace` (`arXiv:2605.15973`, Sections 2 and 4).

## Main declarations

* `smul_sub_tmbOperatorReal_surjective`: surjectivity of `s • I - A` for `s > 0`.
* `isMDissipative_tmbOperatorReal`: maximal dissipativity of `tmbOperatorReal v R P`.
* `mem_resolventSet_tmbOperatorReal`: membership `(0, ∞) ⊆ resolventSet (tmbOperatorReal v R P)`.
* `norm_resolvent_tmbOperatorReal_le`: contraction bound `‖(s • I - A)⁻¹‖ ≤ s⁻¹`.
* `cZoneGraphCLM`, `cZoneGraphCLM_apply`, `qZoneGraphCLM`, `qZoneGraphCLM_apply`: continuous
  linear recovery of the zone `H¹(I_i)` pieces from the graph of `tmbOperatorReal v R P`.
* `isCompactOperator_resolvent_tmbOperatorReal`: compactness of `(s • I - A)⁻¹` for `s > 0`.

## Source correspondence

* Section 2, generation proposition (lines 360–369): `isMDissipative_tmbOperatorReal`.
* Section 4, `\label{invers}`: `smul_sub_tmbOperatorReal_surjective`,
  `mem_resolventSet_tmbOperatorReal`, `norm_resolvent_tmbOperatorReal_le`,
  `isCompactOperator_resolvent_tmbOperatorReal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory NormedSpace Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator NNReal Topology

/-! ### 1. Zone Variation of Parameters and Surjectivity of `s • I - A` -/

private noncomputable def resolventZoneMatrix (v : Fin 4 → ℝ) (R P s : ℝ) (i : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => -((s + R * P ^ 2) / v i)
    | 0, 1 => (R * P) / v i
    | 1, 0 => -(R * P)
    | 1, 1 => s + R

private lemma absolutelyContinuousOnInterval_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (a b : ℝ) : AbsolutelyContinuousOnInterval f a b :=
  hf.continuous.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    Set.countable_empty (fun t _ ↦ (hf.differentiable one_ne_zero t).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn.intervalIntegrable

private lemma hasDerivAt_exp_entry (F : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (t • F) j k) ((F * exp (x • F)) j k) x := by
  have hcomm : exp (x • F) * F = F * exp (x • F) :=
    ((Commute.refl F).smul_left x).exp_left
  have hexp : HasDerivAt (fun u : ℝ ↦ exp (u • F)) (F * exp (x • F)) x :=
    hcomm ▸ hasDerivAt_exp_smul_const (𝕂 := ℝ) F x
  let evalJK : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ j k)
  exact evalJK.hasFDerivAt.comp_hasDerivAt x hexp

private lemma contDiff_exp_entry (F : Matrix (Fin 2) (Fin 2) ℝ) (j k : Fin 2) :
    ContDiff ℝ 1 (fun t : ℝ ↦ exp (t • F) j k) := by
  let evalJK : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ j k)
  have hsmul : ContDiff ℝ 1 (fun t : ℝ ↦ t • F) := contDiff_id.smul contDiff_const
  exact evalJK.contDiff.comp ((NormedSpace.contDiff_exp ℝ).comp hsmul)

private lemma exists_zone_ode_solution (i : Fin 4) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))))
    (α : Fin 2 → ℝ) :
    ∃ wc wq : ZoneH1Real i,
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) wc).1 = α 0 ∧
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) wq).1 = α 1 ∧
      TauCeti.W1p.gradient wc =
        (F 0 0) • TauCeti.W1p.value wc + (F 0 1) • TauCeti.W1p.value wq + g 0 ∧
      TauCeti.W1p.gradient wq =
        (F 1 0) • TauCeti.W1p.value wc + (F 1 1) • TauCeti.W1p.value wq + g 1 := by
  let a := zoneLeft i
  let b := zoneRight i
  have hab : a < b := zoneLeft_lt_zoneRight i
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp [a, b]⟩
  have hg_int : ∀ m : Fin 2, IntegrableOn (g m : ℝ → ℝ) (Set.Ioo a b) volume :=
    fun m ↦ (Lp.memLp (g m)).integrable one_le_two
  let rhsH : Fin 2 → ℝ → ℝ := fun j y ↦
    exp ((-y) • F) j 0 * g 0 y + exp ((-y) • F) j 1 * g 1 y
  have hrhsH_int : ∀ j : Fin 2, IntegrableOn (rhsH j) (Set.Ioo a b) volume := fun j ↦ by
    have hc : ∀ m : Fin 2, ContinuousOn (fun y : ℝ ↦ exp ((-y) • F) j m) (Set.Icc a b) :=
      fun m ↦ ((contDiff_exp_entry (-F) j m).continuous.congr fun y ↦ by
        rw [neg_smul, smul_neg]).continuousOn
    have hmul : ∀ m : Fin 2,
        IntegrableOn (fun y ↦ exp ((-y) • F) j m * g m y) (Set.Ioo a b) volume := fun m ↦ by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc m)
      refine Integrable.mono' ((hg_int m).norm.const_mul (max C 0)) ?_ ?_
      · exact (((hc m).mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo).mul (hg_int m).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hC y (Ioo_subset_Icc_self hy)).trans (le_max_left C 0)) (norm_nonneg (g m y))
    exact (hmul 0).add (hmul 1)
  have hrhsH_iiv : ∀ j : Fin 2, IntervalIntegrable (rhsH j) volume a b :=
    fun j ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (hrhsH_int j)
  let H : Fin 2 → ℝ → ℝ := fun j x ↦
    (exp (-(a • F)) *ᵥ α) j + ∫ y in a..x, rhsH j y
  have hH_cont : ∀ j : Fin 2, ContinuousOn (H j) (Set.Icc a b) := fun j ↦
    continuousOn_const.add (by
      simpa [Set.uIcc_of_le hab.le] using
        intervalIntegral.continuousOn_primitive_interval' (hrhsH_iiv j) left_mem_uIcc)
  have hH_weak : ∀ j : Fin 2,
      TauCeti.HasWeakLineDerivOn volume (zoneOpen i) (H j) (rhsH j) 1 := fun j ↦ by
    have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := zoneOpen i) (v := 1)
      ((exp (-(a • F)) *ᵥ α) j)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hrhsH_int j))
    exact h0.congr_ae_deriv (EventuallyEq.of_eq (zero_add (rhsH j)))
  have hH_ac : ∀ j : Fin 2, AbsolutelyContinuousOnInterval (H j) a b := fun j ↦
    (hH_weak j).absolutelyContinuousOnInterval (hrhsH_int j) (hH_cont j) EventuallyEq.rfl hab.le
  have hH_deriv : ∀ j : Fin 2, ∀ᵐ y, y ∈ Set.uIoc a b → HasDerivAt (H j) (rhsH j y) y :=
    fun j ↦ (hH_weak j).ae_hasDerivAt ((hH_cont j).mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
  let Y : Fin 2 → ℝ → ℝ := fun k x ↦ exp (x • F) k 0 * H 0 x + exp (x • F) k 1 * H 1 x
  have hY_cont : ∀ k : Fin 2, ContinuousOn (Y k) (Set.Icc a b) := fun k ↦
    ((contDiff_exp_entry F k 0).continuous.continuousOn.mul (hH_cont 0)).add
      ((contDiff_exp_entry F k 1).continuous.continuousOn.mul (hH_cont 1))
  have hY_left : ∀ k : Fin 2, Y k a = α k := fun k ↦ by
    have hHa_eq : ∀ j : Fin 2, H j a = (exp (-(a • F)) *ᵥ α) j := fun j ↦ by simp [H]
    have hvec : exp (a • F) *ᵥ (exp (-(a • F)) *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, Matrix.exp_mul_exp_neg, Matrix.one_mulVec]
    calc Y k a
        = (exp (a • F) *ᵥ fun j ↦ H j a) k := by
            simp [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      _ = (exp (a • F) *ᵥ (exp (-(a • F)) *ᵥ α)) k := by simp [hHa_eq]
      _ = α k := congrFun hvec k
  let dY : Fin 2 → ℝ → ℝ := fun k y ↦ F k 0 * Y 0 y + F k 1 * Y 1 y + g k y
  have hdY_memLp : ∀ k : Fin 2, MemLp (dY k) 2 (volume.restrict (Set.Ioo a b)) := fun k ↦ by
    have hYm : ∀ m : Fin 2, MemLp (Y m) 2 (volume.restrict (Set.Ioo a b)) := fun m ↦
      (memLp_two_iff_integrable_sq_norm
        (((hY_cont m).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
        ((((hY_cont m).norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    exact (((hYm 0).const_smul (F k 0)).add ((hYm 1).const_smul (F k 1))).add (Lp.memLp (g k))
  have hdY_int : ∀ k : Fin 2, IntegrableOn (dY k) (Set.Ioo a b) volume :=
    fun k ↦ (hdY_memLp k).integrable one_le_two
  have hY_ftc : ∀ (k : Fin 2) {x : ℝ}, x ∈ Set.Icc a b →
      Y k x = α k + ∫ y in a..x, dY k y := fun k {x} hx ↦ by
    have hsub : Set.uIcc a x ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc_right hx.2
    have hsub_Icc : Set.uIcc a x ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2
    have hterm : ∀ j : Fin 2,
        exp (x • F) k j * H j x - exp (a • F) k j * H j a =
          ∫ y in a..x, ((F * exp (y • F)) k j * H j y + exp (y • F) k j * rhsH j y) := fun j ↦ by
      have hE_ac : AbsolutelyContinuousOnInterval (fun y ↦ exp (y • F) k j) a b :=
        absolutelyContinuousOnInterval_of_contDiff (contDiff_exp_entry F k j) a b
      have hH_der_sub : ∀ᵐ y, y ∈ Set.uIoc a x → HasDerivAt (H j) (rhsH j y) y := by
        filter_upwards [hH_deriv j] with y hy hmem
        rw [Set.uIoc_of_le hx.1] at hmem
        exact hy (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Ioc_right hx.2 hmem)
      have hibp := (hE_ac.mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        ((hH_ac j).mono hsub)
        (Eventually.of_forall fun y _ ↦ hasDerivAt_exp_entry F k j y) hH_der_sub
      have hi1 : IntervalIntegrable (fun y ↦ exp (y • F) k j * rhsH j y) volume a x :=
        ((hrhsH_iiv j).mono_set hsub).continuousOn_mul
          (contDiff_exp_entry F k j).continuous.continuousOn
      have hi2 : IntervalIntegrable (fun y ↦ (F * exp (y • F)) k j * H j y) volume a x := by
        have hcF : Continuous (fun y : ℝ ↦ (F * exp (y • F)) k j) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          exact (continuous_const.mul (contDiff_exp_entry F 0 j).continuous).add
            (continuous_const.mul (contDiff_exp_entry F 1 j).continuous)
        exact ContinuousOn.intervalIntegrable (hcF.continuousOn.mul ((hH_cont j).mono hsub_Icc))
      have hadd := intervalIntegral.integral_add hi2 hi1
      linarith
    have hi_sum : ∀ j : Fin 2, IntervalIntegrable
        (fun y ↦ (F * exp (y • F)) k j * H j y + exp (y • F) k j * rhsH j y) volume a x :=
      fun j ↦ by
      have hcF : Continuous (fun y : ℝ ↦ (F * exp (y • F)) k j) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        exact (continuous_const.mul (contDiff_exp_entry F 0 j).continuous).add
          (continuous_const.mul (contDiff_exp_entry F 1 j).continuous)
      have hi2 : IntervalIntegrable (fun y ↦ (F * exp (y • F)) k j * H j y) volume a x :=
        ContinuousOn.intervalIntegrable (hcF.continuousOn.mul ((hH_cont j).mono hsub_Icc))
      have hi1 : IntervalIntegrable (fun y ↦ exp (y • F) k j * rhsH j y) volume a x :=
        ((hrhsH_iiv j).mono_set hsub).continuousOn_mul
          (contDiff_exp_entry F k j).continuous.continuousOn
      exact hi2.add hi1
    have hpoint : ∀ y : ℝ,
        ((F * exp (y • F)) k 0 * H 0 y + exp (y • F) k 0 * rhsH 0 y) +
        ((F * exp (y • F)) k 1 * H 1 y + exp (y • F) k 1 * rhsH 1 y) = dY k y := fun y ↦ by
      have hF : (F * exp (y • F)) k 0 * H 0 y + (F * exp (y • F)) k 1 * H 1 y =
          F k 0 * Y 0 y + F k 1 * Y 1 y := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Y]; ring
      have hG : exp (y • F) k 0 * rhsH 0 y + exp (y • F) k 1 * rhsH 1 y = g k y := by
        have hinv : exp (y • F) * exp ((-y) • F) = 1 := by
          rw [neg_smul]; exact Matrix.exp_mul_exp_neg (y • F)
        have hvec := congrFun (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
          M *ᵥ fun m ↦ g m y) hinv) k
        simp only [Matrix.one_mulVec] at hvec
        rw [← hvec]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, rhsH]; ring
      dsimp only [dY]; linarith
    have hdiff : Y k x - Y k a = ∫ y in a..x, dY k y := by
      calc Y k x - Y k a
          = (exp (x • F) k 0 * H 0 x - exp (a • F) k 0 * H 0 a) +
              (exp (x • F) k 1 * H 1 x - exp (a • F) k 1 * H 1 a) := by dsimp only [Y]; ring
        _ = (∫ y in a..x, ((F * exp (y • F)) k 0 * H 0 y + exp (y • F) k 0 * rhsH 0 y)) +
              ∫ y in a..x, ((F * exp (y • F)) k 1 * H 1 y + exp (y • F) k 1 * rhsH 1 y) := by
            rw [hterm 0, hterm 1]
        _ = ∫ y in a..x, dY k y := by
            rw [← intervalIntegral.integral_add (hi_sum 0) (hi_sum 1)]
            exact intervalIntegral.integral_congr fun y _ ↦ hpoint y
    linarith [hY_left k]
  have mk_w : ∀ k : Fin 2, ∃ w : ZoneH1Real i,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Set.Ioo a b)] Y k ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Set.Ioo a b)] dY k ∧
      (TauCeti.W1p.intervalTraceL hab w).1 = α k := fun k ↦ by
    have hweakL : TauCeti.HasWeakLineDerivOn volume (zoneOpen i) (Y k) (dY k) 1 := by
      have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := zoneOpen i) (v := 1)
        (α k)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hdY_int k))
      refine (h0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add (dY k)))
      change ∀ᵐ y ∂volume.restrict (Set.Ioo a b),
        α k + (∫ s in a..y, dY k s) = Y k y
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ (hY_ftc k (Ioo_subset_Icc_self hy)).symm
    have hweakF : TauCeti.HasWeakFDerivOn volume (zoneOpen i) (Y k)
        (fun x ↦ InnerProductSpace.toDual ℝ ℝ (dY k x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro d
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hweakL.smul_direction d
    have hYm : MemLp (Y k) 2 (volume.restrict (Set.Ioo a b)) :=
      (memLp_two_iff_integrable_sq_norm
        (((hY_cont k).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
        ((((hY_cont k).norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    have hdYm' : MemLp (fun x ↦ InnerProductSpace.toDual ℝ ℝ (dY k x)) 2
        (volume.restrict (Set.Ioo a b)) :=
      (hdY_memLp k).of_le
        ((InnerProductSpace.toDual ℝ ℝ).continuous.comp_aestronglyMeasurable
          (hdY_memLp k).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ (LinearIsometryEquiv.norm_map _ _).le)
    obtain ⟨w, hwv, hwg⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hYm hdYm' hweakF
    let W : C(Set.Icc a b, ℝ) := ⟨fun s ↦ Y k s.1, (hY_cont k).domRestrict⟩
    have hW : TauCeti.W1p.intervalRepresentativeL hab w = W := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab w W).2
      filter_upwards [hwv, ae_restrict_mem measurableSet_Ioo] with s hs hsm
      rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self hsm)]; exact hs
    refine ⟨w, hwv, ?_, ?_⟩
    · filter_upwards [hwg] with x hx
      rw [hx, (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply]
    · rw [TauCeti.W1p.intervalTraceL_apply, hW]; exact hY_left k
  obtain ⟨wc, hwc_v, hwc_g, hwc_tr⟩ := mk_w 0
  obtain ⟨wq, hwq_v, hwq_g, hwq_tr⟩ := mk_w 1
  refine ⟨wc, wq, hwc_tr, hwq_tr, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [hwc_g,
      Lp.coeFn_add ((F 0 0) • TauCeti.W1p.value wc + (F 0 1) • TauCeti.W1p.value wq) (g 0),
      Lp.coeFn_add ((F 0 0) • TauCeti.W1p.value wc) ((F 0 1) • TauCeti.W1p.value wq),
      Lp.coeFn_smul (F 0 0) (TauCeti.W1p.value wc),
      Lp.coeFn_smul (F 0 1) (TauCeti.W1p.value wq), hwc_v, hwq_v]
      with x p1 p2 p3 p4 p5 pvc pvq
    rw [p1, p2, Pi.add_apply, p3, Pi.add_apply, p4, p5, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, pvc, pvq]
  · apply Lp.ext
    filter_upwards [hwq_g,
      Lp.coeFn_add ((F 1 0) • TauCeti.W1p.value wc + (F 1 1) • TauCeti.W1p.value wq) (g 1),
      Lp.coeFn_add ((F 1 0) • TauCeti.W1p.value wc) ((F 1 1) • TauCeti.W1p.value wq),
      Lp.coeFn_smul (F 1 0) (TauCeti.W1p.value wc),
      Lp.coeFn_smul (F 1 1) (TauCeti.W1p.value wq), hwc_v, hwq_v]
      with x p1 p2 p3 p4 p5 pvc pvq
    rw [p1, p2, Pi.add_apply, p3, Pi.add_apply, p4, p5, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, pvc, pvq]

private noncomputable def boundaryResidual (v : Fin 4 → ℝ)
    (wc wq : ∀ i : Fin 4, ZoneH1Real i) : Fin 4 → Fin 2 → ℝ := fun i k ↦
  let trC := fun j ↦ TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wc j)
  let trQ := fun j ↦ TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wq j)
  match k with
  | 0 =>
    match i with
    | 0 => (trC 0).2 - (trC 1).1
    | 1 => (trC 2).2 - (trC 3).1
    | 2 => v 0 * (trC 0).1 - v 3 * (trC 3).2
    | 3 => v 2 * (trC 2).1 - v 1 * (trC 1).2
  | 1 => (trQ i).2 - (trQ (i + 1)).1

private lemma boundaryResidual_add (v : Fin 4 → ℝ)
    (wc₁ wc₂ wq₁ wq₂ : ∀ i : Fin 4, ZoneH1Real i) :
    boundaryResidual v (wc₁ + wc₂) (wq₁ + wq₂) =
      boundaryResidual v wc₁ wq₁ + boundaryResidual v wc₂ wq₂ := by
  ext i k; fin_cases k <;> fin_cases i <;>
    simp only [boundaryResidual, Pi.add_apply, map_add, Prod.fst_add, Prod.snd_add] <;> ring

private lemma boundaryResidual_smul (v : Fin 4 → ℝ) (r : ℝ)
    (wc wq : ∀ i : Fin 4, ZoneH1Real i) :
    boundaryResidual v (r • wc) (r • wq) = r • boundaryResidual v wc wq := by
  ext i k; fin_cases k <;> fin_cases i <;>
    simp only [boundaryResidual, Pi.smul_apply, map_smul, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring

private lemma glue_mem_tmbDomainReal_of_boundaryResidual_eq_zero {v : Fin 4 → ℝ}
    {wc wq : ∀ i : Fin 4, ZoneH1Real i} (hb : boundaryResidual v wc wq = 0) :
    WithLp.toLp 2
      (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i)),
       glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i))) ∈ tmbDomainReal v := by
  let c := glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i))
  let q := glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i))
  have hc : c ∈ piecewiseH1SubmoduleReal := glueZoneLp_mem_piecewiseH1SubmoduleReal wc
  have hq : q ∈ piecewiseH1SubmoduleReal := glueZoneLp_mem_piecewiseH1SubmoduleReal wq
  have htrL_c : ∀ j, traceLeftReal ⟨c, hc⟩ j =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wc j)).1 := fun j ↦ by
    rw [traceLeftReal_def, zonePieceReal_glueZoneLp]
  have htrR_c : ∀ j, traceRightReal ⟨c, hc⟩ j =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wc j)).2 := fun j ↦ by
    rw [traceRightReal_def, zonePieceReal_glueZoneLp]
  have htrL_q : ∀ j, traceLeftReal ⟨q, hq⟩ j =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wq j)).1 := fun j ↦ by
    rw [traceLeftReal_def, zonePieceReal_glueZoneLp]
  have htrR_q : ∀ j, traceRightReal ⟨q, hq⟩ j =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight j) (wq j)).2 := fun j ↦ by
    rw [traceRightReal_def, zonePieceReal_glueZoneLp]
  refine ⟨hc, hq, ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · have h := congrFun (congrFun hb 0) 0
    simp only [boundaryResidual, Pi.zero_apply, sub_eq_zero] at h
    exact (htrR_c 0).trans (h.trans (htrL_c 1).symm)
  · have h := congrFun (congrFun hb 1) 0
    simp only [boundaryResidual, Pi.zero_apply, sub_eq_zero] at h
    exact (htrR_c 2).trans (h.trans (htrL_c 3).symm)
  · have h := congrFun (congrFun hb 2) 0
    simp only [boundaryResidual, Pi.zero_apply, sub_eq_zero] at h
    change v 0 * traceLeftReal ⟨c, hc⟩ 0 = v 3 * traceRightReal ⟨c, hc⟩ 3
    rw [htrL_c 0, htrR_c 3]; exact h
  · have h := congrFun (congrFun hb 3) 0
    simp only [boundaryResidual, Pi.zero_apply, sub_eq_zero] at h
    change v 2 * traceLeftReal ⟨c, hc⟩ 2 = v 1 * traceRightReal ⟨c, hc⟩ 1
    rw [htrL_c 2, htrR_c 1]; exact h
  · have h := congrFun (congrFun hb j) 1
    simp only [boundaryResidual, Pi.zero_apply, sub_eq_zero] at h
    exact (htrR_q j).trans (h.trans (htrL_q (j + 1)).symm)

private lemma smul_sub_tmbOperatorReal_eq_of_zone_ode {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i)
    {R P s : ℝ} {wc wq : ∀ i : Fin 4, ZoneH1Real i} {φ : TMBRealSpace}
    (hdom : WithLp.toLp 2
      (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i)),
       glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i))) ∈ tmbDomainReal v)
    (hgc : ∀ i : Fin 4, TauCeti.W1p.gradient (wc i) =
      (resolventZoneMatrix v R P s i 0 0) • TauCeti.W1p.value (wc i) +
      (resolventZoneMatrix v R P s i 0 1) • TauCeti.W1p.value (wq i) +
      (v i)⁻¹ • zoneRestrictLp ℝ i φ.fst)
    (hgq : ∀ i : Fin 4, TauCeti.W1p.gradient (wq i) =
      (resolventZoneMatrix v R P s i 1 0) • TauCeti.W1p.value (wc i) +
      (resolventZoneMatrix v R P s i 1 1) • TauCeti.W1p.value (wq i) -
      zoneRestrictLp ℝ i φ.snd) :
    let u : (tmbOperatorReal v R P).domain := ⟨_, hdom⟩
    s • (u : TMBRealSpace) - tmbOperatorReal v R P u = φ := by
  intro u
  have hpc : ∀ i, zonePieceReal (cPieceReal u) i = wc i := fun i ↦ zonePieceReal_glueZoneLp wc i
  have hpq : ∀ i, zonePieceReal (qPieceReal u) i = wq i := fun i ↦ zonePieceReal_glueZoneLp wq i
  have hext_lp : ∀ f₁ f₂ : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)),
      (∀ i : Fin 4, zoneRestrictLp ℝ i f₁ = zoneRestrictLp ℝ i f₂) → f₁ = f₂ := fun f₁ f₂ h ↦ by
    rw [← glueZoneLp_zoneRestrictLp ℝ f₁, ← glueZoneLp_zoneRestrictLp ℝ f₂]
    exact congrArg (glueZoneLp ℝ) (funext h)
  have hfst : (s • (u : TMBRealSpace) - tmbOperatorReal v R P u).fst = φ.fst := by
    refine hext_lp _ _ fun i ↦ ?_
    rw [WithLp.sub_fst, WithLp.smul_fst, tmbOperatorReal_apply_fst]
    have hu_fst : zoneRestrictLp ℝ i (u : TMBRealSpace).fst = TauCeti.W1p.value (wc i) :=
      zoneRestrictLp_glueZoneLp ℝ _ i
    have hu_snd : zoneRestrictLp ℝ i (u : TMBRealSpace).snd = TauCeti.W1p.value (wq i) :=
      zoneRestrictLp_glueZoneLp ℝ _ i
    simp only [map_sub, map_add, map_smul, zoneRestrictLp_glueZoneLp, hpc i, hu_fst, hu_snd]
    rw [hgc i]
    have hv0 : v i ≠ 0 := (hv_pos i).ne'
    simp only [resolventZoneMatrix, Matrix.of_apply, smul_add, smul_smul]
    have h1 : (-v i) * -((s + R * P ^ 2) / v i) = s + R * P ^ 2 := by field_simp [hv0]
    have h2 : (-v i) * (R * P / v i) = -(R * P) := by field_simp [hv0]
    have h3 : (-v i) * (v i)⁻¹ = -1 := by field_simp [hv0]
    rw [h1, h2, h3]; module
  have hsnd : (s • (u : TMBRealSpace) - tmbOperatorReal v R P u).snd = φ.snd := by
    refine hext_lp _ _ fun i ↦ ?_
    rw [WithLp.sub_snd, WithLp.smul_snd, tmbOperatorReal_apply_snd]
    have hu_fst : zoneRestrictLp ℝ i (u : TMBRealSpace).fst = TauCeti.W1p.value (wc i) :=
      zoneRestrictLp_glueZoneLp ℝ _ i
    have hu_snd : zoneRestrictLp ℝ i (u : TMBRealSpace).snd = TauCeti.W1p.value (wq i) :=
      zoneRestrictLp_glueZoneLp ℝ _ i
    simp only [map_sub, map_add, map_smul, zoneRestrictLp_glueZoneLp, hpq i, hu_fst, hu_snd]
    rw [hgq i]
    simp only [resolventZoneMatrix, Matrix.of_apply]; module
  exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)

/-- For every `s > 0`, the shifted operator `s • I - tmbOperatorReal v R P` maps `tmbDomainReal v`
onto `TMBRealSpace`. -/
theorem smul_sub_tmbOperatorReal_surjective {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {s : ℝ} (hs : 0 < s) :
    Function.Surjective fun u : (tmbOperatorReal v R P).domain ↦
      s • (u : TMBRealSpace) - tmbOperatorReal v R P u := by
  intro φ
  let F := resolventZoneMatrix v R P s
  have hhom_ex : ∀ (i : Fin 4) (αi : Fin 2 → ℝ), ∃ wc wq : ZoneH1Real i,
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) wc).1 = αi 0 ∧
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) wq).1 = αi 1 ∧
      TauCeti.W1p.gradient wc =
        (F i 0 0) • TauCeti.W1p.value wc + (F i 0 1) • TauCeti.W1p.value wq ∧
      TauCeti.W1p.gradient wq =
        (F i 1 0) • TauCeti.W1p.value wc + (F i 1 1) • TauCeti.W1p.value wq := fun i αi ↦ by
    obtain ⟨wc, wq, h1, h2, h3, h4⟩ := exists_zone_ode_solution i (F i) (fun _ ↦ 0) αi
    exact ⟨wc, wq, h1, h2, by simpa using h3, by simpa using h4⟩
  -- Uniqueness of homogeneous zone solutions makes `α ↦ (wc, wq)` linear via basis expansion.
  let eBasis : Fin 2 → Fin 2 → ℝ := fun m k ↦ if k = m then 1 else 0
  choose wcB wqB htrCB htrQB hgcB hgqB using fun i (m : Fin 2) ↦ hhom_ex i (eBasis m)
  let wcH : (Fin 4 → Fin 2 → ℝ) → ∀ i : Fin 4, ZoneH1Real i :=
    fun α i ↦ (α i 0) • wcB i 0 + (α i 1) • wcB i 1
  let wqH : (Fin 4 → Fin 2 → ℝ) → ∀ i : Fin 4, ZoneH1Real i :=
    fun α i ↦ (α i 0) • wqB i 0 + (α i 1) • wqB i 1
  have htrCH : ∀ α i,
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (wcH α i)).1 = α i 0 := fun α i ↦ by
    dsimp only [wcH]
    rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      htrCB i 0, htrCB i 1]
    simp [eBasis]
  have htrQH : ∀ α i,
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (wqH α i)).1 = α i 1 := fun α i ↦ by
    dsimp only [wqH]
    rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      htrQB i 0, htrQB i 1]
    simp [eBasis]
  have hw1p_grad_lin : ∀ {j : Fin 4} (a₀ a₁ : ℝ) (w₀ w₁ : ZoneH1Real j),
      TauCeti.W1p.gradient (a₀ • w₀ + a₁ • w₁) =
        a₀ • TauCeti.W1p.gradient w₀ + a₁ • TauCeti.W1p.gradient w₁ := fun a₀ a₁ w₀ w₁ ↦ by
    rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]
  have hw1p_val_lin : ∀ {j : Fin 4} (a₀ a₁ : ℝ) (w₀ w₁ : ZoneH1Real j),
      TauCeti.W1p.value (a₀ • w₀ + a₁ • w₁) =
        a₀ • TauCeti.W1p.value w₀ + a₁ • TauCeti.W1p.value w₁ := fun a₀ a₁ w₀ w₁ ↦ by
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hgcH : ∀ α i, TauCeti.W1p.gradient (wcH α i) =
      (F i 0 0) • TauCeti.W1p.value (wcH α i) + (F i 0 1) • TauCeti.W1p.value (wqH α i) :=
    fun α i ↦ by
      dsimp only [wcH, wqH]
      rw [hw1p_grad_lin, hw1p_val_lin, hw1p_val_lin, hgcB i 0, hgcB i 1]; module
  have hgqH : ∀ α i, TauCeti.W1p.gradient (wqH α i) =
      (F i 1 0) • TauCeti.W1p.value (wcH α i) + (F i 1 1) • TauCeti.W1p.value (wqH α i) :=
    fun α i ↦ by
      dsimp only [wcH, wqH]
      rw [hw1p_grad_lin, hw1p_val_lin, hw1p_val_lin, hgqB i 0, hgqB i 1]; module
  let L : Module.End ℝ (Fin 4 → Fin 2 → ℝ) :=
    { toFun := fun α ↦ boundaryResidual v (wcH α) (wqH α)
      map_add' := fun α β ↦ by
        have h1 : wcH (α + β) = wcH α + wcH β := by ext1 j; simp [wcH]; module
        have h2 : wqH (α + β) = wqH α + wqH β := by ext1 j; simp [wqH]; module
        rw [h1, h2, boundaryResidual_add]
      map_smul' := fun r α ↦ by
        have h1 : wcH (r • α) = r • wcH α := by ext1 j; simp [wcH]; module
        have h2 : wqH (r • α) = r • wqH α := by ext1 j; simp [wqH]; module
        rw [RingHom.id_apply, h1, h2, boundaryResidual_smul] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hdom0 := glue_mem_tmbDomainReal_of_boundaryResidual_eq_zero hα
    have heq0 := smul_sub_tmbOperatorReal_eq_of_zone_ode hv_pos (R := R) (P := P) (s := s)
      (φ := 0) hdom0 (fun i ↦ by rw [hgcH α i]; simp [F]) (fun i ↦ by rw [hgqH α i]; simp [F])
    have hzero : (⟨_, hdom0⟩ : (tmbOperatorReal v R P).domain) = 0 :=
      (isDissipative_tmbOperatorReal hv_pos hR hv).smul_sub_injective hs (heq0.trans (by simp))
    have hc_val0 : glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (wcH α j)) = 0 :=
      congrArg (fun u : TMBRealSpace ↦ u.fst) (congrArg Subtype.val hzero)
    have hq_val0 : glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (wqH α j)) = 0 :=
      congrArg (fun u : TMBRealSpace ↦ u.snd) (congrArg Subtype.val hzero)
    ext i k; fin_cases k
    · have hw0 : wcH α i = 0 := TauCeti.W1p.ext_value <| by
        have h0 := congrArg (zoneRestrictLp ℝ i) hc_val0
        rw [zoneRestrictLp_glueZoneLp, map_zero] at h0
        have hz : TauCeti.W1p.value (0 : ZoneH1Real i) = 0 :=
          (TauCeti.W1p.valueL_apply (0 : ZoneH1Real i)).symm.trans (map_zero _)
        exact h0.trans hz.symm
      change α i 0 = 0
      rw [← htrCH α i, hw0, map_zero, Prod.fst_zero]
    · have hw0 : wqH α i = 0 := TauCeti.W1p.ext_value <| by
        have h0 := congrArg (zoneRestrictLp ℝ i) hq_val0
        rw [zoneRestrictLp_glueZoneLp, map_zero] at h0
        have hz : TauCeti.W1p.value (0 : ZoneH1Real i) = 0 :=
          (TauCeti.W1p.valueL_apply (0 : ZoneH1Real i)).symm.trans (map_zero _)
        exact h0.trans hz.symm
      change α i 1 = 0
      rw [← htrQH α i, hw0, map_zero, Prod.fst_zero]
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let gP : ∀ i : Fin 4, Fin 2 → Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
    fun i k ↦ match k with
      | 0 => (v i)⁻¹ • zoneRestrictLp ℝ i φ.fst
      | 1 => -zoneRestrictLp ℝ i φ.snd
  choose wcP wqP _ _ hgcP hgqP using fun i ↦ exists_zone_ode_solution i (F i) (gP i) 0
  obtain ⟨α, hα⟩ := hL_surj (-boundaryResidual v wcP wqP)
  let wc : ∀ i : Fin 4, ZoneH1Real i := wcH α + wcP
  let wq : ∀ i : Fin 4, ZoneH1Real i := wqH α + wqP
  have hb_zero : boundaryResidual v wc wq = 0 := by
    change boundaryResidual v (wcH α + wcP) (wqH α + wqP) = 0
    rw [boundaryResidual_add]
    change L α + boundaryResidual v wcP wqP = 0
    rw [hα, neg_add_cancel]
  have hdom := glue_mem_tmbDomainReal_of_boundaryResidual_eq_zero hb_zero
  refine ⟨⟨_, hdom⟩, smul_sub_tmbOperatorReal_eq_of_zone_ode hv_pos hdom (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · change TauCeti.W1p.gradient (wcH α i + wcP i) = _
    have hga := hw1p_grad_lin 1 1 (wcH α i) (wcP i)
    have hva_c := hw1p_val_lin 1 1 (wcH α i) (wcP i)
    have hva_q := hw1p_val_lin 1 1 (wqH α i) (wqP i)
    simp only [one_smul] at hga hva_c hva_q
    change _ = (F i 0 0) • TauCeti.W1p.value (wcH α i + wcP i) +
      (F i 0 1) • TauCeti.W1p.value (wqH α i + wqP i) + _
    rw [hga, hva_c, hva_q, hgcH α i, hgcP i]
    dsimp only [gP]; module
  · change TauCeti.W1p.gradient (wqH α i + wqP i) = _
    have hga := hw1p_grad_lin 1 1 (wqH α i) (wqP i)
    have hva_c := hw1p_val_lin 1 1 (wcH α i) (wcP i)
    have hva_q := hw1p_val_lin 1 1 (wqH α i) (wqP i)
    simp only [one_smul] at hga hva_c hva_q
    change _ = (F i 1 0) • TauCeti.W1p.value (wcH α i + wcP i) +
      (F i 1 1) • TauCeti.W1p.value (wqH α i + wqP i) - _
    rw [hga, hva_c, hva_q, hgqH α i, hgqP i]
    dsimp only [gP]; module

/-- Under positive velocities, `R > 0`, and non-strict dissipative port inequalities,
`tmbOperatorReal v R P` is maximally dissipative (`IsMDissipative`). -/
theorem isMDissipative_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v) :
    TauCeti.Semigroups.IsMDissipative (tmbOperatorReal v R P) :=
  (isDissipative_tmbOperatorReal hv_pos hR hv).isMDissipative one_pos
    (smul_sub_tmbOperatorReal_surjective hv_pos hR hv one_pos)

/-- Every `s > 0` belongs to the resolvent set of `tmbOperatorReal v R P`. -/
theorem mem_resolventSet_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {s : ℝ} (hs : 0 < s) :
    s ∈ LinearPMap.resolventSet (tmbOperatorReal v R P) :=
  (isMDissipative_tmbOperatorReal hv_pos hR hv).mem_resolventSet hs

/-- Contraction resolvent bound `‖(s • I - A)⁻¹‖ ≤ s⁻¹` for every `s > 0`. -/
theorem norm_resolvent_tmbOperatorReal_le {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {s : ℝ} (hs : 0 < s) :
    ‖LinearPMap.resolvent (tmbOperatorReal v R P) s‖ ≤ s⁻¹ :=
  (isMDissipative_tmbOperatorReal hv_pos hR hv).norm_resolvent_le hs

/-! ### 2. Graph-to-Zone `H¹` Projections and Resolvent Compactness -/

private lemma isCompactOperator_zoneH1_valueL (i : Fin 4) :
    IsCompactOperator (TauCeti.W1p.valueL :
      ZoneH1Real i →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))) := by
  have hab := zoneLeft_lt_zoneRight i
  let lift : (ℝ × ℝ) →L[ℝ] ZoneH1Real i :=
    TauCeti.W1p.intervalLiftL (zoneLeft i) (zoneRight i)
  let tr : ZoneH1Real i →L[ℝ] ℝ × ℝ := TauCeti.W1p.intervalTraceL hab
  let subMap : ZoneH1Real i →L[ℝ] ZoneH1Real i :=
    ContinuousLinearMap.id ℝ (ZoneH1Real i) - lift.comp tr
  have hmem0 : ∀ w : ZoneH1Real i, subMap w ∈ TauCeti.W1p0 volume (zoneOpen i) 2 := fun w ↦
    (TauCeti.W1p.intervalTraceL_eq_iff_sub_intervalLiftL_mem
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hab w (tr w)).mp rfl
  let proj0 : ZoneH1Real i →L[ℝ] TauCeti.W1p0 volume (zoneOpen i) 2 :=
    subMap.codRestrict (TauCeti.W1p0 volume (zoneOpen i) 2) hmem0
  have hdecomp : (TauCeti.W1p.valueL : ZoneH1Real i →L[ℝ] _) =
      TauCeti.W1p0.valueL.comp proj0 + (TauCeti.W1p.valueL.comp lift).comp tr := by
    ext1 w
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, TauCeti.W1p0.valueL_apply]
    have hcoe : ((proj0 w : TauCeti.W1p0 volume (zoneOpen i) 2) : ZoneH1Real i) =
        w - lift (tr w) := rfl
    rw [hcoe, ← TauCeti.W1p.valueL_apply (w - lift (tr w)), map_sub, sub_add_cancel]
  have hcpt0 : IsCompactOperator (TauCeti.W1p0.valueL.comp proj0) :=
    (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := zoneOpen i) (p := 2)
      (by norm_num) (Metric.isBounded_Ioo _ _)).comp_clm proj0
  have hcpt1 : IsCompactOperator ((TauCeti.W1p.valueL.comp lift).comp tr) :=
    ((isCompactOperator_id (E := ℝ × ℝ)).clm_comp (TauCeti.W1p.valueL.comp lift)).comp_clm tr
  rw [hdecomp]
  exact hcpt0.add hcpt1

/-- Continuous linear recovery of the `H¹(I_i)` liquid-phase piece from the operator graph
`(u, A u)` of `tmbOperatorReal v R P`. -/
noncomputable def cZoneGraphCLM (v : Fin 4 → ℝ) (hv_pos : ∀ i, 0 < v i) (R P : ℝ) (i : Fin 4) :
    (tmbOperatorReal v R P).graph →L[ℝ] ZoneH1Real i :=
  let hdom : ∀ g : (tmbOperatorReal v R P).graph, g.1.1 ∈ tmbDomainReal v := fun g ↦ by
    obtain ⟨u, hu, _⟩ := (tmbOperatorReal v R P).mem_graph_iff.mp g.2
    rw [← tmbOperatorReal_domain v R P, ← hu]; exact u.2
  let valCLM : (tmbOperatorReal v R P).graph →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
    (zoneRestrictLp ℝ i).comp ((WithLp.fstL 2 ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
        (tmbOperatorReal v R P).graph.subtypeL))
  let gradCLM : (tmbOperatorReal v R P).graph →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
    ((-v i)⁻¹) • (zoneRestrictLp ℝ i).comp
      (((WithLp.fstL 2 ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)) +
        (R * P ^ 2) • ((WithLp.fstL 2 ℝ _ _).comp
          ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)) -
        (R * P) • ((WithLp.sndL 2 ℝ _ _).comp
          ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)))
  LinearMap.mkContinuous
    { toFun := fun g ↦ zonePieceReal ⟨g.1.1.fst, (hdom g).1⟩ i
      map_add' := fun g₁ g₂ ↦ by
        have h : (⟨(g₁ + g₂).1.1.fst, (hdom (g₁ + g₂)).1⟩ : piecewiseH1SubmoduleReal) =
            ⟨g₁.1.1.fst, (hdom g₁).1⟩ + ⟨g₂.1.1.fst, (hdom g₂).1⟩ :=
          Subtype.ext (WithLp.add_fst _ _)
        rw [h, zonePieceReal_add]
      map_smul' := fun r g ↦ by
        have h : (⟨(r • g).1.1.fst, (hdom (r • g)).1⟩ : piecewiseH1SubmoduleReal) =
            r • ⟨g.1.1.fst, (hdom g).1⟩ :=
          Subtype.ext (WithLp.smul_fst _ _)
        rw [h, zonePieceReal_smul]; rfl }
    (‖valCLM‖ + ‖gradCLM‖)
    fun g ↦ by
      obtain ⟨u, hu1, hu2⟩ := (tmbOperatorReal v R P).mem_graph_iff.mp g.2
      let uR : tmbDomainReal v := ⟨u.1, by rw [← tmbOperatorReal_domain v R P]; exact u.2⟩
      have hsub : (⟨g.1.1.fst, (hdom g).1⟩ : piecewiseH1SubmoduleReal) = cPieceReal uR :=
        Subtype.ext (congrArg WithLp.fst hu1.symm)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsub]
      have hv_eq : TauCeti.W1p.value (zonePieceReal (cPieceReal uR) i) = valCLM g := by
        rw [value_zonePieceReal, cPieceReal_coe]
        change zoneRestrictLp ℝ i (u : TMBRealSpace).fst = zoneRestrictLp ℝ i g.1.1.fst
        rw [hu1]
      have hg_eq : TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) = gradCLM g := by
        have hfst := congrArg (zoneRestrictLp ℝ i) (tmbOperatorReal_apply_fst v R P u)
        simp only [map_add, map_sub, map_smul, zoneRestrictLp_glueZoneLp] at hfst
        have hv0 : -v i ≠ 0 := neg_ne_zero.mpr (hv_pos i).ne'
        have hsum_in : zoneRestrictLp ℝ i (tmbOperatorReal v R P u).fst +
            (R * P ^ 2) • zoneRestrictLp ℝ i (u : TMBRealSpace).fst -
            (R * P) • zoneRestrictLp ℝ i (u : TMBRealSpace).snd =
            (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) := by
          change _ = (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i)
          rw [hfst]; module
        have hgrad : TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) =
            (-v i)⁻¹ • (zoneRestrictLp ℝ i (tmbOperatorReal v R P u).fst +
              (R * P ^ 2) • zoneRestrictLp ℝ i (u : TMBRealSpace).fst -
              (R * P) • zoneRestrictLp ℝ i (u : TMBRealSpace).snd) := by
          rw [hsum_in, inv_smul_smul₀ hv0]
        rw [hgrad]
        change (-v i)⁻¹ • (zoneRestrictLp ℝ i (tmbOperatorReal v R P u).fst +
            (R * P ^ 2) • zoneRestrictLp ℝ i (u : TMBRealSpace).fst -
            (R * P) • zoneRestrictLp ℝ i (u : TMBRealSpace).snd) =
          (-v i)⁻¹ • zoneRestrictLp ℝ i
            (g.1.2.fst + (R * P ^ 2) • g.1.1.fst - (R * P) • g.1.1.snd)
        rw [← hu1, ← hu2, map_sub, map_add, map_smul, map_smul]
      calc ‖zonePieceReal (cPieceReal uR) i‖
          ≤ ‖TauCeti.W1p.value (zonePieceReal (cPieceReal uR) i)‖ +
              ‖TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i)‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖valCLM g‖ + ‖gradCLM g‖ := by rw [hv_eq, hg_eq]
        _ ≤ ‖valCLM‖ * ‖g‖ + ‖gradCLM‖ * ‖g‖ :=
            add_le_add (valCLM.le_opNorm g) (gradCLM.le_opNorm g)
        _ = (‖valCLM‖ + ‖gradCLM‖) * ‖g‖ := by ring

@[simp]
theorem cZoneGraphCLM_apply {v : Fin 4 → ℝ} (hv_pos : ∀ i, 0 < v i) (R P : ℝ) (i : Fin 4)
    (u : (tmbOperatorReal v R P).domain) :
    cZoneGraphCLM v hv_pos R P i ⟨((u : TMBRealSpace), tmbOperatorReal v R P u),
      (tmbOperatorReal v R P).mem_graph u⟩ = zonePieceReal (cPieceReal u) i := rfl

/-- Continuous linear recovery of the `H¹(I_i)` solid-phase piece from the operator graph
`(u, A u)` of `tmbOperatorReal v R P`. -/
noncomputable def qZoneGraphCLM (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4) :
    (tmbOperatorReal v R P).graph →L[ℝ] ZoneH1Real i :=
  let hdom : ∀ g : (tmbOperatorReal v R P).graph, g.1.1 ∈ tmbDomainReal v := fun g ↦ by
    obtain ⟨u, hu, _⟩ := (tmbOperatorReal v R P).mem_graph_iff.mp g.2
    rw [← tmbOperatorReal_domain v R P, ← hu]; exact u.2
  let valCLM : (tmbOperatorReal v R P).graph →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
    (zoneRestrictLp ℝ i).comp ((WithLp.sndL 2 ℝ _ _).comp
      ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
        (tmbOperatorReal v R P).graph.subtypeL))
  let gradCLM : (tmbOperatorReal v R P).graph →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
    (zoneRestrictLp ℝ i).comp
      (((WithLp.sndL 2 ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)) -
        (R * P) • ((WithLp.fstL 2 ℝ _ _).comp
          ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)) +
        R • ((WithLp.sndL 2 ℝ _ _).comp
          ((ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
            (tmbOperatorReal v R P).graph.subtypeL)))
  LinearMap.mkContinuous
    { toFun := fun g ↦ zonePieceReal ⟨g.1.1.snd, (hdom g).2.1⟩ i
      map_add' := fun g₁ g₂ ↦ by
        have h : (⟨(g₁ + g₂).1.1.snd, (hdom (g₁ + g₂)).2.1⟩ : piecewiseH1SubmoduleReal) =
            ⟨g₁.1.1.snd, (hdom g₁).2.1⟩ + ⟨g₂.1.1.snd, (hdom g₂).2.1⟩ :=
          Subtype.ext (WithLp.add_snd _ _)
        rw [h, zonePieceReal_add]
      map_smul' := fun r g ↦ by
        have h : (⟨(r • g).1.1.snd, (hdom (r • g)).2.1⟩ : piecewiseH1SubmoduleReal) =
            r • ⟨g.1.1.snd, (hdom g).2.1⟩ :=
          Subtype.ext (WithLp.smul_snd _ _)
        rw [h, zonePieceReal_smul]; rfl }
    (‖valCLM‖ + ‖gradCLM‖)
    fun g ↦ by
      obtain ⟨u, hu1, hu2⟩ := (tmbOperatorReal v R P).mem_graph_iff.mp g.2
      let uR : tmbDomainReal v := ⟨u.1, by rw [← tmbOperatorReal_domain v R P]; exact u.2⟩
      have hsub : (⟨g.1.1.snd, (hdom g).2.1⟩ : piecewiseH1SubmoduleReal) = qPieceReal uR :=
        Subtype.ext (congrArg WithLp.snd hu1.symm)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsub]
      have hv_eq : TauCeti.W1p.value (zonePieceReal (qPieceReal uR) i) = valCLM g := by
        rw [value_zonePieceReal, qPieceReal_coe]
        change zoneRestrictLp ℝ i (u : TMBRealSpace).snd = zoneRestrictLp ℝ i g.1.1.snd
        rw [hu1]
      have hg_eq : TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) = gradCLM g := by
        have hsnd := congrArg (zoneRestrictLp ℝ i) (tmbOperatorReal_apply_snd v R P u)
        simp only [map_add, map_sub, map_smul, zoneRestrictLp_glueZoneLp] at hsnd
        have hgrad : TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) =
            zoneRestrictLp ℝ i (tmbOperatorReal v R P u).snd -
              (R * P) • zoneRestrictLp ℝ i (u : TMBRealSpace).fst +
              R • zoneRestrictLp ℝ i (u : TMBRealSpace).snd := by
          change TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i) = _
          rw [hsnd]; module
        rw [hgrad]
        change zoneRestrictLp ℝ i (tmbOperatorReal v R P u).snd -
            (R * P) • zoneRestrictLp ℝ i (u : TMBRealSpace).fst +
            R • zoneRestrictLp ℝ i (u : TMBRealSpace).snd =
          zoneRestrictLp ℝ i (g.1.2.snd - (R * P) • g.1.1.fst + R • g.1.1.snd)
        rw [← hu1, ← hu2, map_add, map_sub, map_smul, map_smul]
      calc ‖zonePieceReal (qPieceReal uR) i‖
          ≤ ‖TauCeti.W1p.value (zonePieceReal (qPieceReal uR) i)‖ +
              ‖TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i)‖ :=
            TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
        _ = ‖valCLM g‖ + ‖gradCLM g‖ := by rw [hv_eq, hg_eq]
        _ ≤ ‖valCLM‖ * ‖g‖ + ‖gradCLM‖ * ‖g‖ :=
            add_le_add (valCLM.le_opNorm g) (gradCLM.le_opNorm g)
        _ = (‖valCLM‖ + ‖gradCLM‖) * ‖g‖ := by ring

@[simp]
theorem qZoneGraphCLM_apply (v : Fin 4 → ℝ) (R P : ℝ) (i : Fin 4)
    (u : (tmbOperatorReal v R P).domain) :
    qZoneGraphCLM v R P i ⟨((u : TMBRealSpace), tmbOperatorReal v R P u),
      (tmbOperatorReal v R P).mem_graph u⟩ = zonePieceReal (qPieceReal u) i := rfl

private lemma isCompactOperator_pi_fin4 {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Fin 4 → Type*} [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (f : ∀ i : Fin 4, E →L[ℝ] F i) (hf : ∀ i, IsCompactOperator (f i)) :
    IsCompactOperator (ContinuousLinearMap.pi f) := by
  have hs : ∀ i : Fin 4, IsCompactOperator
      (⇑(ContinuousLinearMap.single (R := ℝ) (φ := F) i) ∘ ⇑(f i)) :=
    fun i ↦ (hf i).clm_comp (ContinuousLinearMap.single (R := ℝ) (φ := F) i)
  have hsum : (ContinuousLinearMap.pi f : E → ∀ i, F i) =
      (⇑(ContinuousLinearMap.single (R := ℝ) (φ := F) 0) ∘ ⇑(f 0)) +
      (⇑(ContinuousLinearMap.single (R := ℝ) (φ := F) 1) ∘ ⇑(f 1)) +
      (⇑(ContinuousLinearMap.single (R := ℝ) (φ := F) 2) ∘ ⇑(f 2)) +
      (⇑(ContinuousLinearMap.single (R := ℝ) (φ := F) 3) ∘ ⇑(f 3)) := by
    ext x j; fin_cases j <;> simp
  rw [hsum]
  exact (((hs 0).add (hs 1)).add (hs 2)).add (hs 3)

private lemma isCompactOperator_toLp_prod {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E →L[ℝ] F} (h₁ : IsCompactOperator f₁) (h₂ : IsCompactOperator f₂) :
    IsCompactOperator (fun φ : E ↦ WithLp.toLp 2 (f₁ φ, f₂ φ)) := by
  let toL2 : (F × F) →L[ℝ] WithLp 2 (F × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap
  have h1 : IsCompactOperator (⇑(toL2.comp (ContinuousLinearMap.inl ℝ F F)) ∘ ⇑f₁) :=
    h₁.clm_comp (toL2.comp (ContinuousLinearMap.inl ℝ F F))
  have h2 : IsCompactOperator (⇑(toL2.comp (ContinuousLinearMap.inr ℝ F F)) ∘ ⇑f₂) :=
    h₂.clm_comp (toL2.comp (ContinuousLinearMap.inr ℝ F F))
  have heq : (fun φ : E ↦ WithLp.toLp 2 (f₁ φ, f₂ φ)) =
      (⇑(toL2.comp (ContinuousLinearMap.inl ℝ F F)) ∘ ⇑f₁) +
      (⇑(toL2.comp (ContinuousLinearMap.inr ℝ F F)) ∘ ⇑f₂) := by
    ext1 φ; apply WithLp.ofLp_injective 2; ext1 <;> simp [toL2]
  rw [heq]
  exact h1.add h2

/-- For every `s > 0`, the resolvent `LinearPMap.resolvent (tmbOperatorReal v R P) s` is a compact
linear operator on `TMBRealSpace`. -/
theorem isCompactOperator_resolvent_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (LinearPMap.resolvent (tmbOperatorReal v R P) s) := by
  have hmem := mem_resolventSet_tmbOperatorReal (P := P) hv_pos hR hv hs
  let Rs := LinearPMap.resolvent (tmbOperatorReal v R P) s
  let graphMap : TMBRealSpace →L[ℝ] (tmbOperatorReal v R P).graph :=
    (Rs.prod (s • Rs - ContinuousLinearMap.id ℝ TMBRealSpace)).codRestrict
      (tmbOperatorReal v R P).graph fun φ ↦ by
        rw [LinearPMap.mem_graph_iff]
        refine ⟨⟨Rs φ, LinearPMap.resolvent_mem_domain hmem φ⟩, rfl, ?_⟩
        simp only [ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
          ContinuousLinearMap.id_apply, Rs]
        exact LinearPMap.apply_resolvent hmem φ
  let cPi := ContinuousLinearMap.pi fun i : Fin 4 ↦
    TauCeti.W1p.valueL.comp ((cZoneGraphCLM v hv_pos R P i).comp graphMap)
  let qPi := ContinuousLinearMap.pi fun i : Fin 4 ↦
    TauCeti.W1p.valueL.comp ((qZoneGraphCLM v R P i).comp graphMap)
  have hcpt_fst : IsCompactOperator ((glueZoneLp ℝ).comp cPi) :=
    (isCompactOperator_pi_fin4 _ fun i ↦
      (isCompactOperator_zoneH1_valueL i).comp_clm _).clm_comp (glueZoneLp ℝ)
  have hcpt_snd : IsCompactOperator ((glueZoneLp ℝ).comp qPi) :=
    (isCompactOperator_pi_fin4 _ fun i ↦
      (isCompactOperator_zoneH1_valueL i).comp_clm _).clm_comp (glueZoneLp ℝ)
  have hRs_eq : (Rs : TMBRealSpace → TMBRealSpace) =
      fun φ ↦ WithLp.toLp 2 (((glueZoneLp ℝ).comp cPi) φ, ((glueZoneLp ℝ).comp qPi) φ) := by
    ext1 φ
    let u : (tmbOperatorReal v R P).domain := ⟨Rs φ, LinearPMap.resolvent_mem_domain hmem φ⟩
    have hgf : graphMap φ = ⟨((u : TMBRealSpace), tmbOperatorReal v R P u),
        (tmbOperatorReal v R P).mem_graph u⟩ := by
      apply Subtype.ext; ext1
      · rfl
      · simp only [graphMap, ContinuousLinearMap.coe_codRestrict_apply,
          ContinuousLinearMap.prod_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Rs]
        exact (LinearPMap.apply_resolvent hmem φ).symm
    have hcPi : cPi φ = fun i ↦ zoneRestrictLp ℝ i (Rs φ).fst := funext fun i ↦ by
      change TauCeti.W1p.valueL (cZoneGraphCLM v hv_pos R P i (graphMap φ)) = _
      rw [hgf, cZoneGraphCLM_apply, TauCeti.W1p.valueL_apply, value_zonePieceReal]; rfl
    have hqPi : qPi φ = fun i ↦ zoneRestrictLp ℝ i (Rs φ).snd := funext fun i ↦ by
      change TauCeti.W1p.valueL (qZoneGraphCLM v R P i (graphMap φ)) = _
      rw [hgf, qZoneGraphCLM_apply, TauCeti.W1p.valueL_apply, value_zonePieceReal]; rfl
    apply WithLp.ofLp_injective 2; ext1
    · change (Rs φ).fst = glueZoneLp ℝ (cPi φ)
      rw [hcPi, glueZoneLp_zoneRestrictLp]
    · change (Rs φ).snd = glueZoneLp ℝ (qPi φ)
      rw [hqPi, glueZoneLp_zoneRestrictLp]
  change IsCompactOperator (Rs : TMBRealSpace → TMBRealSpace)
  rw [hRs_eq]
  exact isCompactOperator_toLp_prod hcpt_fst hcpt_snd

end Papers.arxiv_2605_15973
