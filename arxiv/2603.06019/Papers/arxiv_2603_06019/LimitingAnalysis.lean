module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.CriticalPartition
public import Papers.arxiv_2603_06019.LpL1Continuity
public import Papers.arxiv_2603_06019.SubintervalSmoothness

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases

/-!
# Absence of Dirac Atoms, Energy Conservation, and `L^1` Maximizer Attainment

Formalization of `Lemma mu` (`\label{mu}`, lines 896–926) and `Lemma max1` (`\label{max1}`,
lines 931–950) of `arXiv:2603.06019`: every `p → 1+` limiting measure `\mu` has zero Dirac atoms
on `[0, 1]`, `y` and `z` are `C^1` on `[0, 1]` satisfying Hamiltonian conservation
`y'^2 + z'^2 + \xi y^2 + \eta z^2 = a^2 + b^2`, `\mu` equals `radonMeasureOfLp \check{q}` for a
piecewise `C^\infty` potential `\check{q} \in S_1[r]` attaining `\check{\mathbf{M}}(r)`, and
`LimitingMaximizer r` exists unconditionally for every `r > 0`.

## Main declarations

* `Papers.arxiv_2603_06019.no_atoms_of_isMeasureDiffEqSol_sum_sq_le_one`
* `Papers.arxiv_2603_06019.limitingEigenpair_no_atoms`
* `Papers.arxiv_2603_06019.limitingEigenpair_measure_lt_one_eq_zero`
* `Papers.arxiv_2603_06019.limitingEigenpair_measure_eq_zero_of_subset_lt_one`
* `Papers.arxiv_2603_06019.limitingEigenpair_energy_eq_const`
* `Papers.arxiv_2603_06019.exists_limitingMaximizer_of_limitingEigenpair`
* `Papers.arxiv_2603_06019.exists_limitingMaximizer`
* `Papers.arxiv_2603_06019.limitingMaximizerOf`
* `Papers.arxiv_2603_06019.exists_limitingMaximizer_one`
* `Papers.arxiv_2603_06019.limitingMaximizer_qCont_nonpos`

## Source correspondence

* `sum-max-v1.tex`: `Lemma cst` (`\label{cst}`, line 819),
  `Lemma mu` (`\label{mu}`, lines 896–926), and `Lemma max1` (`\label{max1}`, lines 931–950).

## Formalization notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2603_06019

public section

noncomputable section

/-! ### 1. Absence of Dirac Atoms (`Lemma max1`) and `C^1` Regularity of `(y, z)` -/

/-- **`Lemma max1` (interior atom exclusion)**: if `\mu \le 0` on `[0, 1]` and two MDE solutions
`y, z` for `\mu + \xi dt`, `\mu + \eta dt` satisfy `y(t)^2 + z(t)^2 \le 1` on `[0, 1]`, then
`\mu` cannot have a point mass at any interior point `x \in (0, 1)` where `y(x)^2 + z(x)^2 = 1`. -/
theorem no_atoms_of_isMeasureDiffEqSol_sum_sq_le_one
    {μ : RadonSignedMeasure (Icc (0 : ℝ) 1)} (hμ : μ ≤ 0) {ξ η a b : ℝ}
    {y z dy dz : ℝ → ℝ}
    (hy_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + ξ • ODE.lebesgueIcc 0 1) 0 y dy 0 a)
    (hz_mde : ODE.IsMeasureDiffEqSol 0 1 (μ + η • ODE.lebesgueIcc 0 1) 0 z dz 0 b)
    (hu_le : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 + z t ^ 2 ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (heq1 : y x ^ 2 + z x ^ 2 = 1) :
    μ {w : Icc (0 : ℝ) 1 | w.1 = x} = 0 := by
  by_contra! hne0
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + z t ^ 2
  have hle0 : μ {w : Icc (0 : ℝ) 1 | w.1 = x} ≤ 0 :=
    (RadonSignedMeasure.le_iff.mp hμ) _ (measurable_subtype_coe (measurableSet_singleton x))
  let r_i : ℝ := -μ {w : Icc (0 : ℝ) 1 | w.1 = x}
  have hr_i_pos : 0 < r_i := by
    have : μ {w : Icc (0 : ℝ) 1 | w.1 = x} < 0 := lt_of_le_of_ne hle0 hne0
    dsimp [r_i]; linarith
  have hleb_zero : (ODE.lebesgueIcc 0 1) {w : Icc (0 : ℝ) 1 | w.1 = x} = 0 := by
    change (ODE.lebesgueIcc 0 1) (Subtype.val ⁻¹' {x}) = 0
    rw [ODE.lebesgueIcc_def, ODE.radonSignedMeasureOfIntegrable_apply _
      (measurable_subtype_coe (measurableSet_singleton x))]
    have hnull : volume ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ''
        ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {x})) = 0 :=
      measure_mono_null (image_preimage_subset (Subtype.val : Icc (0 : ℝ) 1 → ℝ) {x})
        Real.volume_singleton
    rw [setIntegral_measure_zero (fun _ : ℝ ↦ (1 : ℝ)) hnull]
  have hy_R := ODE.hasDerivWithinAt_right_of_isMeasureDiffEqSol hy_mde hx
  have hz_R := ODE.hasDerivWithinAt_right_of_isMeasureDiffEqSol hz_mde hx
  have hy_L := ODE.hasDerivWithinAt_left_of_isMeasureDiffEqSol hy_mde (Ioo_subset_Ioc_self hx)
  have hz_L := ODE.hasDerivWithinAt_left_of_isMeasureDiffEqSol hz_mde (Ioo_subset_Ioc_self hx)
  rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply, hleb_zero, mul_zero,
    add_zero] at hy_L hz_L
  have hu_R : HasDerivWithinAt u (2 * y x * dy x + 2 * z x * dz x) (Ici x) x := by
    refine ((hy_R.pow 2).add (hz_R.pow 2)).congr_deriv ?_
    norm_num
  have hu_L : HasDerivWithinAt u
      (2 * y x * (dy x + y x * (-r_i)) + 2 * z x * (dz x + z x * (-r_i))) (Iic x) x := by
    have hy_L' : HasDerivWithinAt y (dy x + y x * (-r_i)) (Iic x) x := by simpa [r_i] using hy_L
    have hz_L' : HasDerivWithinAt z (dz x + z x * (-r_i)) (Iic x) x := by simpa [r_i] using hz_L
    refine ((hy_L'.pow 2).add (hz_L'.pow 2)).congr_deriv ?_
    norm_num
  have hmax : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ u x := fun s hs ↦ by
    dsimp [u]; rw [heq1]; exact hu_le s hs
  have hd_R_le := hasDerivWithinAt_Ici_nonpos_of_max hu_R hx.1.le hx.2 hmax
  have hd_L_ge := hasDerivWithinAt_Iic_nonneg_of_max hu_L hx.1 hx.2.le hmax
  have hdiff_id : (2 * y x * dy x + 2 * z x * dz x) -
      (2 * y x * (dy x + y x * (-r_i)) + 2 * z x * (dz x + z x * (-r_i))) = 2 * r_i := by
    calc (2 * y x * dy x + 2 * z x * dz x) -
          (2 * y x * (dy x + y x * (-r_i)) + 2 * z x * (dz x + z x * (-r_i)))
        = 2 * r_i * (y x ^ 2 + z x ^ 2) := by ring
      _ = 2 * r_i := by rw [heq1, mul_one]
  linarith

private lemma limitingEigenpair_measure_Ico_zero_eq_zero {r : ℝ} (d : LimitingEigenpair r) :
    ∃ δ > 0, d.μ {w : Icc (0 : ℝ) 1 | w.1 ∈ Ico 0 δ} = 0 := by
  let u : ℝ → ℝ := fun s ↦ d.y s ^ 2 + d.z s ^ 2
  have hu_c : ContinuousOn u (Icc (0 : ℝ) 1) :=
    (d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hu_c 0 (left_mem_Icc.mpr zero_le_one)) (1 / 2 : ℝ) (by norm_num)
  let δ' : ℝ := min (1 / 2) (δ / 2)
  have hδ'0 : 0 < δ' := lt_min (by norm_num) (half_pos hδ)
  have hδ'1 : δ' ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hlt : ∀ s ∈ Icc (max 0 (-1 : ℝ)) (min 1 δ'), u s < 1 := fun s hs ↦ by
    rw [max_eq_left (by norm_num), min_eq_right hδ'1] at hs
    have hb := hδ_ball ⟨hs.1, hs.2.trans hδ'1⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))
    have hu0 : u 0 = 0 := by simp [u, d.hy_bc0, d.hz_bc0]
    rw [Real.dist_eq, hu0, sub_zero, abs_lt] at hb; linarith
  let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun w ↦ trapBump (-1) (-1 / 2) (δ' / 2) δ' w.1,
    (continuous_trapBump _ _ _ _).comp continuous_subtype_val⟩
  refine ⟨δ' / 2, half_pos hδ'0, limitingEigenpair_measure_Ioo_supp_eq_zero_of_lt_one d
    (c := -1) (e := δ') (by rw [max_eq_left (by norm_num), min_eq_right hδ'1]; exact hδ'0.le)
    hlt g (fun w ↦ trapBump_nonneg _ _ _ _ w.1) (fun w ↦ trapBump_le_one _ _ _ _ w.1)
    (fun w hw ↦ trapBump_eq_zero_of_notMem (by norm_num) (by linarith) hw)
    measurableSet_Ico (fun s hs ↦ ⟨⟨hs.1, by linarith [hs.2]⟩,
      trapBump_eq_one_of_mem (by norm_num) (by linarith) (by linarith [hs.1]) hs.2.le⟩)⟩

private lemma limitingEigenpair_measure_Ioc_one_eq_zero {r : ℝ} (d : LimitingEigenpair r) :
    ∃ δ > 0, d.μ {w : Icc (0 : ℝ) 1 | w.1 ∈ Ioc (1 - δ) 1} = 0 := by
  let u : ℝ → ℝ := fun s ↦ d.y s ^ 2 + d.z s ^ 2
  have hu_c : ContinuousOn u (Icc (0 : ℝ) 1) :=
    (d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hu_c 1 (right_mem_Icc.mpr zero_le_one)) (1 / 2 : ℝ) (by norm_num)
  let δ' : ℝ := min (1 / 2) (δ / 2)
  have hδ'0 : 0 < δ' := lt_min (by norm_num) (half_pos hδ)
  have hδ'1 : 0 ≤ 1 - δ' := by linarith [min_le_left (1 / 2 : ℝ) (δ / 2)]
  have hlt : ∀ s ∈ Icc (max 0 (1 - δ')) (min 1 (2 : ℝ)), u s < 1 := fun s hs ↦ by
    rw [max_eq_right hδ'1, min_eq_left (by norm_num)] at hs
    have hb := hδ_ball ⟨hδ'1.trans hs.1, hs.2⟩ (by
      rw [Real.dist_eq, abs_lt]; have : δ' ≤ δ / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2])
    have hu1 : u 1 = 0 := by simp [u, d.hy_bc1, d.hz_bc1]
    rw [Real.dist_eq, hu1, sub_zero, abs_lt] at hb; linarith
  let g : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun w ↦ trapBump (1 - δ') (1 - δ' / 2) (3 / 2) 2 w.1,
    (continuous_trapBump _ _ _ _).comp continuous_subtype_val⟩
  refine ⟨δ' / 2, half_pos hδ'0, limitingEigenpair_measure_Ioo_supp_eq_zero_of_lt_one d
    (c := 1 - δ') (e := 2) (by rw [max_eq_right hδ'1, min_eq_left (by norm_num)]; linarith)
    hlt g (fun w ↦ trapBump_nonneg _ _ _ _ w.1) (fun w ↦ trapBump_le_one _ _ _ _ w.1)
    (fun w hw ↦ trapBump_eq_zero_of_notMem (by linarith) (by norm_num) hw)
    measurableSet_Ioc (fun s hs ↦ ⟨⟨by linarith [hs.1], hs.2⟩,
      trapBump_eq_one_of_mem (by linarith) (by norm_num) hs.1.le (by linarith [hs.2])⟩)⟩

private lemma exists_Ioo_lt_one_of_mem_Ioo {r : ℝ} (d : LimitingEigenpair r)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hlt : d.y t ^ 2 + d.z t ^ 2 < 1) :
    ∃ α β, α < t ∧ t < β ∧ Ioo α β ⊆ {s ∈ Icc (0 : ℝ) 1 | d.y s ^ 2 + d.z s ^ 2 < 1} := by
  have hu_c : ContinuousOn (fun s ↦ d.y s ^ 2 + d.z s ^ 2) (Icc (0 : ℝ) 1) :=
    (d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hu_c t (Ioo_subset_Icc_self ht)) ((1 - (d.y t ^ 2 + d.z t ^ 2)) / 2) (by linarith)
  refine ⟨max 0 (t - δ / 2), min 1 (t + δ / 2), max_lt ht.1 (by linarith),
    lt_min ht.2 (by linarith), fun s hs ↦ ?_⟩
  have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans hs.1.le,
    hs.2.le.trans (min_le_left 1 _)⟩
  have hb := hδ_ball hsIcc (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right 0 (t - δ / 2)).trans hs.1.le,
      hs.2.le.trans (min_le_right 1 (t + δ / 2))])
  rw [Real.dist_eq, abs_lt] at hb; exact ⟨hsIcc, by linarith⟩

private lemma measure_eq_zero_of_subset {r : ℝ} (d : LimitingEigenpair r)
    {A B : Set (Icc (0 : ℝ) 1)} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hsub : A ⊆ B) (hB : d.μ B = 0) : d.μ A = 0 := by
  rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hBm,
    neg_eq_zero, measureReal_eq_zero_iff] at hB
  rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hAm,
    measureReal_def, measure_mono_null hsub hB]
  simp

/-- **`Lemma max1` (absence of atoms on `[0, 1]`)**: the limiting measure `\mu` has no point masses
at any point `x \in [0, 1]`. -/
theorem limitingEigenpair_no_atoms {r : ℝ} (d : LimitingEigenpair r) (x : Icc (0 : ℝ) 1) :
    d.μ {x} = 0 := by
  have hsing_eq : d.μ {x} = d.μ {w : Icc (0 : ℝ) 1 | w.1 = x.1} := by
    congr 1; ext w; exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  rw [hsing_eq]
  rcases x.2.1.eq_or_lt with hx0 | hx0
  · obtain ⟨δ, hδ, hμ0⟩ := limitingEigenpair_measure_Ico_zero_eq_zero d
    exact measure_eq_zero_of_subset d (measurable_subtype_coe (measurableSet_singleton x.1))
      (measurable_subtype_coe measurableSet_Ico)
      (fun w hw ↦ ⟨by rw [hw, ← hx0], by rw [hw, ← hx0]; exact hδ⟩) hμ0
  · rcases x.2.2.eq_or_lt with hx1 | hx1
    · obtain ⟨δ, _, hμ0⟩ := limitingEigenpair_measure_Ioc_one_eq_zero d
      exact measure_eq_zero_of_subset d (measurable_subtype_coe (measurableSet_singleton x.1))
        (measurable_subtype_coe measurableSet_Ioc)
        (fun w hw ↦ ⟨by rw [hw, hx1]; linarith, le_of_eq (hw ▸ hx1)⟩) hμ0
    · have hx_Ioo : x.1 ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      rcases (d.hu_le x.1 x.2).lt_or_eq with hlt1 | heq1
      · obtain ⟨α, β, hαx, hxβ, hsub⟩ := exists_Ioo_lt_one_of_mem_Ioo d hx_Ioo hlt1
        exact (limitingEigenpair_smooth_ode_on_Ioo_lt_one d (hαx.trans hxβ) hsub).1 {x.1}
          (measurableSet_singleton x.1) (singleton_subset_iff.mpr ⟨hαx, hxβ⟩)
      · exact no_atoms_of_isMeasureDiffEqSol_sum_sq_le_one d.hμ_nonpos d.hy_mde d.hz_mde
          d.hu_le hx_Ioo heq1

theorem limitingEigenpair_hasDerivAt_y_and_z {r : ℝ} (d : LimitingEigenpair r) :
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt d.y (d.dy t) t ∧ HasDerivAt d.z (d.dz t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt d.y (d.dy t) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt d.z (d.dz t) (Icc 0 1) t) ∧
      ContinuousOn d.dy (Icc (0 : ℝ) 1) ∧ ContinuousOn d.dz (Icc (0 : ℝ) 1) := by
  have hsing : ∀ t : ℝ, d.μ {x : Icc (0 : ℝ) 1 | x.1 = t} = 0 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hset : {x : Icc (0 : ℝ) 1 | x.1 = t} = {⟨t, ht⟩} := by
        ext w; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [hset]; exact limitingEigenpair_no_atoms d ⟨t, ht⟩
    · have hset : {x : Icc (0 : ℝ) 1 | x.1 = t} = ∅ := by
        ext w; exact ⟨fun h ↦ ht (h ▸ w.2), False.elim⟩
      simp [hset, ← RadonSignedMeasure.coe_toSignedMeasure]
  have hleb_sing : ∀ t : ℝ, (ODE.lebesgueIcc 0 1) {x : Icc (0 : ℝ) 1 | x.1 = t} = 0 := fun t ↦ by
    change (ODE.lebesgueIcc 0 1) (Subtype.val ⁻¹' {t}) = 0
    rw [ODE.lebesgueIcc_def, ODE.radonSignedMeasureOfIntegrable_apply _
      (measurable_subtype_coe (measurableSet_singleton t))]
    have hnull : volume ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ''
        ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t})) = 0 :=
      measure_mono_null (image_preimage_subset (Subtype.val : Icc (0 : ℝ) 1 → ℝ) {t})
        Real.volume_singleton
    rw [setIntegral_measure_zero (fun _ : ℝ ↦ (1 : ℝ)) hnull]
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt d.y (d.dy t) t ∧ HasDerivAt d.z (d.dz t) t :=
    fun t ht ↦ ⟨ODE.hasDerivAt_of_isMeasureDiffEqSol_of_measure_singleton_zero d.hy_mde ht
        (by simp [hsing t, hleb_sing t]),
      ODE.hasDerivAt_of_isMeasureDiffEqSol_of_measure_singleton_zero d.hz_mde ht
        (by simp [hsing t, hleb_sing t])⟩
  have hwithin : ∀ {w dw : ℝ → ℝ} {lam w0 : ℝ},
      ODE.IsMeasureDiffEqSol 0 1 (d.μ + lam • ODE.lebesgueIcc 0 1) 0 w dw 0 w0 →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (dw t) t) →
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (dw t) (Icc 0 1) t := by
    intro w dw lam w0 hw hd_ioo t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · have hR := ODE.hasDerivWithinAt_right_at_left_of_isMeasureDiffEqSol zero_lt_one hw
      rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply, hsing 0, hleb_sing 0,
        mul_zero, add_zero, mul_zero, sub_zero] at hR
      rw [hw.2.2.2.1]
      exact hR.mono Icc_subset_Ici_self
    · rcases ht.2.eq_or_lt with rfl | ht1
      · have hL := ODE.hasDerivWithinAt_left_of_isMeasureDiffEqSol hw ⟨zero_lt_one, le_rfl⟩
        rw [RadonSignedMeasure.add_apply, RadonSignedMeasure.smul_apply, hsing 1, hleb_sing 1,
          mul_zero, add_zero, mul_zero, add_zero] at hL
        exact hL.mono Icc_subset_Iic_self
      · exact (hd_ioo t ⟨ht0, ht1⟩).hasDerivWithinAt
  have hcont_mde : ∀ (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)),
      ContinuousOn (fun t ↦ if t ≤ 0 then (0 : ℝ) else ODE.mdeIntegral d.μ f (Icc 0 t))
        (Icc (0 : ℝ) 1) := by
    intro f hf
    let F : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else ODE.mdeIntegral d.μ f (Icc 0 t)
    intro t ht
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    let B : ℝ := max Mf 0 + 1
    have hB : 0 < B := by positivity
    have htv_eq : ∀ S : Set ℝ,
        d.μ.toSignedMeasure.totalVariation.real {x : Icc (0 : ℝ) 1 | x.1 ∈ S} =
          ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ S} := fun S ↦ by
      simp [SignedMeasure.totalVariation, posPart_eq_zero_of_nonpos d.hμ_nonpos, ρ]
    have hR :
        Tendsto (fun n : ℕ ↦ ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t (t + 1 / ((n : ℝ) + 1))})
          atTop (𝓝 0) := by
      let A : ℕ → Set (Icc (0 : ℝ) 1) := fun n ↦
        {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t (t + 1 / ((n : ℝ) + 1))}
      have hanti : Antitone A := fun m n hmn x hx ↦ ⟨hx.1, hx.2.trans (by
        have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith)⟩
      have hempty : (⋂ n : ℕ, (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹'
          Ioc t (t + 1 / ((n : ℝ) + 1))) = ∅ := by
        ext x; simp only [mem_iInter, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false,
          not_forall]
        by_cases htx : t < x.1
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr htx)
          exact ⟨n, fun h ↦ by linarith [h.2]⟩
        · exact ⟨0, fun h ↦ htx h.1⟩
      have h1 := tendsto_measure_iInter_atTop (μ := ρ)
        (fun _ ↦ (measurable_subtype_coe measurableSet_Ioc).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ρ _⟩
      rw [hempty, measure_empty] at h1
      change Tendsto
        (fun n : ℕ ↦ (ρ (Subtype.val ⁻¹' Ioc t (t + 1 / ((n : ℝ) + 1)))).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal)
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have hL :
        Tendsto (fun n : ℕ ↦ ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc (t - 1 / ((n : ℝ) + 1)) t})
          atTop (𝓝 0) := by
      let A : ℕ → Set (Icc (0 : ℝ) 1) := fun n ↦
        {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc (t - 1 / ((n : ℝ) + 1)) t}
      have hanti : Antitone A := fun m n hmn x hx ↦ by
        dsimp only [A, mem_ofPred_eq, mem_Ioc] at hx ⊢
        have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact ⟨by linarith [hx.1], hx.2⟩
      have hinter : (⋂ n : ℕ, (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹'
          Ioc (t - 1 / ((n : ℝ) + 1)) t) =
          (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t} := by
        ext x; simp only [mem_iInter, mem_preimage, mem_Ioc, mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
        · rcases (h 0).2.eq_or_lt with heq | hlt
          · exact heq
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            linarith [(h n).1]
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨by rw [h]; linarith, le_of_eq h⟩
      have hρ_t : ρ ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t}) = 0 := by
        have h0 : d.μ ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' {t}) = 0 := hsing t
        rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
          (measurable_subtype_coe (measurableSet_singleton t)),
          neg_eq_zero, measureReal_eq_zero_iff] at h0
        exact h0
      have h1 := tendsto_measure_iInter_atTop (μ := ρ)
        (fun _ ↦ (measurable_subtype_coe measurableSet_Ioc).nullMeasurableSet)
        hanti ⟨0, measure_ne_top ρ _⟩
      rw [hinter, hρ_t] at h1
      change Tendsto
        (fun n : ℕ ↦ (ρ (Subtype.val ⁻¹' Ioc (t - 1 / ((n : ℝ) + 1)) t)).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal)
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hR (ε / (2 * B)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL (ε / (2 * B)) (by positivity)
    let N : ℕ := max N₁ N₂
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    change |F s - F t| < ε
    have hF_eq : ∀ u ∈ Icc (0 : ℝ) 1, F u = ODE.mdeIntegral d.μ f (Ioc 0 u) := fun u hu ↦ by
      dsimp [F]; split_ifs with hu0
      · have hu_eq : u = 0 := le_antisymm hu0 hu.1; subst hu_eq; simp
      · push Not at hu0
        rw [ODE.mdeIntegral_Icc_eq_add_Ioc d.μ hf hu0.le, ODE.mdeIntegral_singleton,
          hsing 0, mul_zero, zero_add]
    rw [hF_eq s hs, hF_eq t ht]
    rcases le_total t s with hts | hst
    · rw [ODE.mdeIntegral_Ioc_eq_add_Ioc d.μ hf ht.1 hts, add_sub_cancel_left]
      have hbd := ODE.abs_mdeIntegral_le_totalVariation d.μ (f := f) (S := Ioc t s)
        measurableSet_Ioc (C := B)
        fun r hr ↦ ((Real.norm_eq_abs (f r) ▸ hMf r hr.1).trans (le_max_left _ _)).trans
          (by dsimp [B]; linarith)
      rw [htv_eq] at hbd
      have hsub_A : {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t s} ⊆
          {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t (t + 1 / ((N : ℝ) + 1))} := fun x hx ↦ by
        have hx' : t < x.1 ∧ x.1 ≤ s := hx
        exact ⟨hx'.1, by linarith [hx'.2, (abs_lt.mp hdist).2]⟩
      have hN1_bd := hN₁ N (le_max_left N₁ N₂)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN1_bd
      calc |ODE.mdeIntegral d.μ f (Ioc t s)|
          ≤ B * ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t s} := hbd
        _ ≤ B * ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc t (t + 1 / ((N : ℝ) + 1))} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_A) hB.le
        _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hN1_bd hB
        _ = ε / 2 := by rw [← mul_div_assoc, mul_comm B ε, mul_div_mul_right _ _ hB.ne']
        _ < ε := half_lt_self hε
    · rw [ODE.mdeIntegral_Ioc_eq_add_Ioc d.μ hf hs.1 hst, sub_add_cancel_left, abs_neg]
      have hbd := ODE.abs_mdeIntegral_le_totalVariation d.μ (f := f) (S := Ioc s t)
        measurableSet_Ioc (C := B)
        fun r hr ↦ ((Real.norm_eq_abs (f r) ▸ hMf r hr.1).trans (le_max_left _ _)).trans
          (by dsimp [B]; linarith)
      rw [htv_eq] at hbd
      have hsub_A : {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc s t} ⊆
          {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc (t - 1 / ((N : ℝ) + 1)) t} := fun x hx ↦
        ⟨by linarith [(abs_lt.mp hdist).1, hx.1], hx.2⟩
      have hN2_bd := hN₂ N (le_max_right N₁ N₂)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN2_bd
      calc |ODE.mdeIntegral d.μ f (Ioc s t)|
          ≤ B * ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc s t} := hbd
        _ ≤ B * ρ.real {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioc (t - 1 / ((N : ℝ) + 1)) t} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_A) hB.le
        _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hN2_bd hB
        _ = ε / 2 := by rw [← mul_div_assoc, mul_comm B ε, mul_div_mul_right _ _ hB.ne']
        _ < ε := half_lt_self hε
  have hcont_dw : ∀ {w dw : ℝ → ℝ} {lam w0 : ℝ},
      ODE.IsMeasureDiffEqSol 0 1 (d.μ + lam • ODE.lebesgueIcc 0 1) 0 w dw 0 w0 →
      dw 0 = w0 → ContinuousOn dw (Icc (0 : ℝ) 1) := by
    intro w dw lam w0 hw hdw0
    have hdw_eq : EqOn dw (fun t ↦ w0 -
        (if t ≤ 0 then (0 : ℝ) else ODE.mdeIntegral d.μ w (Icc 0 t)) -
        lam * ∫ s in (0 : ℝ)..t, w s) (Icc (0 : ℝ) 1) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · simp [hdw0]
      · simp only [not_le.mpr ht0, ↓reduceIte]
        have hstep := hw.dy_eq ⟨ht0, ht.2⟩
        change dw t = w0 - _ + ∫ s in (0 : ℝ)..t, (0 : ℝ) at hstep
        rw [hstep, ODE.mdeIntegral_add_smul_lebesgueIcc d.μ lam hw.continuousOn_y measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_right ht.2),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0.le,
          intervalIntegral.integral_zero, add_zero]
        ring
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc (0 : ℝ) 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval'
        (hw.continuousOn_y.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
      rwa [uIcc_of_le zero_le_one] at hc
    exact ((continuousOn_const.sub (hcont_mde w hw.continuousOn_y)).sub
      (continuousOn_const.mul hprim)).congr hdw_eq
  exact ⟨hd, hwithin d.hy_mde fun t ht ↦ (hd t ht).1, hwithin d.hz_mde fun t ht ↦ (hd t ht).2,
    hcont_dw d.hy_mde d.hdy0, hcont_dw d.hz_mde d.hdz0⟩

/-! ### 2. Hamiltonian Energy Conservation (`dy^2 + dz^2 + ξ y^2 + η z^2 = a^2 + b^2`) -/

private lemma mdeIntegral_sq_eq_two_mul {r : ℝ} (d : LimitingEigenpair r)
    {y : ℝ → ℝ} (hy_c : ContinuousOn y (Icc (0 : ℝ) 1)) {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1) :
    (ODE.mdeIntegral d.μ y (Icc 0 t)) ^ 2 =
      2 * ODE.mdeIntegral d.μ (fun s ↦ ODE.mdeIntegral d.μ y (Icc 0 s) * y s) (Icc 0 t) := by
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hmde_ρ := mdeIntegral_eq_neg_integral_negPart d.hμ_nonpos
  have hρ_atom : ∀ x : Icc (0 : ℝ) 1, ρ {x} = 0 := fun x ↦ by
    have h1 := limitingEigenpair_no_atoms d x
    rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurableSet_singleton x),
      neg_eq_zero, measureReal_eq_zero_iff] at h1
    exact h1
  let A : ℝ → ℝ := fun s ↦ ODE.mdeIntegral d.μ y (Icc 0 s)
  have hyc_sub : Continuous (fun x : Icc (0 : ℝ) 1 ↦ y x.1) :=
    hy_c.comp_continuous continuous_subtype_val fun x ↦ x.2
  let E : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 t}
  have hEm : MeasurableSet E := measurable_subtype_coe measurableSet_Icc
  have hAt : A t = -∫ x in E, y x.1 ∂ρ := hmde_ρ y (Icc 0 t)
  have hprod : (∫ x in E, y x.1 ∂ρ) * (∫ x in E, y x.1 ∂ρ) =
      ∫ p in E ×ˢ E, y p.1.1 * y p.2.1 ∂(ρ.prod ρ) :=
    (MeasureTheory.setIntegral_prod_mul (fun x : Icc (0 : ℝ) 1 ↦ y x.1)
      (fun x : Icc (0 : ℝ) 1 ↦ y x.1) E E).symm
  let D₁ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := (E ×ˢ E) ∩ {p | p.1.1 ≤ p.2.1}
  let D₂ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := (E ×ˢ E) ∩ {p | p.2.1 < p.1.1}
  have hD₁m : MeasurableSet D₁ := (hEm.prod hEm).inter
    (measurableSet_le (measurable_subtype_coe.comp measurable_fst)
      (measurable_subtype_coe.comp measurable_snd))
  have hD₂m : MeasurableSet D₂ := (hEm.prod hEm).inter
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
      (measurable_subtype_coe.comp measurable_fst))
  have hD_union : E ×ˢ E = D₁ ∪ D₂ := by
    ext p; simp only [D₁, D₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hp ↦ (le_or_gt p.1.1 p.2.1).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hD_disj : Disjoint D₁ D₂ :=
    disjoint_left.mpr fun p h1 h2 ↦
      not_lt.mpr (show p.1.1 ≤ p.2.1 from h1.2) (show p.2.1 < p.1.1 from h2.2)
  have hint_prod : Integrable (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 ↦ y p.1.1 * y p.2.1)
      (ρ.prod ρ) :=
    ((hyc_sub.comp continuous_fst).mul
      (hyc_sub.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hI_D₁ : ∫ p in D₁, y p.1.1 * y p.2.1 ∂(ρ.prod ρ) =
      ∫ x₂ in E, (∫ x₁ in {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 x₂.1}, y x₁.1 ∂ρ) * y x₂.1 ∂ρ := by
    rw [← integral_indicator hD₁m,
      MeasureTheory.integral_prod_symm _ (hint_prod.indicator hD₁m), ← integral_indicator hEm]
    refine integral_congr_ae (ae_of_all _ fun x₂ ↦ ?_)
    by_cases hx₂ : x₂ ∈ E
    · rw [indicator_of_mem hx₂]
      let S : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 x₂.1}
      have hSm : MeasurableSet S := measurable_subtype_coe measurableSet_Icc
      have hslice : ∀ x₁ : Icc (0 : ℝ) 1,
          D₁.indicator (fun p ↦ y p.1.1 * y p.2.1) (x₁, x₂) =
          S.indicator (fun x₁ ↦ y x₁.1 * y x₂.1) x₁ := by
        intro x₁; by_cases hx₁ : x₁ ∈ S
        · have hmem : (x₁, x₂) ∈ D₁ := ⟨⟨⟨hx₁.1, hx₁.2.trans hx₂.2⟩, hx₂⟩, hx₁.2⟩
          rw [indicator_of_mem hmem, indicator_of_mem hx₁]
        · have hnmem : (x₁, x₂) ∉ D₁ := fun h ↦ hx₁ ⟨x₁.2.1, h.2⟩
          rw [indicator_of_notMem hnmem, indicator_of_notMem hx₁]
      dsimp only
      rw [integral_congr_ae (ae_of_all _ hslice), integral_indicator hSm, integral_mul_const]
    · rw [indicator_of_notMem hx₂]
      have hzero : (fun x₁ : Icc (0 : ℝ) 1 ↦
          D₁.indicator (fun p ↦ y p.1.1 * y p.2.1) (x₁, x₂)) = 0 := by
        ext x₁; have hnmem : (x₁, x₂) ∉ D₁ := fun h ↦ hx₂ h.1.2; simp [hnmem]
      dsimp only; rw [hzero]; simp
  have hI_D₂ : ∫ p in D₂, y p.1.1 * y p.2.1 ∂(ρ.prod ρ) =
      ∫ x₁ in E, (∫ x₂ in {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 x₁.1}, y x₂.1 ∂ρ) * y x₁.1 ∂ρ := by
    rw [← integral_indicator hD₂m,
      MeasureTheory.integral_prod _ (hint_prod.indicator hD₂m), ← integral_indicator hEm]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx₁ : x₁ ∈ E
    · rw [indicator_of_mem hx₁]
      let S : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 x₁.1}
      have hSm : MeasurableSet S := measurable_subtype_coe measurableSet_Icc
      have hslice_ae : ∀ᵐ x₂ : Icc (0 : ℝ) 1 ∂ρ,
          D₂.indicator (fun p ↦ y p.1.1 * y p.2.1) (x₁, x₂) =
          S.indicator (fun x₂ ↦ y x₁.1 * y x₂.1) x₂ := by
        filter_upwards [compl_mem_ae_iff.mpr (hρ_atom x₁)] with x₂ hx₂_ne
        have hval_ne : x₂.1 ≠ x₁.1 := fun h ↦ hx₂_ne (mem_singleton_iff.mpr (Subtype.ext h))
        by_cases hx₂ : x₂ ∈ S
        · have hx₂_lt : x₂.1 < x₁.1 := lt_of_le_of_ne hx₂.2 hval_ne
          have hmem : (x₁, x₂) ∈ D₂ := ⟨⟨hx₁, ⟨hx₂.1, hx₂.2.trans hx₁.2⟩⟩, hx₂_lt⟩
          rw [indicator_of_mem hmem, indicator_of_mem hx₂]
        · have hnmem : (x₁, x₂) ∉ D₂ := fun h ↦ hx₂ ⟨x₂.2.1, h.2.le⟩
          rw [indicator_of_notMem hnmem, indicator_of_notMem hx₂]
      dsimp only
      rw [integral_congr_ae hslice_ae, integral_indicator hSm, integral_const_mul, mul_comm]
    · rw [indicator_of_notMem hx₁]
      have hzero : (fun x₂ : Icc (0 : ℝ) 1 ↦
          D₂.indicator (fun p ↦ y p.1.1 * y p.2.1) (x₁, x₂)) = 0 := by
        ext x₂; have hnmem : (x₁, x₂) ∉ D₂ := fun h ↦ hx₁ h.1.1; simp [hnmem]
      dsimp only; rw [hzero]; simp
  change A t ^ 2 = 2 * ODE.mdeIntegral d.μ (fun s ↦ A s * y s) (Icc 0 t)
  rw [hAt, sq, neg_mul_neg, hprod, hD_union,
    setIntegral_union hD_disj hD₂m hint_prod.integrableOn hint_prod.integrableOn,
    hI_D₁, hI_D₂, hmde_ρ (fun s ↦ A s * y s) (Icc 0 t)]
  have hcongr_rhs : ∫ x in E, A x.1 * y x.1 ∂ρ =
      -(∫ x in E, (∫ x₁ in {w : Icc (0 : ℝ) 1 | w.1 ∈ Icc 0 x.1}, y x₁.1 ∂ρ) * y x.1 ∂ρ) := by
    rw [← integral_neg]; refine setIntegral_congr_fun hEm fun x _ ↦ ?_
    dsimp [A]; rw [hmde_ρ y (Icc 0 x.1)]; ring
  rw [hcongr_rhs]; ring

private lemma mdeIntegral_mul_lebIntegral_eq {r : ℝ} (d : LimitingEigenpair r)
    {y : ℝ → ℝ} (hy_c : ContinuousOn y (Icc (0 : ℝ) 1)) (ξ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let A : ℝ → ℝ := fun s ↦ ODE.mdeIntegral d.μ y (Icc 0 s)
    let B : ℝ → ℝ := fun s ↦ ξ * ∫ r in (0 : ℝ)..s, y r
    A t * B t = (∫ s in (0 : ℝ)..t, A s * y s) * ξ +
      ODE.mdeIntegral d.μ (fun s ↦ B s * y s) (Icc 0 t) := by
  intro A B
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  have hmde_ρ := mdeIntegral_eq_neg_integral_negPart d.hμ_nonpos
  have hyc_sub : Continuous (fun x : Icc (0 : ℝ) 1 ↦ y x.1) :=
    hy_c.comp_continuous continuous_subtype_val fun x ↦ x.2
  let E : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 t}
  have hEm : MeasurableSet E := measurable_subtype_coe measurableSet_Icc
  let μ_v : Measure ℝ := volume.restrict (Icc 0 t)
  have : IsFiniteMeasure μ_v := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hAt : A t = -∫ x in E, y x.1 ∂ρ := hmde_ρ y (Icc 0 t)
  have hBt : B t = ξ * ∫ s, y s ∂μ_v := by
    dsimp [B, μ_v]; rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hprod : (∫ x in E, y x.1 ∂ρ) * (∫ s, y s ∂μ_v) =
      ∫ p : Icc (0 : ℝ) 1 × ℝ, E.indicator (fun x ↦ y x.1) p.1 * y p.2 ∂(ρ.prod μ_v) := by
    rw [MeasureTheory.integral_prod_mul (E.indicator (fun x ↦ y x.1)) y, integral_indicator hEm]
  let Q₁ : Set (Icc (0 : ℝ) 1 × ℝ) := (E ×ˢ univ) ∩ {p | p.1.1 ≤ p.2}
  let Q₂ : Set (Icc (0 : ℝ) 1 × ℝ) := (E ×ˢ univ) ∩ {p | p.2 < p.1.1}
  have hQ₁m : MeasurableSet Q₁ := (hEm.prod MeasurableSet.univ).inter
    (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_snd)
  have hQ₂m : MeasurableSet Q₂ := (hEm.prod MeasurableSet.univ).inter
    (measurableSet_lt measurable_snd (measurable_subtype_coe.comp measurable_fst))
  have hint_rv :
      Integrable (fun p : Icc (0 : ℝ) 1 × ℝ ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2)
        (ρ.prod μ_v) :=
    ((hyc_sub.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hEm).mul_prod
      ((hy_c.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc (μ := volume))
  have hQ₁_ind : Q₁.indicator (fun p : Icc (0 : ℝ) 1 × ℝ ↦ y p.1.1 * y p.2) =
      Q₁.indicator (fun p ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2) := by
    ext p; by_cases hp : p ∈ Q₁
    · simp [hp, hp.1.1]
    · simp [hp]
  have hQ₂_ind : Q₂.indicator (fun p : Icc (0 : ℝ) 1 × ℝ ↦ y p.1.1 * y p.2) =
      Q₂.indicator (fun p ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2) := by
    ext p; by_cases hp : p ∈ Q₂
    · simp [hp, hp.1.1]
    · simp [hp]
  have hsplit_rv : ∀ p : Icc (0 : ℝ) 1 × ℝ,
      E.indicator (fun x ↦ y x.1) p.1 * y p.2 =
        Q₁.indicator (fun q ↦ y q.1.1 * y q.2) p + Q₂.indicator (fun q ↦ y q.1.1 * y q.2) p := by
    intro p; by_cases hpE : p.1 ∈ E
    · by_cases hle : p.1.1 ≤ p.2
      · have h1 : p ∈ Q₁ := ⟨⟨hpE, mem_univ _⟩, hle⟩
        have h2 : p ∉ Q₂ := fun h ↦ not_lt.mpr hle h.2
        simp [hpE, h1, h2]
      · have h1 : p ∉ Q₁ := fun h ↦ hle h.2
        have h2 : p ∈ Q₂ := ⟨⟨hpE, mem_univ _⟩, lt_of_not_ge hle⟩
        simp [hpE, h1, h2]
    · have h1 : p ∉ Q₁ := fun h ↦ hpE h.1.1
      have h2 : p ∉ Q₂ := fun h ↦ hpE h.1.1
      simp [hpE, h1, h2]
  have hI_Q₁ : ∫ p, Q₁.indicator (fun q ↦ y q.1.1 * y q.2) p ∂(ρ.prod μ_v) =
      -(∫ s in (0 : ℝ)..t, A s * y s) := by
    rw [hQ₁_ind, MeasureTheory.integral_prod_symm _ (hint_rv.indicator hQ₁m)]
    dsimp [μ_v]; rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    let S : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 s}
    have hSm : MeasurableSet S := measurable_subtype_coe measurableSet_Icc
    have hslice : ∀ x₁ : Icc (0 : ℝ) 1,
        Q₁.indicator (fun p ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2) (x₁, s) =
        S.indicator (fun x₁ ↦ y x₁.1 * y s) x₁ := by
      intro x₁; by_cases hx₁ : x₁ ∈ S
      · have hmem : (x₁, s) ∈ Q₁ := ⟨⟨⟨hx₁.1, hx₁.2.trans hs.2⟩, mem_univ _⟩, hx₁.2⟩
        rw [indicator_of_mem hmem, indicator_of_mem hx₁, indicator_of_mem hmem.1.1]
      · have hnmem : (x₁, s) ∉ Q₁ := fun h ↦ hx₁ ⟨x₁.2.1, h.2⟩
        rw [indicator_of_notMem hnmem, indicator_of_notMem hx₁]
    rw [integral_congr_ae (ae_of_all _ hslice), integral_indicator hSm, integral_mul_const]
    dsimp [A, S]; rw [hmde_ρ y (Icc 0 s)]; ring
  have hI_Q₂ : ∫ p, Q₂.indicator (fun q ↦ y q.1.1 * y q.2) p ∂(ρ.prod μ_v) =
      ∫ x₁ in E, y x₁.1 * (∫ s in (0 : ℝ)..x₁.1, y s) ∂ρ := by
    rw [hQ₂_ind, MeasureTheory.integral_prod _ (hint_rv.indicator hQ₂m), ← integral_indicator hEm]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx₁ : x₁ ∈ E
    · rw [indicator_of_mem hx₁]
      have hslice : (fun s : ℝ ↦
          Q₂.indicator (fun p ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2) (x₁, s)) =
          (Iio x₁.1).indicator (fun s ↦ y x₁.1 * y s) := by
        ext s; by_cases hs : s < x₁.1
        · have hmem : (x₁, s) ∈ Q₂ := ⟨⟨hx₁, mem_univ _⟩, hs⟩
          simp [hmem, hs, hx₁]
        · have hnmem : (x₁, s) ∉ Q₂ := fun h ↦ hs h.2
          simp [hnmem, hs]
      dsimp only
      rw [hslice, integral_indicator measurableSet_Iio, integral_const_mul]
      congr 1
      have hinter_io : Iio x₁.1 ∩ Icc (0 : ℝ) t = Ico 0 x₁.1 := by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hx₁.2⟩⟩
      dsimp [μ_v]; rw [Measure.restrict_restrict measurableSet_Iio,
        hinter_io, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₁.1]
    · rw [indicator_of_notMem hx₁]
      have hzero : (fun s : ℝ ↦
          Q₂.indicator (fun p ↦ E.indicator (fun x ↦ y x.1) p.1 * y p.2) (x₁, s)) = 0 := by
        ext s; have hnmem : (x₁, s) ∉ Q₂ := fun h ↦ hx₁ h.1.1; simp [hnmem]
      dsimp only; rw [hzero]; simp
  have hprod' := hprod
  rw [integral_congr_ae (ae_of_all _ hsplit_rv),
    integral_add (hQ₁_ind ▸ hint_rv.indicator hQ₁m) (hQ₂_ind ▸ hint_rv.indicator hQ₂m),
    hI_Q₁, hI_Q₂] at hprod'
  have hcongr_b : ∫ x in E, B x.1 * y x.1 ∂ρ =
      ξ * ∫ x₁ in E, y x₁.1 * (∫ s in (0 : ℝ)..x₁.1, y s) ∂ρ := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun hEm fun x _ ↦ ?_
    dsimp [B]; ring
  rw [hAt, hBt, hmde_ρ (fun s ↦ B s * y s) (Icc 0 t), hcongr_b]
  linear_combination -ξ * hprod'

private lemma mode_energy_identity {r : ℝ} (d : LimitingEigenpair r)
    {y dy : ℝ → ℝ} {ξ a : ℝ} (hy_bc0 : y 0 = 0) (hdy0 : dy 0 = a)
    (hy_mde : ODE.IsMeasureDiffEqSol 0 1 (d.μ + ξ • ODE.lebesgueIcc 0 1) 0 y dy 0 a)
    (hdy_ioo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (dy t) t)
    (hdy_c : ContinuousOn dy (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dy t ^ 2 + ξ * y t ^ 2 - a ^ 2 =
      -2 * ODE.mdeIntegral d.μ (fun s ↦ y s * dy s) (Icc 0 t) := by
  let A : ℝ → ℝ := fun s ↦ ODE.mdeIntegral d.μ y (Icc 0 s)
  let B : ℝ → ℝ := fun s ↦ ξ * ∫ r in (0 : ℝ)..s, y r
  have hdy_rep : ∀ s ∈ Icc (0 : ℝ) 1, dy s = a - A s - B s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs0
    · have hA0 : A 0 = 0 := by
        dsimp [A]; rw [Icc_self, ODE.mdeIntegral_singleton]
        have hset : {x : Icc (0 : ℝ) 1 | x.1 = 0} = {⟨0, left_mem_Icc.mpr zero_le_one⟩} := by
          ext w; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        rw [hset, limitingEigenpair_no_atoms d]; simp
      simp [hdy0, hA0, B]
    · dsimp [A, B]
      have hstep := hy_mde.dy_eq ⟨hs0, hs.2⟩
      change dy s = a - _ + ∫ r in (0 : ℝ)..s, (0 : ℝ) at hstep
      rw [hstep, ODE.mdeIntegral_add_smul_lebesgueIcc d.μ ξ hy_mde.continuousOn_y measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc_right hs.2),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs0.le,
        intervalIntegral.integral_zero, add_zero]
      ring
  have hA_sq : A t ^ 2 = 2 * ODE.mdeIntegral d.μ (fun s ↦ A s * y s) (Icc 0 t) :=
    mdeIntegral_sq_eq_two_mul d hy_mde.continuousOn_y ht
  have hAB : A t * B t = (∫ s in (0 : ℝ)..t, A s * y s) * ξ +
      ODE.mdeIntegral d.μ (fun s ↦ B s * y s) (Icc 0 t) :=
    mdeIntegral_mul_lebIntegral_eq d hy_mde.continuousOn_y ξ ht
  have hB_sq : B t ^ 2 = 2 * ξ * ∫ s in (0 : ℝ)..t, B s * y s := by
    let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, y r
    have hy_ii : IntervalIntegrable y volume 0 1 :=
      hy_mde.continuousOn_y.intervalIntegrable_of_Icc zero_le_one
    have hy_ioo : IntegrableOn y (Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hy_ii
    have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (y s) s := fun s hs ↦
      intervalIntegral.integral_hasDerivAt_right
        (hy_ii.mono_set (by
          rw [uIcc_of_le hs.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2.le))
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hy_ioo.aestronglyMeasurable
          (isOpen_Ioo.mem_nhds hs))
        (hy_mde.continuousOn_y.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hF_c : ContinuousOn F (Icc (0 : ℝ) 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval' hy_ii
        (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
      rwa [uIcc_of_le zero_le_one] at hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hF_c.pow 2).mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ ((hF_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩).pow 2).congr_deriv
        (by dsimp only [Pi.mul_apply]; norm_num; ring))
      (((hF_c.mul hy_mde.continuousOn_y).const_mul 2).mono
        (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
    have hF0 : F 0 = 0 := by simp [F]
    simp only [Pi.pow_apply, hF0, zero_pow two_ne_zero, sub_zero] at hftc
    have h2 : ∫ s in (0 : ℝ)..t, 2 * (F * y) s = 2 * ∫ s in (0 : ℝ)..t, F s * y s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [Pi.mul_apply]
    have h3 : ∫ s in (0 : ℝ)..t, B s * y s = ξ * ∫ s in (0 : ℝ)..t, F s * y s := by
      dsimp [B]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h2] at hftc
    dsimp [B]; rw [mul_pow, h3]; linear_combination -ξ ^ 2 * hftc
  have hy_sq : y t ^ 2 = 2 * ∫ s in (0 : ℝ)..t, dy s * y s := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hy_mde.continuousOn_y.pow 2).mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ ((hdy_ioo s ⟨hs.1, hs.2.trans_le ht.2⟩).pow 2).congr_deriv
        (by dsimp only [Pi.mul_apply]; norm_num; ring))
      (((hy_mde.continuousOn_y.mul hdy_c).const_mul 2).mono
        (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
    simp only [Pi.pow_apply, hy_bc0, zero_pow two_ne_zero, sub_zero] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [Pi.mul_apply]; ring
  have hBc : ContinuousOn B (Icc (0 : ℝ) 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      (hy_mde.continuousOn_y.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
    rw [uIcc_of_le zero_le_one] at hp
    exact continuousOn_const.mul hp
  have hAc : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (((continuousOn_const (c := a)).sub hdy_c).sub hBc).congr fun s hs ↦ by
      dsimp only [Pi.sub_apply]; linarith [hdy_rep s hs]
  have hlin_int : ODE.mdeIntegral d.μ (fun s ↦ (a - A s - B s) * y s) (Icc 0 t) =
      a * A t - ODE.mdeIntegral d.μ (fun s ↦ A s * y s) (Icc 0 t) -
        ODE.mdeIntegral d.μ (fun s ↦ B s * y s) (Icc 0 t) := by
    have hcongr : ODE.mdeIntegral d.μ (fun s ↦ (a - A s - B s) * y s) (Icc 0 t) =
        ODE.mdeIntegral d.μ
          (((fun s ↦ a * y s) - (fun s ↦ A s * y s)) - (fun s ↦ B s * y s)) (Icc 0 t) :=
      ODE.mdeIntegral_congr_Icc d.μ (fun s _ ↦ by dsimp [Pi.sub_apply]; ring) (Icc 0 t)
    rw [hcongr,
      ODE.mdeIntegral_sub_fun d.μ
        (((continuousOn_const (c := a)).fun_mul hy_mde.continuousOn_y).sub
          (hAc.fun_mul hy_mde.continuousOn_y))
        (hBc.fun_mul hy_mde.continuousOn_y) (Icc 0 t),
      ODE.mdeIntegral_sub_fun d.μ ((continuousOn_const (c := a)).fun_mul hy_mde.continuousOn_y)
        (hAc.fun_mul hy_mde.continuousOn_y) (Icc 0 t),
      show (fun s ↦ a * y s) = a • y from rfl,
      ODE.mdeIntegral_smul_fun d.μ a y (Icc 0 t)]
  have hlin_leb : ∫ s in (0 : ℝ)..t, (a - A s - B s) * y s =
      a * (∫ s in (0 : ℝ)..t, y s) - (∫ s in (0 : ℝ)..t, A s * y s) -
        ∫ s in (0 : ℝ)..t, B s * y s := by
    have h1 := (((continuousOn_const (c := a)).fun_mul hy_mde.continuousOn_y).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have h2 := ((hAc.fun_mul hy_mde.continuousOn_y).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have h3 := ((hBc.fun_mul hy_mde.continuousOn_y).mono
      (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
    have hcongr : ∫ s in (0 : ℝ)..t, (a - A s - B s) * y s =
        ∫ s in (0 : ℝ)..t, (a * y s - A s * y s - B s * y s) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hmde_congr : ODE.mdeIntegral d.μ (fun s ↦ y s * dy s) (Icc 0 t) =
      ODE.mdeIntegral d.μ (fun s ↦ (a - A s - B s) * y s) (Icc 0 t) :=
    ODE.mdeIntegral_congr_Icc d.μ (fun s hs ↦ by rw [hdy_rep s hs]; ring) (Icc 0 t)
  have hleb_congr : ∫ s in (0 : ℝ)..t, dy s * y s =
      ∫ s in (0 : ℝ)..t, (a - A s - B s) * y s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hdy_rep s ⟨hs.1, hs.2.trans ht.2⟩]
  have hdyt := hdy_rep t ht
  dsimp [B] at hlin_leb
  linear_combination (dy t + a - A t - B t) * hdyt + hA_sq + hB_sq + 2 * hAB +
    ξ * hy_sq + 2 * hmde_congr + 2 * hlin_int + 2 * ξ * hleb_congr + 2 * ξ * hlin_leb

/-- **`Lemma cst` (`\mathrm{supp}(\mu) \subset I_1`)**: the limiting measure `\mu`
vanishes on the entire subcritical set `I_0 = \{t \in [0, 1] : y(t)^2 + z(t)^2 < 1\}`. -/
theorem limitingEigenpair_measure_lt_one_eq_zero {r : ℝ} (d : LimitingEigenpair r) :
    d.μ {x : Icc (0 : ℝ) 1 | d.y x.1 ^ 2 + d.z x.1 ^ 2 < 1} = 0 := by
  let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
  let U : Set (Icc (0 : ℝ) 1) := {x : Icc (0 : ℝ) 1 | d.y x.1 ^ 2 + d.z x.1 ^ 2 < 1}
  have hu_c : Continuous (fun x : Icc (0 : ℝ) 1 ↦ d.y x.1 ^ 2 + d.z x.1 ^ 2) :=
    ((d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)).comp_continuous
      continuous_subtype_val fun x ↦ x.2
  have hU_open : IsOpen U := isOpen_lt hu_c continuous_const
  have hU_null : ρ U = 0 := by
    have hcov : ∀ x ∈ U, ∃ V : Set (Icc (0 : ℝ) 1), IsOpen V ∧ x ∈ V ∧ ρ V = 0 := by
      intro x hx
      rcases x.2.1.eq_or_lt with hx0 | hx0
      · obtain ⟨δ, hδ, hμ0⟩ := limitingEigenpair_measure_Ico_zero_eq_zero d
        change d.μ (Subtype.val ⁻¹' Ico 0 δ) = 0 at hμ0
        rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
            (measurable_subtype_coe measurableSet_Ico),
          neg_eq_zero, measureReal_eq_zero_iff] at hμ0
        exact ⟨{w : Icc (0 : ℝ) 1 | w.1 < δ},
          isOpen_lt continuous_subtype_val continuous_const,
          by change x.1 < δ; rw [← hx0]; exact hδ,
          measure_mono_null
            (fun (w : Icc (0 : ℝ) 1) (hw : w.1 < δ) ↦ (⟨w.2.1, hw⟩ : w.1 ∈ Ico 0 δ)) hμ0⟩
      · rcases x.2.2.eq_or_lt with hx1 | hx1
        · obtain ⟨δ, _, hμ0⟩ := limitingEigenpair_measure_Ioc_one_eq_zero d
          change d.μ (Subtype.val ⁻¹' Ioc (1 - δ) 1) = 0 at hμ0
          rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
              (measurable_subtype_coe measurableSet_Ioc),
            neg_eq_zero, measureReal_eq_zero_iff] at hμ0
          exact ⟨{w : Icc (0 : ℝ) 1 | 1 - δ < w.1},
            isOpen_lt continuous_const continuous_subtype_val,
            by change 1 - δ < x.1; rw [hx1]; linarith,
            measure_mono_null
              (fun (w : Icc (0 : ℝ) 1) (hw : 1 - δ < w.1) ↦
                (⟨hw, w.2.2⟩ : w.1 ∈ Ioc (1 - δ) 1)) hμ0⟩
        · obtain ⟨α, β, hαx, hxβ, hsub⟩ :=
            exists_Ioo_lt_one_of_mem_Ioo d ⟨hx0, hx1⟩ hx
          have hμ0 := limitingEigenpair_measure_Ioo_eq_zero_of_lt_one d (hαx.trans hxβ) hsub
          change d.μ (Subtype.val ⁻¹' Ioo α β) = 0 at hμ0
          rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos
              (measurable_subtype_coe measurableSet_Ioo),
            neg_eq_zero, measureReal_eq_zero_iff] at hμ0
          exact ⟨{w : Icc (0 : ℝ) 1 | w.1 ∈ Ioo α β},
            isOpen_Ioo.preimage continuous_subtype_val, ⟨hαx, hxβ⟩, hμ0⟩
    choose V hV_open hxV hV_null using hcov
    obtain ⟨s_sub, hs_sub_cnt, hs_sub_mem, hs_cov⟩ := TopologicalSpace.isOpen_sUnion_countable
      (Set.range (fun x : U ↦ V x.1 x.2)) (by rintro _ ⟨x, rfl⟩; exact hV_open x.1 x.2)
    have hU_sub : U ⊆ ⋃₀ s_sub := fun x hx ↦ by
      rw [hs_cov]; exact mem_sUnion.mpr ⟨V x hx, ⟨⟨x, hx⟩, rfl⟩, hxV x hx⟩
    refine measure_mono_null hU_sub ?_
    rw [measure_sUnion_null_iff hs_sub_cnt]
    intro W hW
    obtain ⟨⟨x, hx⟩, rfl⟩ := hs_sub_mem hW
    exact hV_null x hx
  change d.μ U = 0
  rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hU_open.measurableSet,
    measureReal_def, show ρ U = 0 from hU_null]
  simp

/-- **`Lemma cst` (`\mathrm{supp}(\mu) \subset I_1`)**: for any measurable set `S \subseteq I_0`,
`\mu(\{x \in [0, 1] : x \in S\}) = 0`. -/
theorem limitingEigenpair_measure_eq_zero_of_subset_lt_one {r : ℝ} (d : LimitingEigenpair r)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ {t ∈ Icc (0 : ℝ) 1 | d.y t ^ 2 + d.z t ^ 2 < 1}) :
    d.μ {x : Icc (0 : ℝ) 1 | x.1 ∈ S} = 0 := by
  have hu_c : Continuous (fun x : Icc (0 : ℝ) 1 ↦ d.y x.1 ^ 2 + d.z x.1 ^ 2) :=
    ((d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)).comp_continuous
      continuous_subtype_val fun x ↦ x.2
  exact measure_eq_zero_of_subset d (measurable_subtype_coe hS)
    (isOpen_lt hu_c continuous_const).measurableSet
    (fun x hx ↦ (hsub hx).2) (limitingEigenpair_measure_lt_one_eq_zero d)

/-- **Limiting Hamiltonian conservation**: `y'(t)^2 + z'(t)^2 + \xi y(t)^2 + \eta z(t)^2 =
a^2 + b^2` for all `t \in [0, 1]`. -/
theorem limitingEigenpair_energy_eq_const {r : ℝ} (d : LimitingEigenpair r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    d.dy t ^ 2 + d.dz t ^ 2 + d.ξ * d.y t ^ 2 + d.η * d.z t ^ 2 = d.a ^ 2 + d.b ^ 2 := by
  obtain ⟨hd_ioo, _, _, hdy_c, hdz_c⟩ := limitingEigenpair_hasDerivAt_y_and_z d
  have hy_id := mode_energy_identity d d.hy_bc0 d.hdy0 d.hy_mde (fun s hs ↦ (hd_ioo s hs).1)
    hdy_c ht
  have hz_id := mode_energy_identity d d.hz_bc0 d.hdz0 d.hz_mde (fun s hs ↦ (hd_ioo s hs).2)
    hdz_c ht
  let f : ℝ → ℝ := fun s ↦ d.y s * d.dy s + d.z s * d.dz s
  have hsum_mde : ODE.mdeIntegral d.μ f (Icc 0 t) = 0 := by
    rw [mdeIntegral_eq_neg_integral_negPart d.hμ_nonpos, neg_eq_zero]
    let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
    let u : ℝ → ℝ := fun s ↦ d.y s ^ 2 + d.z s ^ 2
    have hU_m : MeasurableSet {x : Icc (0 : ℝ) 1 | u x.1 < 1} :=
      (isOpen_lt
        (((d.hy_mde.continuousOn_y.pow 2).add (d.hz_mde.continuousOn_y.pow 2)).comp_continuous
          continuous_subtype_val fun x ↦ x.2)
        continuous_const).measurableSet
    have hU_null : ρ {x : Icc (0 : ℝ) 1 | u x.1 < 1} = 0 := by
      have h0 := limitingEigenpair_measure_lt_one_eq_zero d
      change d.μ {x : Icc (0 : ℝ) 1 | u x.1 < 1} = 0 at h0
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hU_m,
        neg_eq_zero, measureReal_eq_zero_iff] at h0
      exact h0
    have hU_compl : ρ {x : Icc (0 : ℝ) 1 | ¬(1 ≤ u x.1)} = 0 := by
      simpa only [not_le] using hU_null
    have hf_ae : (fun x : Icc (0 : ℝ) 1 ↦ f x.1) =ᵐ[
        ρ.restrict {x : Icc (0 : ℝ) 1 | x.1 ∈ Icc 0 t}] 0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_iff.mpr hU_compl] with x hx
      dsimp only [Pi.zero_apply]
      have hu_eq1 : u x.1 = 1 := le_antisymm (d.hu_le x.1 x.2) hx
      have hx_ioo : x.1 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne x.2.1 ?_, lt_of_le_of_ne x.2.2 ?_⟩
        · intro h0; rw [← h0] at hu_eq1; simp [u, d.hy_bc0, d.hz_bc0] at hu_eq1
        · intro h1; rw [h1] at hu_eq1; simp [u, d.hy_bc1, d.hz_bc1] at hu_eq1
      have hu_deriv : HasDerivAt u (2 * f x.1) x.1 :=
        (((hd_ioo x.1 hx_ioo).1.pow 2).add ((hd_ioo x.1 hx_ioo).2.pow 2)).congr_deriv
          (by dsimp [f]; norm_num; ring)
      have hloc_max : IsLocalMax u x.1 := by
        filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with s hs
        rw [hu_eq1]; exact d.hu_le s hs
      have h0 := hloc_max.hasDerivAt_eq_zero hu_deriv
      linarith
    exact integral_eq_zero_of_ae hf_ae
  have hmde_split : ODE.mdeIntegral d.μ f (Icc 0 t) =
      ODE.mdeIntegral d.μ (fun s ↦ d.y s * d.dy s) (Icc 0 t) +
        ODE.mdeIntegral d.μ (fun s ↦ d.z s * d.dz s) (Icc 0 t) :=
    ODE.mdeIntegral_add_fun d.μ (d.hy_mde.continuousOn_y.mul hdy_c)
      (d.hz_mde.continuousOn_y.mul hdz_c) (Icc 0 t)
  rw [hmde_split] at hsum_mde
  linear_combination hy_id + hz_id - 2 * hsum_mde

/-! ### 3. Piecewise Smooth `L^1` Maximizer (`Lemma mu`, `Lemma max1`) -/

private lemma hasDerivAt_of_contDiffOn_second_ode {y dy : ℝ → ℝ} {α β lam t : ℝ}
    (ht : t ∈ Ioo α β) (hy_inf : ContDiffOn ℝ ∞ y (Ioo α β))
    (hdy : ∀ s ∈ Ioo α β, HasDerivAt y (dy s) s)
    (hode : deriv (deriv y) t + lam * y t = 0) :
    HasDerivAt dy (-lam * y t) t := by
  have hdy_eq : deriv y =ᶠ[𝓝 t] dy := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hdy s hs).deriv
  have hd1 : ContDiffOn ℝ 1 (deriv y) (Ioo α β) :=
    (contDiffOn_infty.mp hy_inf 2).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv2 : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
    ((hd1.differentiableOn one_ne_zero t ht).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  exact (hderiv2.congr_deriv (by linarith)).congr_of_eventuallyEq hdy_eq.symm

private lemma exists_cell_of_ne_partition {m : ℕ} {t : Fin (m + 1) → ℝ}
    {s : ℝ} (hs0 : t 0 < s) (hsm : s < t (Fin.last m)) (hne : ∀ k : Fin (m + 1), t k ≠ s) :
    ∃ j : Fin m, t j.castSucc < s ∧ s < t j.succ := by
  have hrec : ∀ (n : ℕ) (hn : n ≤ m), s < t ⟨n, Nat.lt_succ_of_le hn⟩ →
      ∃ j : Fin m, t j.castSucc < s ∧ s < t j.succ := by
    intro n
    induction n with
    | zero => intro _ hlt; exfalso; exact not_lt.mpr hs0.le hlt
    | succ n ih =>
      intro hn hlt
      by_cases hgt : t ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ < s
      · exact ⟨⟨n, hn⟩, hgt, hlt⟩
      · exact ih (Nat.le_of_succ_le hn) (lt_of_le_of_ne (not_lt.mp hgt) (hne _).symm)
  exact hrec m le_rfl hsm

/-- **`Lemma mu` and `Lemma max1`**: every `LimitingEigenpair r` induces a `LimitingMaximizer r`
sharing the same limiting measure `\mu = radonMeasureOfLp \check{q}`, eigenpair `(y, z)`, and
eigenvalues `(\xi, \eta)`, with zero singular part (`\mu_{\mathrm{cs}} = 0`). -/
theorem exists_limitingMaximizer_of_limitingEigenpair {r : ℝ} (d : LimitingEigenpair r) :
    ∃ M : LimitingMaximizer r, M.μ = d.μ ∧ M.y = d.y ∧ M.z = d.z ∧ M.ξ = d.ξ ∧ M.η = d.η := by
  obtain ⟨hd_ioo, hy_deriv, hz_deriv, hdy_c, hdz_c⟩ := limitingEigenpair_hasDerivAt_y_and_z d
  have hu_zero : d.y 0 ^ 2 + d.z 0 ^ 2 = 0 ∧ d.y 1 ^ 2 + d.z 1 ^ 2 = 0 := by
    simp [d.hy_bc0, d.hz_bc0, d.hy_bc1, d.hz_bc1]
  have hy_ode_lt : ∀ t ∈ Ioo (0 : ℝ) 1, d.y t ^ 2 + d.z t ^ 2 < 1 →
      HasDerivAt d.dy (-d.ξ * d.y t) t := fun t ht hlt ↦ by
    obtain ⟨α, β, hαt, htβ, hsub⟩ := exists_Ioo_lt_one_of_mem_Ioo d ht hlt
    have hsub_01 := Ioo_subset_Ioo_zero_one_of_subset_Icc hsub
    obtain ⟨_, _, _, hy_inf, _, hy_ode2, _⟩ :=
      limitingEigenpair_smooth_ode_on_Ioo_lt_one d (hαt.trans htβ) hsub
    exact hasDerivAt_of_contDiffOn_second_ode ⟨hαt, htβ⟩ hy_inf
      (fun s hs ↦ (hd_ioo s (hsub_01 hs)).1) (hy_ode2 t ⟨hαt, htβ⟩)
  have hz_ode_lt : ∀ t ∈ Ioo (0 : ℝ) 1, d.y t ^ 2 + d.z t ^ 2 < 1 →
      HasDerivAt d.dz (-d.η * d.z t) t := fun t ht hlt ↦ by
    obtain ⟨α, β, hαt, htβ, hsub⟩ := exists_Ioo_lt_one_of_mem_Ioo d ht hlt
    have hsub_01 := Ioo_subset_Ioo_zero_one_of_subset_Icc hsub
    obtain ⟨_, _, _, _, hz_inf, _, hz_ode2⟩ :=
      limitingEigenpair_smooth_ode_on_Ioo_lt_one d (hαt.trans htβ) hsub
    exact hasDerivAt_of_contDiffOn_second_ode ⟨hαt, htβ⟩ hz_inf
      (fun s hs ↦ (hd_ioo s (hsub_01 hs)).2) (hz_ode2 t ⟨hαt, htβ⟩)
  let qCont : ℝ → ℝ := fun t ↦
    if d.y (Set.projIcc 0 1 zero_le_one t) ^ 2 + d.z (Set.projIcc 0 1 zero_le_one t) ^ 2 < 1 then 0
    else d.a ^ 2 + d.b ^ 2 - 2 * d.η +
      2 * (d.η - d.ξ) * d.y (Set.projIcc 0 1 zero_le_one t) ^ 2
  have hqCont_def : ∀ t ∈ Icc (0 : ℝ) 1,
      qCont t = if d.y t ^ 2 + d.z t ^ 2 < 1 then 0
        else d.a ^ 2 + d.b ^ 2 - 2 * d.η + 2 * (d.η - d.ξ) * d.y t ^ 2 := fun t ht ↦ by
    simp [qCont, Set.projIcc_of_mem zero_le_one ht]
  obtain ⟨_, m, t, hm_pos, ht_mono, ht0, htm, hpart0⟩ :=
    piecewise_contDiffOn_partition_of_criticalLimit (a := d.a) (b := d.b) (q := qCont)
      d.hξ_pos d.hξη hy_deriv hz_deriv hdy_c hdz_c d.hy_pos d.hu_le hu_zero
      (fun _ hs ↦ limitingEigenpair_energy_eq_const d hs) hy_ode_lt hz_ode_lt
      (fun s hs hlt ↦ by rw [hqCont_def s hs, ite_eq_left_iff.mpr fun h ↦ absurd hlt h])
      (fun s hs ↦ by
        obtain ⟨U, hU_sub, hU_open, hsU⟩ := mem_interior.mp hs
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open s hsU
        have hIoo_sub : Ioo (s - δ) (s + δ) ⊆ {r ∈ Icc (0 : ℝ) 1 | d.y r ^ 2 + d.z r ^ 2 = 1} :=
          fun r hr ↦ hU_sub (hδ_ball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hr.1, hr.2]))
        have hs_mem : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
        have hsIcc := (hIoo_sub hs_mem).1
        have hu1 := (hIoo_sub hs_mem).2
        have hnot_lt : ¬(d.y s ^ 2 + d.z s ^ 2 < 1) := by linarith
        have hq_val : qCont s = (1 / 2) * (2 * (d.a ^ 2 + d.b ^ 2) - 4 * d.ξ * d.y s ^ 2 -
            4 * d.η * d.z s ^ 2) := by
          rw [hqCont_def s hsIcc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
          linear_combination 2 * d.η * hu1
        have hq_np :=
          (limitingEigenpair_smooth_nls_on_Ioo_eq_one d (by linarith) hIoo_sub).2.2.2.2.2.2 s
            hs_mem
        refine ⟨hq_val, ?_⟩
        rw [hqCont_def s hsIcc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
        exact hq_np)
      (fun α β hαβ hsub ↦
        ⟨(limitingEigenpair_smooth_nls_on_Ioo_eq_one d hαβ (hsub.trans interior_subset)).2.2.2.1,
         (limitingEigenpair_smooth_nls_on_Ioo_eq_one d hαβ
            (hsub.trans interior_subset)).2.2.2.2.1⟩)
  have hpart : ∀ j : Fin m, ContDiffOn ℝ ∞ qCont (Ioo (t j.castSucc) (t j.succ)) ∧
      ((∀ s ∈ Ioo (t j.castSucc) (t j.succ), d.y s ^ 2 + d.z s ^ 2 < 1 ∧ qCont s = 0) ∨
        (Ioo (t j.castSucc) (t j.succ) ⊆ interior {s ∈ Icc (0 : ℝ) 1 | d.y s ^ 2 + d.z s ^ 2 = 1} ∧
          ∀ s ∈ Ioo (t j.castSucc) (t j.succ),
            qCont s = d.a ^ 2 + d.b ^ 2 - 2 * d.η + 2 * (d.η - d.ξ) * d.y s ^ 2 ∧
              qCont s ≤ 0)) := fun j ↦ by
    refine ⟨(hpart0 j).1, ?_⟩
    rcases (hpart0 j).2 with hI0 | ⟨hI1_int, hI1_q⟩
    · exact Or.inl hI0
    · refine Or.inr ⟨hI1_int, fun s hs ↦ ⟨?_, (hI1_q s hs).2⟩⟩
      have hu1 : d.y s ^ 2 + d.z s ^ 2 = 1 := (interior_subset (hI1_int hs)).2
      have h1 := (hI1_q s hs).1
      dsimp only at h1
      linear_combination h1 - 2 * d.η * hu1
  have hy_proj_c : Continuous (fun s : ℝ ↦ d.y (Set.projIcc 0 1 zero_le_one s)) :=
    d.hy_mde.continuousOn_y.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ Subtype.coe_prop (Set.projIcc 0 1 zero_le_one s)
  have hz_proj_c : Continuous (fun s : ℝ ↦ d.z (Set.projIcc 0 1 zero_le_one s)) :=
    d.hz_mde.continuousOn_y.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ Subtype.coe_prop (Set.projIcc 0 1 zero_le_one s)
  have hqCont_meas : Measurable qCont :=
    Measurable.ite (measurableSet_lt ((hy_proj_c.measurable.pow_const 2).add
      (hz_proj_c.measurable.pow_const 2)) measurable_const) measurable_const
      (measurable_const.add (measurable_const.mul (hy_proj_c.measurable.pow_const 2)))
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn d.hy_mde.continuousOn_y
  let Bq : ℝ := |d.a ^ 2 + d.b ^ 2 - 2 * d.η| + 2 * |d.η - d.ξ| * (max My 0) ^ 2 + 1
  have hqCont_bd : ∀ s : ℝ, |qCont s| ≤ Bq := fun s ↦ by
    dsimp [qCont]; split_ifs
    · simp only [abs_zero]; positivity
    · have hy_bd : |d.y (Set.projIcc 0 1 zero_le_one s)| ≤ max My 0 :=
        (Real.norm_eq_abs _ ▸ hMy _ (Subtype.coe_prop (Set.projIcc 0 1 zero_le_one s))).trans
          (le_max_left _ _)
      calc |d.a ^ 2 + d.b ^ 2 - 2 * d.η +
            2 * (d.η - d.ξ) * d.y (Set.projIcc 0 1 zero_le_one s) ^ 2|
          ≤ |d.a ^ 2 + d.b ^ 2 - 2 * d.η| +
              |2 * (d.η - d.ξ) * d.y (Set.projIcc 0 1 zero_le_one s) ^ 2| := abs_add_le _ _
        _ = |d.a ^ 2 + d.b ^ 2 - 2 * d.η| +
              2 * |d.η - d.ξ| * |d.y (Set.projIcc 0 1 zero_le_one s)| ^ 2 := by
            have h2 : |2 * (d.η - d.ξ) * d.y (Set.projIcc 0 1 zero_le_one s) ^ 2| =
                2 * |d.η - d.ξ| * |d.y (Set.projIcc 0 1 zero_le_one s)| ^ 2 := by
              rw [abs_mul, abs_mul, abs_pow, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            rw [h2]
        _ ≤ |d.a ^ 2 + d.b ^ 2 - 2 * d.η| + 2 * |d.η - d.ξ| * (max My 0) ^ 2 := by gcongr
        _ ≤ Bq := by dsimp [Bq]; linarith
  have hqCont_int : IntegrableOn qCont (Icc (0 : ℝ) 1) volume :=
    Integrable.mono' (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := Bq))
      hqCont_meas.aestronglyMeasurable (ae_of_all _ hqCont_bd)
  let q : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    (memLp_one_iff_integrable.mpr hqCont_int).toLp qCont
  have hq_ae : (q : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] qCont :=
    MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hqCont_int)
  have ht_mem : ∀ k : Fin (m + 1), t k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨ht0 ▸ ht_mono.monotone (Fin.zero_le k), htm ▸ ht_mono.monotone (Fin.le_last k)⟩
  have hμ_eq : d.μ = radonMeasureOfLp q := by
    ext S hS
    change d.μ S = (radonMeasureOfLp q) S
    rw [radonMeasureOfLp_apply q hS,
      setIntegral_congr_ae (MeasurableSet.subtype_image measurableSet_Icc hS)
        (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
          (Subtype.coe_image_subset (Icc (0 : ℝ) 1) S) hq_ae))]
    let E_pts : Set (Icc (0 : ℝ) 1) := Set.range fun k : Fin (m + 1) ↦ ⟨t k, ht_mem k⟩
    let Cell : Fin m → Set (Icc (0 : ℝ) 1) := fun j ↦
      {x : Icc (0 : ℝ) 1 | x.1 ∈ Ioo (t j.castSucc) (t j.succ)}
    have huniv_split : (univ : Set (Icc (0 : ℝ) 1)) = E_pts ∪ ⋃ j : Fin m, Cell j := by
      ext x; simp only [mem_univ, true_iff, mem_union, mem_iUnion, Cell, mem_ofPred_eq]
      by_cases hex : ∃ k : Fin (m + 1), (⟨t k, ht_mem k⟩ : Icc (0 : ℝ) 1) = x
      · exact Or.inl hex
      · right
        have hnot_eq : ∀ k : Fin (m + 1), t k ≠ x.1 := fun k hk ↦ hex ⟨k, Subtype.ext hk⟩
        exact exists_cell_of_ne_partition
          (lt_of_le_of_ne (by linarith [ht0, x.2.1]) (hnot_eq 0))
          (lt_of_le_of_ne (by linarith [htm, x.2.2]) (hnot_eq (Fin.last m)).symm) hnot_eq
    have hE_μ : ∀ T : Set (Icc (0 : ℝ) 1), T ⊆ E_pts → d.μ T = 0 := by
      intro T hT
      have hT_fin : T.Finite := (Set.finite_range _).subset hT
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hT_fin.measurableSet,
        neg_eq_zero, measureReal_eq_zero_iff]
      have hsub_u : E_pts ⊆ ⋃ k : Fin (m + 1), ({⟨t k, ht_mem k⟩} : Set (Icc (0 : ℝ) 1)) := by
        rintro _ ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, rfl⟩
      refine measure_mono_null (hT.trans hsub_u) (measure_iUnion_null fun k ↦ ?_)
      have h1 := limitingEigenpair_no_atoms d ⟨t k, ht_mem k⟩
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (measurableSet_singleton _),
        neg_eq_zero, measureReal_eq_zero_iff] at h1
      exact h1
    have hE_int : ∀ T : Set (Icc (0 : ℝ) 1), T ⊆ E_pts →
        ∫ s in Subtype.val '' T, qCont s = 0 := fun T hT ↦
      setIntegral_measure_zero _ ((((Set.finite_range _).subset hT).image _).measure_zero volume)
    have hCell_eq : ∀ j : Fin m,
        d.μ (S ∩ Cell j) = ∫ s in Subtype.val '' (S ∩ Cell j), qCont s := by
      intro j
      have hS_cell : S ∩ Cell j = {x : Icc (0 : ℝ) 1 | x.1 ∈ Subtype.val '' (S ∩ Cell j)} := by
        ext x; simp [Subtype.val_injective.eq_iff]
      have hmeas_img : MeasurableSet (Subtype.val '' (S ∩ Cell j)) :=
        MeasurableSet.subtype_image measurableSet_Icc
          (hS.inter (isOpen_Ioo.preimage continuous_subtype_val).measurableSet)
      have hsub_img : Subtype.val '' (S ∩ Cell j) ⊆ Ioo (t j.castSucc) (t j.succ) := by
        rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      have hlt_j : t j.castSucc < t j.succ := ht_mono (by simp [Fin.lt_def])
      rcases (hpart j).2 with hI0 | ⟨hI1_int, hI1_q⟩
      · have hI0_sub : Ioo (t j.castSucc) (t j.succ) ⊆
            {s ∈ Icc (0 : ℝ) 1 | d.y s ^ 2 + d.z s ^ 2 < 1} := fun s hs ↦
          ⟨⟨ht0 ▸ (ht_mono.monotone (Fin.zero_le _)).trans hs.1.le,
            hs.2.le.trans ((ht_mono.monotone (Fin.le_last _)).trans htm.le)⟩, (hI0 s hs).1⟩
        conv_lhs => rw [hS_cell]
        rw [(limitingEigenpair_smooth_ode_on_Ioo_lt_one d hlt_j hI0_sub).1 _ hmeas_img hsub_img]
        symm; exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ (hI0 s (hsub_img hs)).2
      · conv_lhs => rw [hS_cell]
        rw [(limitingEigenpair_smooth_nls_on_Ioo_eq_one d hlt_j
          (hI1_int.trans interior_subset)).1 _ hmeas_img hsub_img]
        exact setIntegral_congr_fun hmeas_img fun s hs ↦ (hI1_q s (hsub_img hs)).1.symm
    let ρ := d.μ.toSignedMeasure.toJordanDecomposition.negPart
    have hS_split : S = (S ∩ E_pts) ∪ ⋃ j : Fin m, (S ∩ Cell j) := by
      calc S = S ∩ univ := (inter_univ S).symm
        _ = S ∩ (E_pts ∪ ⋃ j : Fin m, Cell j) := by rw [huniv_split]
        _ = (S ∩ E_pts) ∪ ⋃ j : Fin m, (S ∩ Cell j) := by
            rw [inter_union_distrib_left, inter_iUnion]
    have hdisj_EC : Disjoint (S ∩ E_pts) (⋃ j : Fin m, (S ∩ Cell j)) := by
      rw [Set.disjoint_left]; rintro x ⟨_, ⟨k, rfl⟩⟩ hxC
      simp only [mem_iUnion, mem_inter_iff, Cell, mem_ofPred_eq] at hxC
      obtain ⟨j, _, h1, h2⟩ := hxC
      exact absurd (ht_mono.lt_iff_lt.mp h1)
        (not_lt.mpr (Nat.le_of_lt_succ (ht_mono.lt_iff_lt.mp h2)))
    have hdisj_CC : Pairwise fun i j : Fin m ↦ Disjoint (S ∩ Cell i) (S ∩ Cell j) := by
      have haux : ∀ (i j : Fin m), i < j → Disjoint (S ∩ Cell i) (S ∩ Cell j) :=
        fun i j hlt ↦ by
          rw [Set.disjoint_left]; rintro x ⟨_, hxi⟩ ⟨_, hxj⟩
          dsimp only [Cell, mem_ofPred_eq, mem_Ioo] at hxi hxj
          have hle : t i.succ ≤ t j.castSucc := ht_mono.monotone (Nat.succ_le_of_lt hlt)
          linarith [hxi.2, hxj.1]
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact haux i j hlt
      · exact absurd rfl hij
      · exact (haux j i hgt).symm
    have hmeas_E : MeasurableSet (S ∩ E_pts) := hS.inter ((Set.finite_range _).measurableSet)
    have hmeas_C : ∀ j : Fin m, MeasurableSet (S ∩ Cell j) := fun j ↦
      hS.inter (isOpen_Ioo.preimage continuous_subtype_val).measurableSet
    have hρ_split : ρ S = ρ (S ∩ E_pts) + ∑ j : Fin m, ρ (S ∩ Cell j) := by
      have hbiU : (⋃ j : Fin m, (S ∩ Cell j)) =
          ⋃ j ∈ (Finset.univ : Finset (Fin m)), (S ∩ Cell j) := by simp
      conv_lhs => rw [hS_split]
      rw [measure_union hdisj_EC (MeasurableSet.iUnion hmeas_C), hbiU,
        measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_CC hij) (fun j _ ↦ hmeas_C j)]
    have hρ_ne_top : ∀ A : Set (Icc (0 : ℝ) 1), ρ A ≠ ⊤ := fun A ↦ measure_ne_top ρ A
    have hμ_lhs : d.μ S = d.μ (S ∩ E_pts) + ∑ j : Fin m, d.μ (S ∩ Cell j) := by
      rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hS,
        measureReal_def, hρ_split, ENNReal.toReal_add (hρ_ne_top _)
          (ENNReal.sum_ne_top.mpr fun j _ ↦ hρ_ne_top _),
        ENNReal.toReal_sum (fun j _ ↦ hρ_ne_top _), neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos hmeas_E, measureReal_def]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [radonMeasure_nonpos_eq_neg_negPart d.hμ_nonpos (hmeas_C j), measureReal_def]
    have himg_split : Subtype.val '' S =
        (Subtype.val '' (S ∩ E_pts)) ∪ ⋃ j : Fin m, (Subtype.val '' (S ∩ Cell j)) := by
      rw [← image_iUnion, ← image_union, ← hS_split]
    have himg_disj_EC : Disjoint (Subtype.val '' (S ∩ E_pts))
        (⋃ j : Fin m, (Subtype.val '' (S ∩ Cell j))) := by
      rw [← image_iUnion, Set.disjoint_left]
      rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy1, hxy⟩
      obtain rfl := Subtype.ext hxy.symm
      exact Set.disjoint_left.mp hdisj_EC hx1 hy1
    have himg_disj_CC : Pairwise fun i j : Fin m ↦
        Disjoint (Subtype.val '' (S ∩ Cell i)) (Subtype.val '' (S ∩ Cell j)) := fun i j hij ↦ by
      dsimp only
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy1, hxy⟩
      obtain rfl := Subtype.ext hxy.symm
      exact Set.disjoint_left.mp (hdisj_CC hij) hx1 hy1
    have hq_int_s : ∀ A : Set (Icc (0 : ℝ) 1), IntegrableOn qCont (Subtype.val '' A) volume :=
      fun A ↦ hqCont_int.mono_set (Subtype.coe_image_subset (Icc (0 : ℝ) 1) A)
    have hint_rhs : ∫ s in Subtype.val '' S, qCont s =
        (∫ s in Subtype.val '' (S ∩ E_pts), qCont s) +
          ∑ j : Fin m, ∫ s in Subtype.val '' (S ∩ Cell j), qCont s := by
      have hbiU_img : (⋃ j : Fin m, (Subtype.val '' (S ∩ Cell j))) =
          ⋃ j ∈ (Finset.univ : Finset (Fin m)), (Subtype.val '' (S ∩ Cell j)) := by simp
      rw [himg_split, setIntegral_union himg_disj_EC
        (MeasurableSet.iUnion fun j ↦ MeasurableSet.subtype_image measurableSet_Icc (hmeas_C j))
        (hq_int_s _)
        (hqCont_int.mono_set (iUnion_subset fun j ↦ Subtype.coe_image_subset (Icc (0 : ℝ) 1) _)),
        hbiU_img,
        MeasureTheory.integral_biUnion_finset Finset.univ
          (fun j _ ↦ MeasurableSet.subtype_image measurableSet_Icc (hmeas_C j))
          (fun i _ j _ hij ↦ himg_disj_CC hij)
          (fun j _ ↦ hq_int_s _)]
    rw [hμ_lhs, hint_rhs, hE_μ _ inter_subset_right, hE_int _ inter_subset_right,
      zero_add, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ hCell_eq j
  have hq_nonpos : (q : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hnull_pts : volume.restrict (Icc (0 : ℝ) 1)
        (Set.range (fun k : Fin (m + 1) ↦ t k)) = 0 := by
      rw [Measure.restrict_apply ((Set.finite_range _).measurableSet)]
      exact measure_mono_null inter_subset_left
        ((Set.finite_range (fun k : Fin (m + 1) ↦ t k)).measure_zero volume)
    filter_upwards [hq_ae, ae_restrict_mem measurableSet_Icc,
      compl_mem_ae_iff.mpr hnull_pts] with s hq_s hsIcc hs_not_pt
    rw [hq_s, Pi.zero_apply]
    have hnot_eq : ∀ k : Fin (m + 1), t k ≠ s := fun k hk ↦ hs_not_pt ⟨k, hk⟩
    obtain ⟨j, hj1, hj2⟩ := exists_cell_of_ne_partition
      (lt_of_le_of_ne (by linarith [ht0, hsIcc.1]) (hnot_eq 0))
      (lt_of_le_of_ne (by linarith [htm, hsIcc.2]) (hnot_eq (Fin.last m)).symm) hnot_eq
    rcases (hpart j).2 with hI0 | ⟨_, hI1⟩
    · exact le_of_eq (hI0 s ⟨hj1, hj2⟩).2
    · exact (hI1 s ⟨hj1, hj2⟩).2
  have hq_sph : q ∈ lpSphere 1 r := by
    rw [mem_lpSphere_iff, ← norm_radonMeasureOfLp_one q, ← hμ_eq, d.hμ_norm]
  have hq_max : potEigSum q = maxEigSumL1 r := by
    have hlim1 : Tendsto (fun k ↦ potEigSum (d.cSeq k).q) atTop (𝓝 (potEigSum q)) := by
      have heq_fn : (fun k ↦ potEigSum (d.cSeq k).q) =
          fun k ↦ (d.cSeq k).ξ + (d.cSeq k).η := by
        ext k
        have _ : Fact (1 ≤ ENNReal.ofReal (seqExp (d.φ k))) :=
          ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (d.φ k)).le⟩
        rw [potEigSum_of_one_le, mdeEigSum_def, (d.cSeq k).hξ_eq, (d.cSeq k).hη_eq]
      rw [heq_fn, potEigSum_of_one_le, ← hμ_eq, mdeEigSum_def, ← d.hξ_eq, ← d.hη_eq]
      exact d.hξ_lim.add d.hη_lim
    have hlim2 : Tendsto (fun k ↦ potEigSum (d.cSeq k).q) atTop (𝓝 (maxEigSumL1 r)) := by
      have heq_fn : (fun k ↦ potEigSum (d.cSeq k).q) =
          fun k ↦ maxEigSumLp (ENNReal.ofReal (seqExp (d.φ k))) r := by
        ext k; exact (d.cSeq k).hq_max
      rw [heq_fn]
      exact (tendsto_maxEigSumLp_ofReal_nhdsGT_one d.hr).comp
        (tendsto_seqExp_nhdsGT_one.comp d.hφ.tendsto_atTop)
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨{
    hr := d.hr, q := q, qCont := qCont, μ := d.μ, hμ_eq := hμ_eq,
    hμ_no_atoms := limitingEigenpair_no_atoms d, hq_nonpos := hq_nonpos,
    hq_sph := hq_sph, hq_max := hq_max, hq_ae := hq_ae,
    y := d.y, z := d.z, dy := d.dy, dz := d.dz, ξ := d.ξ, η := d.η,
    a := d.a, b := d.b, τ := d.τ,
    hξ_eq := d.hξ_eq, hη_eq := d.hη_eq, hξ_pos := d.hξ_pos, hξη := d.hξη,
    ha_pos := d.ha_pos, hb_pos := d.hb_pos,
    hy_bc0 := d.hy_bc0, hy_bc1 := d.hy_bc1, hdy0 := d.hdy0,
    hz_bc0 := d.hz_bc0, hz_bc1 := d.hz_bc1, hdz0 := d.hdz0,
    hy_deriv := hy_deriv, hz_deriv := hz_deriv, hdy_cont := hdy_c, hdz_cont := hdz_c,
    hy_mde := d.hy_mde, hz_mde := d.hz_mde, hy_pos := d.hy_pos,
    hτ_mem := d.hτ_mem, hz_τ := d.hz_τ, hz_pos := d.hz_pos, hz_neg := d.hz_neg,
    hl2_eq := d.hl2_eq, hu_le := d.hu_le, hsup_u := d.hsup_u,
    hmde_u := d.hmde_u, hμ_norm := d.hμ_norm,
    henergy := fun _ hs ↦ limitingEigenpair_energy_eq_const d hs,
    hq_formula := hqCont_def,
    hI0_ode := fun hαβ hsub ↦ by
      obtain ⟨h1, _, _, h4, h5, h6, h7⟩ :=
        limitingEigenpair_smooth_ode_on_Ioo_lt_one d hαβ hsub
      exact ⟨h1, h4, h5, h6, h7⟩,
    hI1_nls := fun hαβ hsub ↦ by
      obtain ⟨h1, _, _, h4, h5, h6, h7⟩ :=
        limitingEigenpair_smooth_nls_on_Ioo_eq_one d hαβ hsub
      exact ⟨h1, h4, h5, h6, h7⟩,
    m := m, t := t, hm_pos := hm_pos, ht_mono := ht_mono, ht0 := ht0, htm := htm, hpart := hpart
  }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Unconditional existence of a limiting `L^1([0, 1])` maximizer** (`Section 3`,
`Lemma max1`, lines 931–950) for every `r > 0`. -/
theorem exists_limitingMaximizer {r : ℝ} (hr : 0 < r) : Nonempty (LimitingMaximizer r) := by
  obtain ⟨M, _⟩ := exists_limitingMaximizer_of_limitingEigenpair (limitingEigenpairOf hr)
  exact ⟨M⟩

/-- Canonical choice of a `LimitingMaximizer r` for `r > 0`. -/
def limitingMaximizerOf {r : ℝ} (hr : 0 < r) : LimitingMaximizer r :=
  Classical.choice (exists_limitingMaximizer hr)

/-- Concrete witness at `r = 1` instantiating `exists_limitingMaximizer`. -/
theorem exists_limitingMaximizer_one :
    ∃ M : LimitingMaximizer 1, M.q ∈ lpSphere 1 1 ∧ potEigSum M.q = maxEigSumL1 1 ∧
      0 < M.m ∧ 0 < M.ξ ∧ M.ξ < M.η := by
  let M := limitingMaximizerOf zero_lt_one
  exact ⟨M, M.hq_sph, M.hq_max, M.hm_pos, M.hξ_pos, M.hξη⟩

/-- Pointwise non-positivity `\check{q}(t) \le 0` for all `t \in [0, 1]` (`Lemma mu`, `Lemma max1`,
`sum-max-v1.tex`, lines 910, 932). -/
theorem limitingMaximizer_qCont_nonpos {r : ℝ} (M : LimitingMaximizer r) :
    ∀ t ∈ Icc (0 : ℝ) 1, M.qCont t ≤ 0 := by
  intro t ht
  rw [M.hq_formula t ht]
  by_cases hlt : M.y t ^ 2 + M.z t ^ 2 < 1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hu1 : M.y t ^ 2 + M.z t ^ 2 = 1 := le_antisymm (M.hu_le t ht) (not_lt.mp hlt)
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h0 ↦ ?_, lt_of_le_of_ne ht.2 fun h1 ↦ ?_⟩
      · rw [← h0, M.hy_bc0, M.hz_bc0] at hu1; norm_num at hu1
      · rw [h1, M.hy_bc1, M.hz_bc1] at hu1; norm_num at hu1
    by_cases hex_cell : ∃ j : Fin M.m, t ∈ Ioo (M.t j.castSucc) (M.t j.succ)
    · obtain ⟨j, hj⟩ := hex_cell
      rcases (M.hpart j).2 with hI0 | ⟨_, hI1⟩
      · exfalso; linarith [(hI0 t hj).1, hu1]
      · have hq_eq : M.qCont t =
            M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y t ^ 2 := by
          rw [M.hq_formula t ht, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        linarith [(hI1 t hj).1, (hI1 t hj).2, hq_eq]
    · have hex_node : ∃ k : Fin (M.m + 1), M.t k = t := by
        by_contra! hne
        exact hex_cell (exists_cell_of_ne_partition
          (by linarith [M.ht0, ht_ioo.1]) (by linarith [M.htm, ht_ioo.2]) hne)
      obtain ⟨k, hk⟩ := hex_node
      have hk_lt : k.1 < M.m := by
        have hk_last : k < Fin.last M.m :=
          M.ht_mono.lt_iff_lt.mp (by rw [hk, M.htm]; exact ht_ioo.2)
        exact hk_last
      let j_R : Fin M.m := ⟨k.1, hk_lt⟩
      have hcast : M.t j_R.castSucc = t := by
        have : j_R.castSucc = k := Fin.ext rfl
        rw [this, hk]
      have ht_lt_succ : t < M.t j_R.succ := by
        rw [← hcast]
        exact M.ht_mono Fin.castSucc_lt_succ
      have hsucc_le_one : M.t j_R.succ ≤ 1 := by
        calc M.t j_R.succ ≤ M.t (Fin.last M.m) := M.ht_mono.monotone (Fin.le_last _)
          _ = 1 := M.htm
      have hy_c : ContinuousOn M.y (Icc (0 : ℝ) 1) :=
        fun s hs ↦ (M.hy_deriv s hs).continuousWithinAt
      have hz_c : ContinuousOn M.z (Icc (0 : ℝ) 1) :=
        fun s hs ↦ (M.hz_deriv s hs).continuousWithinAt
      rcases (M.hpart j_R).2 with hI0 | ⟨_, hI1_q⟩
      · have hsub_I0 :
            Ioo t (M.t j_R.succ) ⊆ {s ∈ Icc (0 : ℝ) 1 | M.y s ^ 2 + M.z s ^ 2 < 1} :=
          fun s hs ↦ ⟨⟨ht.1.trans hs.1.le, hs.2.le.trans hsucc_le_one⟩,
            (hI0 s (hcast ▸ hs)).1⟩
        have hsub_01 : Ioo t (M.t j_R.succ) ⊆ Ioo (0 : ℝ) 1 :=
          fun s hs ↦ ⟨ht_ioo.1.trans hs.1, hs.2.trans_le hsucc_le_one⟩
        obtain ⟨_, hy_inf, hz_inf, hy_ode2, hz_ode2⟩ := M.hI0_ode ht_lt_succ hsub_I0
        have hdy_ode : ∀ s ∈ Ioo t (M.t j_R.succ), HasDerivAt M.dy (-M.ξ * M.y s) s :=
          fun s hs ↦ hasDerivAt_of_contDiffOn_second_ode hs hy_inf
            (fun r hr ↦ have hr01 := hsub_01 hr
              (M.hy_deriv r (Ioo_subset_Icc_self hr01)).hasDerivAt (Icc_mem_nhds hr01.1 hr01.2))
            (hy_ode2 s hs)
        have hdz_ode : ∀ s ∈ Ioo t (M.t j_R.succ), HasDerivAt M.dz (-M.η * M.z s) s :=
          fun s hs ↦ hasDerivAt_of_contDiffOn_second_ode hs hz_inf
            (fun r hr ↦ have hr01 := hsub_01 hr
              (M.hz_deriv r (Ioo_subset_Icc_self hr01)).hasDerivAt (Icc_mem_nhds hr01.1 hr01.2))
            (hz_ode2 s hs)
        let u : ℝ → ℝ := fun s ↦ M.y s ^ 2 + M.z s ^ 2
        let u' : ℝ → ℝ := fun s ↦ 2 * M.y s * M.dy s + 2 * M.z s * M.dz s
        let h : ℝ → ℝ :=
          fun s ↦ 2 * (M.a ^ 2 + M.b ^ 2) - 4 * M.ξ * M.y s ^ 2 - 4 * M.η * M.z s ^ 2
        have hu't : u' t = 0 := by
          have hn := Icc_mem_nhds ht_ioo.1 ht_ioo.2
          have hu_at : HasDerivAt u (u' t) t := by
            convert ((M.hy_deriv t ht).hasDerivAt hn |>.pow 2).add
              ((M.hz_deriv t ht).hasDerivAt hn |>.pow 2) using 1
            dsimp [u']; ring
          have hloc : IsLocalMax u t :=
            Filter.eventually_of_mem hn fun s hs ↦ by dsimp [u]; rw [hu1]; exact M.hu_le s hs
          exact hloc.hasDerivAt_eq_zero hu_at
        have hu_d : ∀ s ∈ Ioo t (M.t j_R.succ), HasDerivAt u (u' s) s := by
          intro s hs
          have hs01 := hsub_01 hs
          have hn := Icc_mem_nhds hs01.1 hs01.2
          convert ((M.hy_deriv s (Ioo_subset_Icc_self hs01)).hasDerivAt hn |>.pow 2).add
            ((M.hz_deriv s (Ioo_subset_Icc_self hs01)).hasDerivAt hn |>.pow 2) using 1
          dsimp [u']; ring
        have hu'_d : ∀ s ∈ Ioo t (M.t j_R.succ), HasDerivAt u' (h s) s := by
          intro s hs
          have hs01 := hsub_01 hs
          have hn := Icc_mem_nhds hs01.1 hs01.2
          refine ((((M.hy_deriv s (Ioo_subset_Icc_self hs01)).hasDerivAt hn |>.const_mul 2).mul
            (hdy_ode s hs)).add
            (((M.hz_deriv s (Ioo_subset_Icc_self hs01)).hasDerivAt hn |>.const_mul 2).mul
              (hdz_ode s hs))).congr_deriv ?_
          have he := M.henergy s (Ioo_subset_Icc_self hs01)
          have halg : 2 * M.dy s * M.dy s + 2 * M.y s * (-M.ξ * M.y s) +
              (2 * M.dz s * M.dz s + 2 * M.z s * (-M.η * M.z s)) =
              2 * (M.dy s ^ 2 + M.dz s ^ 2) - 2 * M.ξ * M.y s ^ 2 - 2 * M.η * M.z s ^ 2 := by
            ring
          dsimp only [h]; linarith
        by_contra! hq_pos
        have hh_pos : 0 < h t := by
          have hid : h t =
              2 * (M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y t ^ 2) +
                4 * M.η * (1 - (M.y t ^ 2 + M.z t ^ 2)) := by
            dsimp only [h]; ring
          rw [hu1, sub_self, mul_zero, add_zero] at hid
          linarith
        have hh_c : ContinuousOn h (Icc (0 : ℝ) 1) :=
          (continuousOn_const.sub (continuousOn_const.mul (hy_c.pow 2))).sub
            (continuousOn_const.mul (hz_c.pow 2))
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hh_c t ht) (h t) hh_pos
        let s₁ : ℝ := min (M.t j_R.succ) (t + δ / 2)
        have hts₁ : t < s₁ := lt_min ht_lt_succ (by linarith)
        have hs₁_succ : s₁ ≤ M.t j_R.succ := min_le_left _ _
        have hsub_ts₁ : Icc t s₁ ⊆ Icc (0 : ℝ) 1 :=
          Icc_subset_Icc ht.1 (hs₁_succ.trans hsucc_le_one)
        have hu'_c : ContinuousOn u' (Icc t s₁) :=
          (((continuousOn_const.mul (hy_c.mono hsub_ts₁)).mul (M.hdy_cont.mono hsub_ts₁)).add
            ((continuousOn_const.mul (hz_c.mono hsub_ts₁)).mul (M.hdz_cont.mono hsub_ts₁)))
        have hu_c : ContinuousOn u (Icc t s₁) := ((hy_c.pow 2).add (hz_c.pow 2)).mono hsub_ts₁
        have hu'_mono : StrictMonoOn u' (Icc t s₁) :=
          strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t s₁) hu'_c
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact (hu'_d s ⟨hs.1, hs.2.trans_le hs₁_succ⟩).hasDerivWithinAt)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              have hs1_le : s₁ ≤ t + δ / 2 := min_le_right _ _
              have hdist : dist s t < δ := by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hs1_le]
              have hb := hδ_lt (hsub_ts₁ (Ioo_subset_Icc_self hs)) hdist
              rw [Real.dist_eq, abs_lt] at hb; linarith)
        have hu_mono : StrictMonoOn u (Icc t s₁) :=
          strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t s₁) hu_c
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              exact (hu_d s ⟨hs.1, hs.2.trans_le hs₁_succ⟩).hasDerivWithinAt)
            (fun s hs ↦ by
              rw [interior_Icc] at hs
              have hlt_u' := hu'_mono (left_mem_Icc.mpr hts₁.le) (Ioo_subset_Icc_self hs) hs.1
              linarith)
        have h_strict := hu_mono (left_mem_Icc.mpr hts₁.le) (right_mem_Icc.mpr hts₁.le) hts₁
        have hu_s₁ : u s₁ ≤ 1 := M.hu_le s₁ (hsub_ts₁ (right_mem_Icc.mpr hts₁.le))
        dsimp only [u] at h_strict hu_s₁
        linarith
      · let g : ℝ → ℝ := fun s ↦ M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y s ^ 2
        have hg_c : ContinuousOn g (Icc (0 : ℝ) 1) :=
          continuousOn_const.add (continuousOn_const.mul (hy_c.pow 2))
        have hg_at : ContinuousAt g t := hg_c.continuousAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
        have hne : NeBot (nhdsWithin t (Ioo t (M.t j_R.succ))) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht_lt_succ.ne]
          exact left_mem_Icc.mpr ht_lt_succ.le
        have hle : ∀ᶠ s in nhdsWithin t (Ioo t (M.t j_R.succ)), g s ≤ 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have h1 := hI1_q s (hcast ▸ hs)
          dsimp only [g]
          linarith [h1.1, h1.2]
        exact le_of_tendsto hg_at.continuousWithinAt hle

end

end

end Papers.arxiv_2603_06019
