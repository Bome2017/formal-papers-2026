module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.Defs
public import PaperLib.Probability.Ergodic.SpatialErgodic
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-! # Arithmetic Mean of Homogeneous Poisson Points (Example 1)

Formalizes Example 1 of `arXiv:2606.02065v1`, analyzing the normalized arithmetic mean
`\bar{A}_n = \nu_d(W_n)^{-1} \sum_{x \in \psi \cap W_n} x` of a unit-intensity homogeneous
Poisson point process `\psi` on `\mathbb{R}^d` over centered cubes
`W_n = [-n^{1/d}/2, n^{1/d}/2]^d` of volume `n`, using only standard Lean axioms.

## Main declarations
- `unitSymmCube`, `unitSymmCube_def`, `volumeReal_unitSymmCube`
- `cubeWindow`, `cubeWindow_def`, `volumeReal_cubeWindow`, `isConvexBody_cubeWindow`,
  `centroid_cubeWindow`, `isAveragingSeq_cubeWindow`
- `barAn`, `barAn_def`
- `ae_tendsto_count_div_volumeReal_cubeWindow`
- `memLp_two_barAn_cubeWindow`, `integral_norm_sq_barAn_cubeWindow`
- `tendsto_integral_norm_sq_barAn_cubeWindow`, `tendstoInMeasure_barAn_cubeWindow`
- `tendstoInDistribution_barAn_cubeWindow_two`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 5, Example 1
(`\label{example_mean_poisson_points}`, lines 680–693).

## Formalization notes
None for Example 1; all claims hold as stated on centered cubes `W_n` of volume `n`. -/

public section
noncomputable section

open scoped Pointwise ENNReal Topology NNReal
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2606_02065

section CubeWindows

/-- Centered unit cube `[-1/2, 1/2]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitSymmCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i| ≤ (1 / 2 : ℝ)}

/-- Definitional equality for `unitSymmCube`. -/
lemma unitSymmCube_def (d : ℕ) :
    unitSymmCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |x i| ≤ (1 / 2 : ℝ)} := by rfl

private lemma unitSymmCube_eq_smul_symmUnitCube (d : ℕ) :
    unitSymmCube d = ((1 / 2 : ℝ) • Convex.symmUnitCube d) := by
  ext x; rw [unitSymmCube_def, mem_ofPred_eq, mem_smul_set]; constructor
  · intro hx; refine ⟨(2 : ℝ) • x, ?_, by simp [smul_smul]⟩
    rw [Convex.mem_symmUnitCube_iff]; intro i
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0 : ℝ) ≤ 2)
  · rintro ⟨y, hy, rfl⟩ i; rw [Convex.mem_symmUnitCube_iff] at hy
    simpa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      mul_le_mul_of_nonneg_left (hy i) (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Real Lebesgue volume of the centered unit cube `[-1/2, 1/2]^d` equals `1`. -/
lemma volumeReal_unitSymmCube (d : ℕ) : volume.real (unitSymmCube d) = 1 := by
  rw [unitSymmCube_eq_smul_symmUnitCube, Convex.volumeReal_smul_nonneg (by norm_num),
    finrank_euclideanSpace_fin, Convex.volumeReal_symmUnitCube, ← mul_pow]; norm_num

/-- Centered cube window `W_n = [-n^(1/d)/2, n^(1/d)/2]^d` of volume `n` (`main.tex` Example 1). -/
def cubeWindow (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ((n : ℝ) ^ (1 / (d : ℝ))) • unitSymmCube d

/-- Definitional equality for `cubeWindow`. -/
lemma cubeWindow_def (d n : ℕ) :
    cubeWindow d n = ((n : ℝ) ^ (1 / (d : ℝ))) • unitSymmCube d := by rfl

private lemma mem_cubeWindow_iff {d n : ℕ} (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ cubeWindow d n ↔ ∀ i : Fin d, |x i| ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (d : ℝ)) := by
  let s : ℝ := (n : ℝ) ^ (1 / (d : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  change x ∈ s • unitSymmCube d ↔ ∀ i : Fin d, |x i| ≤ (1 / 2 : ℝ) * s
  rw [mem_smul_set]; constructor
  · rintro ⟨y, hy, rfl⟩ i; rw [unitSymmCube_def, mem_ofPred_eq] at hy
    calc |(s • y) i| = s * |y i| := by rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
      _ ≤ s * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (hy i) hs.le
      _ = (1 / 2 : ℝ) * s := mul_comm _ _
  · intro hx; refine ⟨s⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    rw [unitSymmCube_def, mem_ofPred_eq]; intro i
    calc |(s⁻¹ • x) i| = s⁻¹ * |x i| := by
          rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)]
      _ ≤ s⁻¹ * ((1 / 2 : ℝ) * s) := mul_le_mul_of_nonneg_left (hx i) (inv_pos.mpr hs).le
      _ = 1 / 2 := by field_simp [hs.ne']

/-- Real Lebesgue volume of `cubeWindow d n` equals `n` for `1 ≤ d` and `1 ≤ n`. -/
lemma volumeReal_cubeWindow {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    volume.real (cubeWindow d n) = (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cubeWindow_def, Convex.volumeReal_smul_nonneg (Real.rpow_nonneg hn0.le _),
    finrank_euclideanSpace_fin, volumeReal_unitSymmCube, mul_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hn0.le, one_div_mul_cancel hd0, Real.rpow_one]

/-- `cubeWindow d n` is a convex body for `1 ≤ n`. -/
lemma isConvexBody_cubeWindow {d n : ℕ} (hn : 1 ≤ n) :
    Convex.IsConvexBody (cubeWindow d n) := by
  rw [cubeWindow_def, unitSymmCube_eq_smul_symmUnitCube]
  exact ((Convex.isConvexBody_symmUnitCube d).smul (by norm_num)).smul
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'

/-- The centroid of `cubeWindow d n` is the origin `0`. -/
lemma centroid_cubeWindow (d n : ℕ) : Convex.centroid (cubeWindow d n) = 0 := by
  have hneg_set : -cubeWindow d n = cubeWindow d n := by
    ext x; rw [cubeWindow_def, unitSymmCube_eq_smul_symmUnitCube, smul_smul, Set.mem_neg,
      mem_smul_set, mem_smul_set]; constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨-y, by simpa [Convex.neg_symmUnitCube] using Set.neg_mem_neg.mpr hy,
        by rw [smul_neg, hxy, neg_neg]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, by simpa [Convex.neg_symmUnitCube] using Set.neg_mem_neg.mpr hy, by rw [smul_neg]⟩
  have hneg := Convex.centroid_image_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) (cubeWindow d n)
  rw [show (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) '' cubeWindow d n =
      cubeWindow d n by simpa [Set.image_neg_eq_neg] using hneg_set] at hneg
  change Convex.centroid (cubeWindow d n) = -Convex.centroid (cubeWindow d n) at hneg
  have h2 : (2 : ℝ) • Convex.centroid (cubeWindow d n) = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The sequence `n ↦ cubeWindow d (n + 1)` is a convex averaging sequence for `1 ≤ d`. -/
lemma isAveragingSeq_cubeWindow {d : ℕ} (hd : 1 ≤ d) :
    Convex.IsAveragingSeq (fun n ↦ cubeWindow d (n + 1)) := by
  rw [Convex.isAveragingSeq_iff]
  refine ⟨fun n ↦ (isConvexBody_cubeWindow (Nat.succ_pos n)).convex,
    fun n ↦ (isConvexBody_cubeWindow (Nat.succ_pos n)).isCompact, fun m n hmn x hx ↦ ?_, fun R ↦ ?_⟩
  · rw [mem_cubeWindow_iff (Nat.succ_pos m)] at hx; rw [mem_cubeWindow_iff (Nat.succ_pos n)]
    exact fun i ↦ (hx i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.add_le_add_right hmn 1) (by positivity)) (by norm_num))
  · have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)))
        atTop atTop := Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_rpow_atTop (by positivity)).comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (max R 0)).exists
    refine ⟨n, 0, fun x hx ↦ (mem_cubeWindow_iff (Nat.succ_pos n)).mpr fun i ↦ ?_⟩
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact hxi.trans ((hxR.le.trans (le_max_left R 0)).trans hn)

end CubeWindows

section BarAnDef

/-- Volume-normalized sum of points in a window `W` (`main.tex` Example 1):
`\bar{A}_n = \nu_d(W)^{-1} \sum_{x \in \psi \cap W} x`. -/
def barAn {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  (volume.real W)⁻¹ • ∫ x in W, x ∂ψ

/-- Definitional equality for `barAn`. -/
lemma barAn_def {d : ℕ} (W : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : Measure (EuclideanSpace ℝ (Fin d))) :
    barAn W ψ = (volume.real W)⁻¹ • ∫ x in W, x ∂ψ := by rfl

end BarAnDef

section SpatialErgodicRatio

/-- **Spatial ergodic count ratio (`main.tex` Example 1)**: for a unit-intensity homogeneous
Poisson process `ψ` on `ℝ^d` (`1 ≤ d`), `ψ(W_n) / ν_d(W_n) → 1` almost surely as `n → ∞`. -/
theorem ae_tendsto_count_div_volumeReal_cubeWindow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 1 ≤ d)
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ((ψ ω) (cubeWindow d (n + 1))).toReal /
        volume.real (cubeWindow d (n + 1))) atTop (𝓝 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h⟩⟩
  let e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Unit := fun x ↦ (x, ())
  have he_m : Measurable e := measurable_id.prodMk measurable_const
  have hvol_map : (volume : Measure (EuclideanSpace ℝ (Fin d))).map e =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (Measure.dirac ()) := by
    ext s hs; rw [Measure.map_apply he_m hs, Measure.prod_apply hs]
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (Measure.dirac ()) (Prod.mk x ⁻¹' s)) =
        (e ⁻¹' s).indicator 1 from funext fun x ↦ by
          by_cases hx : (x, ()) ∈ s <;>
            simp [e, hx, Measure.dirac_apply' _ (measurable_prodMk_left hs)],
      lintegral_indicator_one (he_m hs)]
  have herg := (hvol_map ▸ hψ.map he_m).ae_tendsto_spatialAvg_markedShift_ennreal
    (isAveragingSeq_cubeWindow hd) (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hlim : (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) *
      ∫⁻ _ : Unit, ∫⁻ _ : Measure (EuclideanSpace ℝ (Fin d) × Unit), (1 : ℝ≥0∞)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (Measure.dirac ())).poissonLaw
        ∂Measure.dirac () = 1 := by
    rw [ENNReal.div_self
      (Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).volume_pos.ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne, one_mul]; simp
  rw [hlim] at herg
  filter_upwards [herg] with ω hω
  refine ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hω).congr fun n ↦ ?_
  have hWn_m := (isConvexBody_cubeWindow (d := d) (Nat.succ_pos n)).measurableSet
  have hint : ∫⁻ _ in cubeWindow d (n + 1) ×ˢ (univ : Set Unit), (1 : ℝ≥0∞) ∂(ψ ω).map e =
      ψ ω (cubeWindow d (n + 1)) := by
    rw [setLIntegral_one, Measure.map_apply he_m (hWn_m.prod MeasurableSet.univ),
      show e ⁻¹' (cubeWindow d (n + 1) ×ˢ (univ : Set Unit)) = cubeWindow d (n + 1) from
        Set.ext fun x ↦ by simp [e]]
  simp only [Function.comp_apply, hint, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real]
  ring

end SpatialErgodicRatio

section SecondMoment

private lemma memLp_smul_const_vec {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} {f : Ω → ℝ} (hf : MemLp f p P) (v : E) :
    MemLp (fun ω ↦ f ω • v) p P :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp_memLp' hf

private lemma memLp_finset_sum_vec {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext ω; exact Finset.sum_insert ha

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h2 : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_real s h2), ih h2]

private lemma measurable_indicator_coord {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W) (i : Fin d) :
    Measurable (W.indicator fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj i).continuous.measurable.indicator hWm

private lemma integrable_indicator_coord {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W) (i : Fin d) :
    Integrable (W.indicator fun x : EuclideanSpace ℝ (Fin d) ↦ x i) volume :=
  (((EuclideanSpace.proj i).continuous.continuousOn.integrableOn_compact
    hWb.isCompact_closure).mono_set subset_closure).integrable_indicator hWm

private lemma integrable_indicator_coord_sq {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x) ^ 2) volume := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      (W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x) ^ 2) =
      W.indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2) from
    funext fun x ↦ by by_cases hx : x ∈ W <;> simp [hx]]
  exact (((((EuclideanSpace.proj i).continuous).pow 2).continuousOn.integrableOn_compact
    hWb.isCompact_closure).mono_set subset_closure).integrable_indicator hWm

private lemma integrable_id_of_isBounded_of_lt_top {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W) (hWb : Bornology.IsBounded W)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hfin : μ W < ∞) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (μ.restrict W) := by
  obtain ⟨C, hC⟩ := hWb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure (μ.restrict W) := ⟨by simpa using hfin⟩
  refine Integrable.of_bound aestronglyMeasurable_id C ?_
  filter_upwards [ae_restrict_mem hWm] with x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hC hx

private lemma integral_coord_eq_apply {d : ℕ} {W : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hWm : MeasurableSet W)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) (μ.restrict W)) (i : Fin d) :
    (∫ x in W, x ∂μ) i = ∫ x, W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x ∂μ := by
  rw [integral_indicator hWm]; exact ((EuclideanSpace.proj i).integral_comp_comm hint).symm

private lemma poisson_integral_sq_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} (hf : Measurable f)
    (hfi : Integrable f Λ) (hf2 : Integrable (fun x ↦ f x ^ 2) Λ) :
    ∫ ω, (∫ x, f x ∂N ω) ^ 2 ∂P = (∫ x, f x ^ 2 ∂Λ) + (∫ x, f x ∂Λ) ^ 2 := by
  have := hN.isProbabilityMeasure
  let m : ℝ := ∫ x, f x ∂Λ
  have hI_sq := (hN.memLp_two_integral hf hfi hf2).integrable_sq
  have hI_int := hN.integrable_integral hf hfi
  have hcov : ∫ ω, (∫ x, f x ∂N ω - m) ^ 2 ∂P = ∫ x, f x ^ 2 ∂Λ := by
    simpa only [m, sq] using hN.integral_sub_mul_sub hf hf hfi hfi hf2 hf2
  rw [show (fun ω ↦ (∫ x, f x ∂N ω - m) ^ 2) =
      fun ω ↦ ((∫ x, f x ∂N ω) ^ 2 - 2 * m * ∫ x, f x ∂N ω) + m ^ 2 from funext fun _ ↦ by ring,
    integral_add (f := fun ω ↦ (∫ x, f x ∂N ω) ^ 2 - 2 * m * ∫ x, f x ∂N ω)
      (g := fun _ ↦ m ^ 2) (hI_sq.sub (hI_int.const_mul (2 * m))) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ (∫ x, f x ∂N ω) ^ 2) (g := fun ω ↦ 2 * m * ∫ x, f x ∂N ω)
      hI_sq (hI_int.const_mul (2 * m)), integral_const_mul,
    hN.integral_integral_eq hf hfi, integral_const] at hcov
  simp only [probReal_univ, one_smul] at hcov; linarith

private lemma setIntegral_cubeWindow_coord_mul {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a b : Fin d) :
    ∫ x in cubeWindow d n, x a * x b ∂volume =
      if a = b then (1 / 12 : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * (n : ℝ) else 0 := by
  let r : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))
  have hr : 0 < r := mul_pos (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : cubeWindow d n = e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r) := by
    ext x; rw [mem_cubeWindow_iff hn, mem_preimage, mem_univ_pi]
    exact forall_congr' fun i ↦ abs_le
  have hpi : ∫ x in cubeWindow d n, x a * x b ∂volume =
      ∫ y : Fin d → ℝ, y a * y b ∂(Measure.pi fun _ : Fin d ↦
        (volume : Measure ℝ).restrict (Set.Icc (-r) r)) := by
    rw [← Measure.restrict_pi_pi, hpre, ← volume_pi]
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun y : Fin d → ℝ ↦ y a * y b) _
  rw [hpi]
  have hlen : ∫ _ in Set.Icc (-r) r, (1 : ℝ) ∂volume = 2 * r := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]; ring
  have h1 : ∫ t in Set.Icc (-r) r, t ∂volume = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_id]; ring
  have h2 : ∫ t in Set.Icc (-r) r, t ^ 2 ∂volume = (2 / 3 : ℝ) * r ^ 3 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_pow]; ring
  split_ifs with hab
  · subst hab
    let f : Fin d → ℝ → ℝ := fun i t ↦ if i = a then t ^ 2 else 1
    rw [show (fun y : Fin d → ℝ ↦ y a * y a) = fun y ↦ ∏ i : Fin d, f i (y i) from
        funext fun y ↦ by simp [f, sq], integral_fintype_prod_eq_prod f,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [f, ↓reduceIte, h2]
    have hother : ∏ i ∈ Finset.univ.erase a,
        ∫ t in Set.Icc (-r) r, (if i = a then t ^ 2 else (1 : ℝ)) ∂volume = (2 * r) ^ (d - 1) := by
      rw [Finset.prod_congr rfl fun i hi ↦ show _ = 2 * r by simp [Finset.ne_of_mem_erase hi, hlen],
        Finset.prod_const]; simp
    have h2r : 2 * r = (n : ℝ) ^ (1 / (d : ℝ)) := by simp [r]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2r_pow : (2 * r) ^ d = (n : ℝ) := by
      rw [h2r, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hd0, Real.rpow_one]
    have h2r_sq : (2 * r) ^ 2 = (n : ℝ) ^ (2 / (d : ℝ)) := by
      rw [h2r, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; congr 1; ring
    rw [hother]
    calc (2 / 3 : ℝ) * r ^ 3 * (2 * r) ^ (d - 1)
        = (1 / 12 : ℝ) * (2 * r) ^ 2 * ((2 * r) ^ (d - 1) * (2 * r)) := by ring
      _ = (1 / 12 : ℝ) * (2 * r) ^ 2 * (2 * r) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
      _ = (1 / 12 : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * (n : ℝ) := by rw [h2r_sq, h2r_pow]
  · let f : Fin d → ℝ → ℝ := fun i t ↦ if i = a then t else if i = b then t else 1
    have hprod : (fun y : Fin d → ℝ ↦ y a * y b) = fun y ↦ ∏ i : Fin d, f i (y i) := by
      ext y; rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (y i)) (Finset.mem_univ a)]
      simp only [f, ↓reduceIte]
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
      simp only [Ne.symm hab, ↓reduceIte]
      rw [Finset.prod_eq_one fun i hi ↦ by
        simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi],
        mul_one]
    rw [hprod, integral_fintype_prod_eq_prod f]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [f, h1])

/-- `L²(P)` membership of `barAn (cubeWindow d n) (ψ ω)` for `1 ≤ n`. -/
theorem memLp_two_barAn_cubeWindow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hn : 1 ≤ n)
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    MemLp (fun ω ↦ barAn (cubeWindow d n) (ψ ω)) 2 P := by
  let W := cubeWindow d n; have hWb := isConvexBody_cubeWindow (d := d) hn
  have hWm := hWb.measurableSet; have hWfin := hWb.volume_ne_top.lt_top
  have hsum : MemLp (fun ω ↦ (volume.real W)⁻¹ •
      ∑ i : Fin d, (∫ x, W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x ∂ψ ω) •
        EuclideanSpace.single i (1 : ℝ)) 2 P :=
    (memLp_finset_sum_vec Finset.univ fun i _ ↦ memLp_smul_const_vec (hψ.memLp_two_integral
      (measurable_indicator_coord hWm i) (integrable_indicator_coord hWm hWb.isBounded i)
      (integrable_indicator_coord_sq hWm hWb.isBounded i))
      (EuclideanSpace.single i (1 : ℝ))).const_smul (volume.real W)⁻¹
  refine hsum.ae_eq ?_
  filter_upwards [hψ.ae_lt_top hWm hWfin] with ω hω
  rw [barAn_def]; congr 1; ext i
  rw [integral_coord_eq_apply hWm (integrable_id_of_isBounded_of_lt_top hWm hWb.isBounded hω) i]
  change (EuclideanSpace.proj i) _ = _
  rw [map_sum (EuclideanSpace.proj i)]; simp [W]

/-- **Exact `L²`-norm identity (`main.tex` Example 1, line 691)**: for `1 ≤ d` and `1 ≤ n`,
`E[‖\bar{A}_n‖^2] = d / (12 * n^(1 - 2/d))`. -/
theorem integral_norm_sq_barAn_cubeWindow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    ∫ ω, ‖barAn (cubeWindow d n) (ψ ω)‖ ^ 2 ∂P =
      (d : ℝ) / (12 * (n : ℝ) ^ (1 - 2 / (d : ℝ))) := by
  let W := cubeWindow d n; have hWb := isConvexBody_cubeWindow (d := d) hn
  have hWm := hWb.measurableSet; have hWfin := hWb.volume_ne_top.lt_top
  have hWvol : volume.real W = (n : ℝ) := volumeReal_cubeWindow hd hn
  have hcent : ∫ x in W, x ∂volume = 0 := by
    have hc := centroid_cubeWindow d n; rw [Convex.centroid_def] at hc
    exact (smul_eq_zero.mp hc).resolve_left (inv_ne_zero (by rw [hWvol]; positivity))
  have hae : (fun ω ↦ ‖barAn W (ψ ω)‖ ^ 2) =ᵐ[P] fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
      ∑ i : Fin d, (∫ x, W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x ∂ψ ω) ^ 2 := by
    filter_upwards [hψ.ae_lt_top hWm hWfin] with ω hω
    have hint := integrable_id_of_isBounded_of_lt_top hWm hWb.isBounded hω
    rw [barAn_def, hWvol, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      EuclideanSpace.norm_sq_eq]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, integral_coord_eq_apply hWm hint i])
  rw [integral_congr_ae hae, integral_const_mul, integral_finset_sum_real]
  · have hterm (i : Fin d) :
        ∫ ω, (∫ x, W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x ∂ψ ω) ^ 2 ∂P =
          (1 / 12 : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * (n : ℝ) := by
      rw [poisson_integral_sq_eq hψ (measurable_indicator_coord hWm i)
        (integrable_indicator_coord hWm hWb.isBounded i)
        (integrable_indicator_coord_sq hWm hWb.isBounded i),
        show ∫ x, W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x ∂volume = 0 by
          rw [← integral_coord_eq_apply hWm
            (integrable_id_of_isBounded_of_lt_top hWm hWb.isBounded hWfin) i, hcent]; simp,
        zero_pow two_ne_zero, add_zero,
        show ∫ x, (W.indicator (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x) ^ 2 ∂volume =
            ∫ x in W, x i * x i ∂volume by
          rw [← integral_indicator hWm]; congr 1; ext x; by_cases hx : x ∈ W <;> simp [W, hx, sq],
        setIntegral_cubeWindow_coord_mul hd hn i i]; simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_sub hn0, Real.rpow_one]
    have hpow_ne : (n : ℝ) ^ (2 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp [hn0.ne', hpow_ne]
  · exact fun i _ ↦ (hψ.memLp_two_integral (measurable_indicator_coord hWm i)
      (integrable_indicator_coord hWm hWb.isBounded i)
      (integrable_indicator_coord_sq hWm hWb.isBounded i)).integrable_sq

end SecondMoment

section HigherDimensionConvergence

/-- **`L²`-convergence for `d ≥ 3` (`main.tex` Example 1, lines 690–692)**:
`E[‖\bar{A}_n‖^2] → 0` as `n → ∞`. -/
theorem tendsto_integral_norm_sq_barAn_cubeWindow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 3 ≤ d)
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    Tendsto (fun n ↦ ∫ ω, ‖barAn (cubeWindow d (n + 1)) (ψ ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ ∫ ω, ‖barAn (cubeWindow d (n + 1)) (ψ ω)‖ ^ 2 ∂P) =
      fun n ↦ (d : ℝ) / (12 * ((n + 1 : ℕ) : ℝ) ^ (1 - 2 / (d : ℝ))) from
    funext fun n ↦ integral_norm_sq_barAn_cubeWindow (by omega) (Nat.succ_pos n) hψ]
  have hexp : (0 : ℝ) < 1 - 2 / (d : ℝ) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlt : 2 / (d : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_rpow_atTop hexp).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))

/-- **Convergence in probability for `d ≥ 3` (`main.tex` Example 1, lines 687 and 690)**:
`\bar{A}_n → 0` in probability as `n → ∞`. -/
theorem tendstoInMeasure_barAn_cubeWindow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 3 ≤ d)
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    TendstoInMeasure P (fun n ω ↦ barAn (cubeWindow d (n + 1)) (ψ ω)) atTop (fun _ ↦ 0) := by
  have := hψ.isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa [zero_div] using (tendsto_integral_norm_sq_barAn_cubeWindow hd hψ).div_const (ε ^ 2))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ sq_nonneg ‖barAn (cubeWindow d (n + 1)) (ψ ω)‖)
    (memLp_two_barAn_cubeWindow (Nat.succ_pos n) hψ).norm.integrable_sq (ε ^ 2)
  have hsub : {ω | ε ≤ ‖barAn (cubeWindow d (n + 1)) (ψ ω) - 0‖} ⊆
      {ω | ε ^ 2 ≤ ‖barAn (cubeWindow d (n + 1)) (ψ ω)‖ ^ 2} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, sub_zero] at hω ⊢; exact pow_le_pow_left₀ hε.le hω 2
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr <| by
    linarith [(mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans hmarkov]

end HigherDimensionConvergence

section TwoDimensionalCLT

private lemma integral_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ^ 4 ∂poissonMeasure r =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) := by
  have hexp (k : ℕ) : (k : ℝ) ^ 4 = (k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
      7 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ) := by
    have h2 : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | k <;> simp [Nat.descFactorial_succ]; ring
    have h3 : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      rcases k with _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
    have h4 : (k.descFactorial 4 : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      rcases k with _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
    rw [Nat.descFactorial_one, h2, h3, h4]; ring
  have hs1 : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      (k.descFactorial 1 : ℝ)) (r : ℝ) := by
    simpa [pow_one] using hasSum_descFactorial_poissonMeasure r 1
  have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) *
      (k : ℝ) ^ 4) ((r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ)) :=
    ((((hasSum_descFactorial_poissonMeasure r 4).add
      ((hasSum_descFactorial_poissonMeasure r 3).mul_left 6)).add
      ((hasSum_descFactorial_poissonMeasure r 2).mul_left 7)).add hs1).congr_fun fun k ↦ by
      rw [hexp k]; ring
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 4) (poissonMeasure r) := by
    simpa [Real.rpow_natCast] using integrable_natCast_rpow_poissonMeasure r (p := 4) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hint.aestronglyMeasurable, lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) r hsum,
    ENNReal.toReal_ofReal (by positivity)]

private lemma integral_eval_toReal_pow_four {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    Integrable (fun ω ↦ ((N ω A).toReal) ^ 4) P ∧
      ∫ ω, ((N ω A).toReal) ^ 4 ∂P =
        (Λ.real A) ^ 4 + 6 * (Λ.real A) ^ 3 + 7 * (Λ.real A) ^ 2 + Λ.real A := by
  have hlaw := hN.hasLaw_natFloor hA hfin
  have hae : (fun ω ↦ ((N ω A).toReal) ^ 4) =ᵐ[P] fun ω ↦ ((⌊(N ω A).toNNReal⌋₊ : ℝ)) ^ 4 := by
    filter_upwards [hN.ae_natCast_natFloor_eq hA hfin] with ω hω
    rw [show (N ω A).toReal = (⌊(N ω A).toNNReal⌋₊ : ℝ) by
      conv_lhs => rw [← hω]
      exact ENNReal.toReal_natCast _]
  have hf_m : Measurable fun k : ℕ ↦ (k : ℝ) ^ 4 := by fun_prop
  have hint_po : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 4) (poissonMeasure (Λ A).toNNReal) := by
    simpa [Real.rpow_natCast] using
      integrable_natCast_rpow_poissonMeasure (Λ A).toNNReal (p := 4) (by norm_num)
  refine ⟨((integrable_map_measure hf_m.aestronglyMeasurable hlaw.aemeasurable).mp
    (hlaw.map_eq.symm ▸ hint_po)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, show (fun ω ↦ ((⌊(N ω A).toNNReal⌋₊ : ℝ)) ^ 4) =
      (fun k : ℕ ↦ (k : ℝ) ^ 4) ∘ (fun ω ↦ ⌊(N ω A).toNNReal⌋₊) from rfl,
    hlaw.integral_comp hf_m.aestronglyMeasurable, integral_pow_four_poissonMeasure]
  simp only [Measure.real, ENNReal.toReal]

private lemma measurable_integral_real_of_measurable {X : Type*} [MeasurableSpace X]
    {g : X → ℝ} (hg : Measurable g) : Measurable fun ν : Measure X ↦ ∫ x, g x ∂ν := by
  rw [show (fun ν : Measure X ↦ ∫ x, g x ∂ν) = fun ν ↦
      if ∫⁻ x, ‖g x‖ₑ ∂ν < ∞ then
        (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂ν).toReal
      else 0 from funext fun ν ↦ by
        split_ifs with h
        · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hg.aestronglyMeasurable, h⟩
        · exact integral_undef fun hint ↦ h hint.hasFiniteIntegral]
  exact Measurable.ite (measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const)
    ((Measure.measurable_lintegral hg.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hg.neg.ennreal_ofReal).ennreal_toReal) measurable_const

private def gridIco (n p : ℕ) : Set ℝ :=
  let m : ℕ := n + 1
  Set.Ico (-(1 / 2 : ℝ) * Real.sqrt m + (p : ℕ) * (Real.sqrt m / m))
    (-(1 / 2 : ℝ) * Real.sqrt m + (p + 1 : ℕ) * (Real.sqrt m / m))

private def gridCell (n j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ gridIco n (j / (n + 1)) ∧ x 1 ∈ gridIco n (j % (n + 1))}

private def halfOpenSquare (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let a : ℝ := (1 / 2 : ℝ) * Real.sqrt (n + 1 : ℕ)
  {x | x 0 ∈ Set.Ico (-a) a ∧ x 1 ∈ Set.Ico (-a) a}

private lemma measurableSet_gridCell (n j : ℕ) : MeasurableSet (gridCell n j) :=
  (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma measurableSet_halfOpenSquare (n : ℕ) : MeasurableSet (halfOpenSquare n) :=
  (measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ico.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma eq_of_mem_gridIco {n p q : ℕ} {t : ℝ}
    (hp : t ∈ gridIco n p) (hq : t ∈ gridIco n q) : p = q := by
  have hh : 0 < Real.sqrt (n + 1 : ℕ) / (n + 1 : ℕ) :=
    div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))) (by positivity)
  dsimp only [gridIco, mem_Ico] at hp hq
  have hp1 : p < q + 1 := by
    have hlt : (p : ℝ) < ((q + 1 : ℕ) : ℝ) :=
      (mul_lt_mul_iff_right₀ hh).mp (by linarith [hp.1, hq.2])
    exact_mod_cast hlt
  have hq1 : q < p + 1 := by
    have hlt : (q : ℝ) < ((p + 1 : ℕ) : ℝ) :=
      (mul_lt_mul_iff_right₀ hh).mp (by linarith [hq.1, hp.2])
    exact_mod_cast hlt
  omega

private lemma mem_Ico_iff_exists_gridIco {n : ℕ} {t : ℝ} :
    t ∈ Set.Ico (-((1 / 2 : ℝ) * Real.sqrt (n + 1 : ℕ))) ((1 / 2 : ℝ) * Real.sqrt (n + 1 : ℕ)) ↔
      ∃ p < n + 1, t ∈ gridIco n p := by
  set m : ℕ := n + 1; set a : ℝ := (1 / 2 : ℝ) * Real.sqrt m; set h : ℝ := Real.sqrt m / m
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hh : 0 < h := div_pos (Real.sqrt_pos.mpr hmR) hmR
  have hmh : (m : ℝ) * h = 2 * a := by dsimp only [a, h]; field_simp [hmR.ne']
  simp only [gridIco, mem_Ico]; constructor
  · rintro ⟨hl, hr⟩
    let p : ℕ := ⌊(t + a) / h⌋₊
    have hp : p < m := by
      rw [Nat.floor_lt (div_nonneg (by linarith) hh.le), div_lt_iff₀ hh, hmh]; linarith
    have hfl1 : (p : ℝ) * h ≤ t + a :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith) hh.le))
    have hfl2 : t + a < ((p + 1 : ℕ) : ℝ) * h := by
      simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    exact ⟨p, hp, by linarith [show -(1 / 2 : ℝ) * Real.sqrt m = -a by ring],
      by linarith [show -(1 / 2 : ℝ) * Real.sqrt m = -a by ring]⟩
  · rintro ⟨p, hp, h1, h2⟩
    have hle : ((p + 1 : ℕ) : ℝ) * h ≤ 2 * a :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hh.le).trans_eq hmh
    have ha : -(1 / 2 : ℝ) * Real.sqrt m = -a := by ring
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p, ha], by linarith⟩

private lemma gridCell_pairwise_disjoint (n : ℕ) :
    Pairwise (Disjoint on fun j : Finset.range ((n + 1) * (n + 1)) ↦ gridCell n j.1) := by
  intro j₁ j₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne
  have hp := eq_of_mem_gridIco hx₁.1 hx₂.1; have hq := eq_of_mem_gridIco hx₁.2 hx₂.2
  apply Subtype.ext
  calc j₁.1 = (n + 1) * (j₁.1 / (n + 1)) + j₁.1 % (n + 1) := (Nat.div_add_mod j₁.1 (n + 1)).symm
    _ = (n + 1) * (j₂.1 / (n + 1)) + j₂.1 % (n + 1) := by rw [hp, hq]
    _ = j₂.1 := Nat.div_add_mod j₂.1 (n + 1)

private lemma pairwiseDisjoint_gridCell (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range ((n + 1) * (n + 1))) : Set ℕ) (gridCell n) :=
  fun j₁ hj₁ j₂ hj₂ hne ↦ gridCell_pairwise_disjoint n (i := ⟨j₁, hj₁⟩) (j := ⟨j₂, hj₂⟩)
    (fun h ↦ hne (congrArg Subtype.val h))

private lemma biUnion_gridCell_eq_halfOpenSquare (n : ℕ) :
    (⋃ j ∈ Finset.range ((n + 1) * (n + 1)), gridCell n j) = halfOpenSquare n := by
  ext x; simp only [mem_iUnion, Finset.mem_range, exists_prop, gridCell, halfOpenSquare,
    mem_ofPred_eq, mem_Ico_iff_exists_gridIco]
  have hm : 0 < n + 1 := Nat.succ_pos n; constructor
  · rintro ⟨j, hj, h0, h1⟩
    exact ⟨⟨j / (n + 1), Nat.div_lt_of_lt_mul hj, h0⟩, ⟨j % (n + 1), Nat.mod_lt j hm, h1⟩⟩
  · rintro ⟨⟨p, hp, h0⟩, ⟨q, hq, h1⟩⟩
    refine ⟨p * (n + 1) + q, by nlinarith, ?_, ?_⟩
    · rwa [Nat.mul_comm p (n + 1), Nat.mul_add_div hm, Nat.div_eq_of_lt hq, add_zero]
    · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]

private lemma halfOpenSquare_subset_cubeWindow (n : ℕ) :
    halfOpenSquare n ⊆ cubeWindow 2 (n + 1) := fun x hx ↦ by
  rw [mem_cubeWindow_iff (Nat.succ_pos n),
    show ((n + 1 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt (n + 1 : ℕ) by
      norm_num [Real.sqrt_eq_rpow]]
  intro i; fin_cases i
  · exact abs_le.mpr ⟨hx.1.1, hx.1.2.le⟩
  · exact abs_le.mpr ⟨hx.2.1, hx.2.2.le⟩

private lemma ae_halfOpenSquare_eq_cubeWindow {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hnull : μ (cubeWindow 2 (n + 1) \ halfOpenSquare n) = 0) :
    (halfOpenSquare n : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[μ] cubeWindow 2 (n + 1) := by
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.mpr (halfOpenSquare_subset_cubeWindow n), measure_empty], hnull⟩

private lemma volume_cubeWindow_diff_halfOpenSquare (n : ℕ) :
    volume (cubeWindow 2 (n + 1) \ halfOpenSquare n) = 0 := by
  let a : ℝ := (1 / 2 : ℝ) * Real.sqrt (n + 1 : ℕ)
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hsub : cubeWindow 2 (n + 1) \ halfOpenSquare n ⊆
      (e ⁻¹' (Set.univ.pi ![({a} : Set ℝ), Set.Icc (-a) a])) ∪
      (e ⁻¹' (Set.univ.pi ![Set.Icc (-a) a, ({a} : Set ℝ)])) := by
    intro x ⟨hxW, hxH⟩
    rw [mem_cubeWindow_iff (Nat.succ_pos n),
      show ((n + 1 : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt (n + 1 : ℕ) by
        norm_num [Real.sqrt_eq_rpow]] at hxW
    have hx0 := abs_le.mp (hxW 0); have hx1 := abs_le.mp (hxW 1)
    by_cases h0 : x 0 = a
    · left; rw [mem_preimage, mem_univ_pi]; intro i; fin_cases i
      · simp [e, h0]
      · simpa [e, a] using hx1
    · right
      have h1 : x 1 = a := by
        by_contra h1ne
        exact hxH ⟨⟨hx0.1, lt_of_le_of_ne hx0.2 h0⟩, ⟨hx1.1, lt_of_le_of_ne hx1.2 h1ne⟩⟩
      rw [mem_preimage, mem_univ_pi]; intro i; fin_cases i
      · simpa [e, a] using hx0
      · simp [e, h1]
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [hmp.measure_preimage
        (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp).nullMeasurableSet,
      volume_pi_pi]; simp
  · rw [hmp.measure_preimage
        (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp).nullMeasurableSet,
      volume_pi_pi]; simp

private lemma volume_gridCell (n j : ℕ) :
    volume (gridCell n j) = ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ := by
  let m := n + 1; let h : ℝ := Real.sqrt m / m
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hpre : gridCell n j =
      e ⁻¹' (Set.univ.pi ![gridIco n (j / m), gridIco n (j % m)]) := by
    ext x
    simp only [gridCell, mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two, e]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gridIco, Real.volume_Ico]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hd (p : ℕ) : (-(1 / 2 : ℝ) * Real.sqrt m + (p + 1 : ℕ) * h) -
      (-(1 / 2 : ℝ) * Real.sqrt m + (p : ℕ) * h) = h := by push_cast; ring
  rw [hd (j / m), hd (j % m), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [h]; rw [div_mul_div_comm, Real.mul_self_sqrt hmR.le]
  field_simp [hmR.ne']; rfl

/-- **Two-dimensional central limit theorem (`main.tex` Example 1, line 686)**: for a
unit-intensity homogeneous Poisson process `ψ` on `ℝ²`, `\bar{A}_n` converges in distribution
to the centered bivariate Gaussian `N(0, (1/12) I₂)`. -/
theorem tendstoInDistribution_barAn_cubeWindow_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hψ : IsPoissonRandomMeasure P ψ volume) :
    TendstoInDistribution (fun n ω ↦ barAn (cubeWindow 2 (n + 1)) (ψ ω)) atTop id
      (fun _ ↦ P) (ProbabilityTheory.multivariateGaussian 0 ((1 / 12 : ℝ) • 1)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 12 : ℝ) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 12)
  let k : ℕ → ℕ := fun n ↦ (n + 1) * (n + 1)
  let gCell (n j : ℕ) (i : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (gridCell n j).indicator fun y ↦ y i
  let cellVec (n j : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
    (((n + 1 : ℕ) : ℝ)⁻¹) • WithLp.toLp 2 (fun i : Fin 2 ↦ ∫ x, gCell n j i x ∂ν)
  let μcell (n j : ℕ) : EuclideanSpace ℝ (Fin 2) := cellVec n j volume
  let X (n j : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
    cellVec n j ((ψ ω).restrict (gridCell n j)) - μcell n j
  have hX_eq (n j : ℕ) (ω : Ω) : X n j ω = cellVec n j (ψ ω) - μcell n j := by
    dsimp only [X, cellVec]; congr 2; ext i
    change ∫ x, gCell n j i x ∂((ψ ω).restrict (gridCell n j)) = ∫ x, gCell n j i x ∂ψ ω
    rw [integral_indicator (measurableSet_gridCell n j),
      integral_indicator (measurableSet_gridCell n j),
      Measure.restrict_restrict_of_subset Subset.rfl]
  have hsub (n : ℕ) {j : ℕ} (hj : j < k n) : gridCell n j ⊆ cubeWindow 2 (n + 1) :=
    (subset_biUnion_of_mem (u := gridCell n) (Finset.mem_range.mpr hj)).trans
      ((biUnion_gridCell_eq_halfOpenSquare n).subset.trans (halfOpenSquare_subset_cubeWindow n))
  have hbdd (n : ℕ) {j : ℕ} (hj : j < k n) : Bornology.IsBounded (gridCell n j) :=
    (isConvexBody_cubeWindow (Nat.succ_pos n)).isBounded.subset (hsub n hj)
  have hvol_fin (n j : ℕ) : volume (gridCell n j) < ∞ := by
    rw [volume_gridCell]; exact ENNReal.ofReal_lt_top
  have hmeas_cell (n j : ℕ) :
      Measurable fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ cellVec n j ν - μcell n j :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦
      measurable_integral_real_of_measurable
        (measurable_indicator_coord (measurableSet_gridCell n j) i))).const_smul
      (((n + 1 : ℕ) : ℝ)⁻¹)).sub measurable_const
  have hLp : ∀ n, ∀ j < k n, MemLp (X n j) 2 P := fun n j hj ↦ by
    have hsum : MemLp (fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹) •
        ∑ i : Fin 2, (∫ x, gCell n j i x ∂ψ ω) • EuclideanSpace.single i (1 : ℝ)) 2 P :=
      (memLp_finset_sum_vec Finset.univ fun i _ ↦ memLp_smul_const_vec (hψ.memLp_two_integral
        (measurable_indicator_coord (measurableSet_gridCell n j) i)
        (integrable_indicator_coord (measurableSet_gridCell n j) (hbdd n hj) i)
        (integrable_indicator_coord_sq (measurableSet_gridCell n j) (hbdd n hj) i))
        (EuclideanSpace.single i (1 : ℝ))).const_smul (((n + 1 : ℕ) : ℝ)⁻¹)
    rw [show X n j = fun ω ↦ ((((n + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin 2, (∫ x, gCell n j i x ∂ψ ω) •
        EuclideanSpace.single i (1 : ℝ)) - μcell n j from funext fun ω ↦ by
      ext i; rw [hX_eq]; fin_cases i <;> simp [cellVec, PiLp.sub_apply, PiLp.smul_apply]]
    exact hsum.sub (memLp_const (μcell n j))
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P := fun n ↦
    (hψ.iIndepFun_restrict (A := fun j : Finset.range (k n) ↦ gridCell n j.1)
      (fun j ↦ measurableSet_gridCell n j.1) (gridCell_pairwise_disjoint n)).comp
      (fun j ν ↦ cellVec n j.1 ν - μcell n j.1) (fun j ↦ hmeas_cell n j.1)
  have hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P = 0 := fun n j hj ↦ by
    ext i
    have hproj := (EuclideanSpace.proj i).integral_comp_comm ((hLp n j hj).integrable one_le_two)
    change (EuclideanSpace.proj i) (∫ ω, X n j ω ∂P) = (0 : EuclideanSpace ℝ (Fin 2)) i
    rw [← hproj, show (fun ω ↦ (EuclideanSpace.proj i) (X n j ω)) = fun ω ↦
        (((n + 1 : ℕ) : ℝ)⁻¹) * (∫ x, gCell n j i x ∂ψ ω) - μcell n j i from funext fun ω ↦ by
          rw [hX_eq]; simp [cellVec]]
    have hm := measurable_indicator_coord (measurableSet_gridCell n j) i
    have hi := integrable_indicator_coord (measurableSet_gridCell n j) (hbdd n hj) i
    rw [integral_sub ((hψ.integrable_integral hm hi).const_mul _) (integrable_const _),
      integral_const_mul, hψ.integral_integral_eq hm hi, integral_const]
    simp [μcell, cellVec, gCell]
  have hcov : ∀ a b : Fin 2,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P) atTop
        (𝓝 (S a b)) := fun a b ↦ by
    suffices hc : ∀ n, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P = S a b by
      simpa only [hc] using tendsto_const_nhds
    intro n
    have hterm (j : ℕ) (hj : j ∈ Finset.range (k n)) :
        ∫ ω, X n j ω a * X n j ω b ∂P =
          (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ∫ x in gridCell n j, x a * x b ∂volume := by
      have hj' := Finset.mem_range.mp hj
      rw [show (fun ω ↦ X n j ω a * X n j ω b) = fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          ((∫ x, gCell n j a x ∂ψ ω - ∫ x, gCell n j a x ∂volume) *
          (∫ x, gCell n j b x ∂ψ ω - ∫ x, gCell n j b x ∂volume)) from funext fun ω ↦ by
            rw [hX_eq]; simp only [cellVec, μcell, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul]; ring,
        integral_const_mul, hψ.integral_sub_mul_sub
          (measurable_indicator_coord (measurableSet_gridCell n j) a)
          (measurable_indicator_coord (measurableSet_gridCell n j) b)
          (integrable_indicator_coord (measurableSet_gridCell n j) (hbdd n hj') a)
          (integrable_indicator_coord (measurableSet_gridCell n j) (hbdd n hj') b)
          (integrable_indicator_coord_sq (measurableSet_gridCell n j) (hbdd n hj') a)
          (integrable_indicator_coord_sq (measurableSet_gridCell n j) (hbdd n hj') b)]
      congr 1; rw [← integral_indicator (measurableSet_gridCell n j)]
      congr 1; ext x; by_cases hx : x ∈ gridCell n j <;> simp [hx]
    have hbiUnion_ab : ∑ j ∈ Finset.range (k n), ∫ x in gridCell n j, x a * x b ∂volume =
        ∫ x in ⋃ j ∈ Finset.range (k n), gridCell n j, x a * x b ∂volume :=
      (integral_biUnion_finset (Finset.range (k n)) (fun j _ ↦ measurableSet_gridCell n j)
        (pairwiseDisjoint_gridCell n) (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x a * x b)
        (fun j hj ↦ (((EuclideanSpace.proj a).continuous.mul
          (EuclideanSpace.proj b).continuous).continuousOn.integrableOn_compact
          (hbdd n (Finset.mem_range.mp hj)).isCompact_closure).mono_set subset_closure)).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbiUnion_ab,
      biUnion_gridCell_eq_halfOpenSquare n,
      setIntegral_congr_set
        (ae_halfOpenSquare_eq_cubeWindow (volume_cubeWindow_diff_halfOpenSquare n)),
      setIntegral_cubeWindow_coord_mul (by norm_num) (Nat.succ_pos n) a b]
    have hm0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    split_ifs with hab
    · subst hab; simp only [S, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; field_simp [hm0]
    · simp [S, hab]
  have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P) atTop (𝓝 0) := fun ε hε ↦ by
    refine squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (sq_pos_of_pos hε)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))) :
        Tendsto (fun n : ℕ ↦ 128 / (ε ^ 2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0))
    let m := n + 1; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hcell_bound (j : ℕ) (hj : j ∈ Finset.range (k n)) :
        ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P ≤ 128 / (ε ^ 2 * (m : ℝ) ^ 3) := by
      have hj' := Finset.mem_range.mp hj
      have hQ_norm : ∀ x ∈ gridCell n j, ‖x‖ ≤ Real.sqrt m := fun x hx ↦ by
        have hxW := (mem_cubeWindow_iff (Nat.succ_pos n)).mp (hsub n hj' hx)
        have hsqrt : ((m : ℕ) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = Real.sqrt m := by
          norm_num [Real.sqrt_eq_rpow]
        have hb (i : Fin 2) : ‖x i‖ ^ 2 ≤ (m : ℝ) / 4 := by
          have hi := hxW i; rw [hsqrt] at hi
          calc ‖x i‖ ^ 2 = |x i| ^ 2 := by rw [Real.norm_eq_abs]
            _ ≤ ((1 / 2 : ℝ) * Real.sqrt m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
            _ = (m : ℝ) / 4 := by rw [mul_pow, Real.sq_sqrt hmR.le]; ring
        exact Real.le_sqrt_of_sq_le
          (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith [hb 0, hb 1])
      have hvol_real : (volume (gridCell n j)).toReal = (m : ℝ)⁻¹ := by
        rw [volume_gridCell, ENNReal.toReal_ofReal (by positivity)]
      let dom (ω : Ω) : ℝ := (ε ^ 2)⁻¹ * (8 * ((m : ℝ) ^ 2)⁻¹ *
        ((((ψ ω) (gridCell n j)).toReal) ^ 4 + ((m : ℝ)⁻¹) ^ 4))
      have hpt : ∀ᵐ ω ∂P, ‖X n j ω‖ ^ 4 ≤ 8 * ((m : ℝ) ^ 2)⁻¹ *
          ((((ψ ω) (gridCell n j)).toReal) ^ 4 + ((m : ℝ)⁻¹) ^ 4) := by
        filter_upwards [hψ.ae_lt_top (measurableSet_gridCell n j) (hvol_fin n j)] with ω hω
        have hvb (ν : Measure (EuclideanSpace ℝ (Fin 2))) (hν : ν (gridCell n j) < ∞) :
            ‖cellVec n j ν‖ ≤ (Real.sqrt m / m) * (ν (gridCell n j)).toReal := by
          have hint := integrable_id_of_isBounded_of_lt_top (measurableSet_gridCell n j)
            (hbdd n hj') hν
          rw [show cellVec n j ν = (m : ℝ)⁻¹ • ∫ x in gridCell n j, x ∂ν by
              dsimp only [cellVec]; congr 1; ext i
              exact (integral_coord_eq_apply (measurableSet_gridCell n j) hint i).symm,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hnl := norm_setIntegral_le_of_norm_le_const hν hQ_norm; rw [Measure.real] at hnl
          calc (m : ℝ)⁻¹ * ‖∫ x in gridCell n j, x ∂ν‖
              ≤ (m : ℝ)⁻¹ * (Real.sqrt m * (ν (gridCell n j)).toReal) :=
                mul_le_mul_of_nonneg_left hnl (by positivity)
            _ = (Real.sqrt m / m) * (ν (gridCell n j)).toReal := by ring
        have hnorm :
            ‖X n j ω‖ ≤ (Real.sqrt m / m) * (((ψ ω) (gridCell n j)).toReal + (m : ℝ)⁻¹) := by
          rw [hX_eq]
          calc ‖cellVec n j (ψ ω) - μcell n j‖
              ≤ ‖cellVec n j (ψ ω)‖ + ‖μcell n j‖ := norm_sub_le _ _
            _ ≤ (Real.sqrt m / m) * ((ψ ω) (gridCell n j)).toReal +
                (Real.sqrt m / m) * (volume (gridCell n j)).toReal :=
                add_le_add (hvb (ψ ω) hω) (hvb volume (hvol_fin n j))
            _ = (Real.sqrt m / m) * (((ψ ω) (gridCell n j)).toReal + (m : ℝ)⁻¹) := by
                rw [hvol_real]; ring
        have hcoeff : (Real.sqrt m / m) ^ 4 = ((m : ℝ) ^ 2)⁻¹ := by
          have h2 : (Real.sqrt m / m) ^ 2 = (m : ℝ)⁻¹ := by
            rw [div_pow, Real.sq_sqrt hmR.le]; field_simp [hmR.ne']
          calc (Real.sqrt m / m) ^ 4 = ((Real.sqrt m / m) ^ 2) ^ 2 := by ring
            _ = ((m : ℝ) ^ 2)⁻¹ := by rw [h2, inv_pow]
        have h8 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := fun u v hu hv ↦ by
          nlinarith [sq_nonneg (u - v), sq_nonneg (u ^ 2 - v ^ 2), mul_nonneg hu hv]
        calc ‖X n j ω‖ ^ 4
            ≤ ((Real.sqrt m / m) * (((ψ ω) (gridCell n j)).toReal + (m : ℝ)⁻¹)) ^ 4 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 4
          _ = ((m : ℝ) ^ 2)⁻¹ * ((((ψ ω) (gridCell n j)).toReal + (m : ℝ)⁻¹) ^ 4) := by
              rw [mul_pow, hcoeff]
          _ ≤ ((m : ℝ) ^ 2)⁻¹ * (8 * ((((ψ ω) (gridCell n j)).toReal) ^ 4 + ((m : ℝ)⁻¹) ^ 4)) :=
              mul_le_mul_of_nonneg_left (h8 _ _ ENNReal.toReal_nonneg (by positivity))
                (by positivity)
          _ = 8 * ((m : ℝ) ^ 2)⁻¹ * ((((ψ ω) (gridCell n j)).toReal) ^ 4 + ((m : ℝ)⁻¹) ^ 4) := by
              ring
      obtain ⟨hpo_int, hpo_eq⟩ := integral_eval_toReal_pow_four hψ (measurableSet_gridCell n j)
        (hvol_fin n j)
      have hdom_int : Integrable dom P :=
        ((hpo_int.add (integrable_const _)).const_mul _).const_mul _
      have hs_m : MeasurableSet {ω | ε < ‖X n j ω‖} := measurableSet_lt measurable_const
        ((show X n j = (fun ν ↦ cellVec n j ν - μcell n j) ∘ ψ from funext fun ω ↦ hX_eq n j ω) ▸
          (hmeas_cell n j).comp hψ.measurable).norm
      have hstep1 : ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P ≤ ∫ ω, dom ω ∂P := by
        refine (integral_mono_ae ((hLp n j hj').norm.integrable_sq.integrableOn)
          hdom_int.integrableOn ?_).trans (setIntegral_le_integral hdom_int
            (ae_of_all P fun _ ↦ by positivity))
        filter_upwards [ae_restrict_of_ae hpt, ae_restrict_mem hs_m] with ω hω4 hωε
        have h24 : ‖X n j ω‖ ^ 2 ≤ (ε ^ 2)⁻¹ * ‖X n j ω‖ ^ 4 := by
          rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε),
            show ‖X n j ω‖ ^ 4 = ‖X n j ω‖ ^ 2 * ‖X n j ω‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hωε.le 2) (sq_nonneg _)
        exact h24.trans (mul_le_mul_of_nonneg_left hω4 (by positivity))
      refine hstep1.trans ?_; dsimp only [dom]
      rw [integral_const_mul, integral_const_mul, integral_add hpo_int (integrable_const _),
        hpo_eq, integral_const, Measure.real, hvol_real]; simp only [probReal_univ, one_smul]
      have hlam_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      have hlam0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
      have hpoly : ((m : ℝ)⁻¹) ^ 4 + 6 * ((m : ℝ)⁻¹) ^ 3 + 7 * ((m : ℝ)⁻¹) ^ 2 +
          (m : ℝ)⁻¹ + ((m : ℝ)⁻¹) ^ 4 ≤ 16 * (m : ℝ)⁻¹ := by
        have h2 : ((m : ℝ)⁻¹) ^ 2 ≤ (m : ℝ)⁻¹ := by nlinarith
        have h3 : ((m : ℝ)⁻¹) ^ 3 ≤ (m : ℝ)⁻¹ := by nlinarith
        have h4 : ((m : ℝ)⁻¹) ^ 4 ≤ (m : ℝ)⁻¹ := by nlinarith
        linarith
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly
        (by positivity : (0 : ℝ) ≤ 8 * ((m : ℝ) ^ 2)⁻¹))
        (by positivity : (0 : ℝ) ≤ (ε ^ 2)⁻¹)).trans_eq ?_
      field_simp [hε.ne', hmR.ne']; ring
    calc ∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P
        ≤ (k n : ℝ) * (128 / (ε ^ 2 * (m : ℝ) ^ 3)) := by
          simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
            Finset.sum_le_sum hcell_bound
      _ = 128 / (ε ^ 2 * (m : ℝ)) := by simp only [k, m, Nat.cast_mul]; field_simp [hε.ne', hmR.ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (P := fun _ : ℕ ↦ P) hS hLp hindep hmean hlind hcov
    (HasLaw.id (μ := ProbabilityTheory.multivariateGaussian 0 S))
  refine hclt.congr (fun n ↦ ?_) EventuallyEq.rfl
  let W := cubeWindow 2 (n + 1); have hWb := isConvexBody_cubeWindow (d := 2) (Nat.succ_pos n)
  have hWm := hWb.measurableSet; have hWfin := hWb.volume_ne_top.lt_top
  have hsum_cell (ν : Measure (EuclideanSpace ℝ (Fin 2))) (hν : ν W < ∞)
      (hnull : ν (W \ halfOpenSquare n) = 0) :
      ∑ j ∈ Finset.range (k n), cellVec n j ν = barAn W ν := by
    have hintW := integrable_id_of_isBounded_of_lt_top hWm hWb.isBounded hν
    ext i
    have hsi : (∑ j ∈ Finset.range (k n), cellVec n j ν) i =
        (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range (k n), ∫ x, gCell n j i x ∂ν := by
      change (EuclideanSpace.proj i) _ = _
      rw [map_sum (EuclideanSpace.proj i)]; simp [cellVec, Finset.mul_sum]
    rw [hsi, barAn_def, volumeReal_cubeWindow (by norm_num) (Nat.succ_pos n), PiLp.smul_apply,
      smul_eq_mul, integral_coord_eq_apply hWm hintW i, integral_indicator hWm]
    congr 1
    have hbiU : ∑ j ∈ Finset.range (k n), ∫ x in gridCell n j, x i ∂ν =
        ∫ x in ⋃ j ∈ Finset.range (k n), gridCell n j, x i ∂ν :=
      (integral_biUnion_finset (Finset.range (k n)) (fun j _ ↦ measurableSet_gridCell n j)
        (pairwiseDisjoint_gridCell n) (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
        (fun j hj ↦ IntegrableOn.mono_set
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integrable_comp hintW)
          (hsub n (Finset.mem_range.mp hj)))).symm
    rw [Finset.sum_congr rfl fun j _ ↦ integral_indicator (measurableSet_gridCell n j), hbiU,
      biUnion_gridCell_eq_halfOpenSquare n,
      setIntegral_congr_set (ae_halfOpenSquare_eq_cubeWindow hnull)]
  have hdiff_null : ∀ᵐ ω ∂P, (ψ ω) (W \ halfOpenSquare n) = 0 := by
    have hdm : MeasurableSet (W \ halfOpenSquare n) := hWm.diff (measurableSet_halfOpenSquare n)
    have h1 := hψ.lintegral_lintegral_eq (f := (W \ halfOpenSquare n).indicator 1)
      (measurable_const.indicator hdm)
    simp_rw [lintegral_indicator_one hdm] at h1
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hdm).comp hψ.measurable)).mp
      (h1.trans (volume_cubeWindow_diff_halfOpenSquare n))
  filter_upwards [hψ.ae_lt_top hWm hWfin, hdiff_null] with ω hω hnull
  have hbar_vol : barAn W volume = 0 := by
    rw [barAn_def, ← Convex.centroid_def]; exact centroid_cubeWindow 2 (n + 1)
  rw [Finset.sum_congr rfl (fun j _ ↦ hX_eq n j ω), Finset.sum_sub_distrib,
    hsum_cell (ψ ω) hω hnull, hsum_cell volume hWfin (volume_cubeWindow_diff_halfOpenSquare n),
    hbar_vol, sub_zero]

end TwoDimensionalCLT

end Papers.arxiv_2606_02065
end
