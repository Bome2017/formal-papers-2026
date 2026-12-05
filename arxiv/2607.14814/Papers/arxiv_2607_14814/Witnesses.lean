module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhia-Elhaq Ouerfelli, Sylvain Arlot, Kevin
   Bleakley, Patrick Pamphile, "Post Hoc Inference for Component Attribution in Multivariate
   Change-Point Detection", arXiv:2607.14814 (v1), https://arxiv.org/abs/2607.14814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14814.Experiments
public import Papers.arxiv_2607_14814.Calibration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Concrete Multivariate Gaussian Witnesses and Main-Theorem Instantiations

This module instantiates all custom structures (`SegmentedTimeSeries`, `DetectionEvent`,
`HoldoutSplit`, `HoldoutDetection`, `IsLevelTwoSampleTest`) and headline theorems of the
formalization on a non-degenerate `5`-dimensional multivariate Gaussian mean-jump model (`d = 5`,
`\kappa^\star = 3`, `n = 24`, `\tau^\star = (0, 8, 16, 24)`) split into an active `3`-dimensional
block (coordinates `0, 1, 2`) and an invariant `2`-dimensional null block (coordinates `3, 4`),
paired with Gaussian RBF kernel MMD tests. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_14814.XSpace`, `Papers.arxiv_2607_14814.Block1Space`,
  `Papers.arxiv_2607_14814.Block2Space`, `Papers.arxiv_2607_14814.block1Proj`,
  `Papers.arxiv_2607_14814.block2Proj`: ambient space `\mathbb{R}^5` and measurable projections
  onto Block 1 (`\mathbb{R}^3`) and Block 2 (`\mathbb{R}^2`).
- `Papers.arxiv_2607_14814.witnessSeg`, `Papers.arxiv_2607_14814.gaussianSegLaw`,
  `Papers.arxiv_2607_14814.WitnessOmega`, `Papers.arxiv_2607_14814.witnessMeasure`,
  `Papers.arxiv_2607_14814.witnessTimeSeries`: piecewise-i.i.d. `5`-dimensional Gaussian time
  series with mean jumps `0 → 2 → 4` in coordinate `0` and invariant standard normal Block 2.
- `Papers.arxiv_2607_14814.witnessShiftSeg`, `Papers.arxiv_2607_14814.witnessEstSeg`,
  `Papers.arxiv_2607_14814.witnessDetection`: data-dependent change-point estimator and
  high-probability detection event (`\alpha_0 = 1 / 20`, `\delta_n = 1`).
- `Papers.arxiv_2607_14814.oddEvenSplit24`, `Papers.arxiv_2607_14814.witnessDetEstSeg`,
  `Papers.arxiv_2607_14814.witnessHoldoutDetection`: odd/even hold-out partition of `⟦1, 24⟧`
  with detection-measurable estimator and non-empty inference segments (`{2, 4, 6, 8}` and
  `{10, 12}`).
- `Papers.arxiv_2607_14814.isLevelTwoSampleTest_mmdThreshold_block2`,
  `Papers.arxiv_2607_14814.isLevelTwoSampleTest_mmdExactPerm_block2`,
  `Papers.arxiv_2607_14814.witness_gtst_mmdThreshold_typeI_le`,
  `Papers.arxiv_2607_14814.witness_gtst_mmdExactPerm_typeI_le`,
  `Papers.arxiv_2607_14814.witness_gtst_computable_mmdThreshold_typeI_le`,
  `Papers.arxiv_2607_14814.witness_gtstAlgo_mmdThreshold_typeI_le`,
  `Papers.arxiv_2607_14814.witness_holdout_mmdThreshold_typeI_le`,
  `Papers.arxiv_2607_14814.witness_holdout_mmdExactPerm_typeI_le`,
  `Papers.arxiv_2607_14814.witness_gtst_twoBlock_fwer_le`,
  `Papers.arxiv_2607_14814.witness_holdout_twoBlock_fwer_le`,
  `Papers.arxiv_2607_14814.witness_oracle_mmdThreshold_typeI_le`,
  `Papers.arxiv_2607_14814.witness_c0Sup_calibration_example`: instantiations of the GTST,
  Hold-out, two-block FWER, Oracle, and KCP calibration theorems.
- `Papers.arxiv_2607_14814.holdout_remark7_counterexample_all_interior`,
  `Papers.arxiv_2607_14814.holdout_remark7_counterexample_exact_est`: counterexamples to the
  literal global true-segment condition in Remark 7.

## Source correspondence

- `03_methodes_noproof.tex`: ,
  , , ,
  , Section 3.3.
- `04_experiments.tex`:  (5D Gaussian
  mean-jump model, Oracle benchmark, Gaussian RBF kernel MMD threshold and permutation tests).
- `C_0_section_V4.tex`,
  `C_0_complement.tex`: , SNR penalty window.

## Formalization Notes

- Remark 7 (, `03_methodes_noproof.tex:904–907`,
  `arXiv:2607.14814v1`): see `README.md#formalization-notes` and the compiling counterexamples
  `holdout_remark7_counterexample_all_interior` and `holdout_remark7_counterexample_exact_est`
  below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2607_14814

/-! ### 1. Euclidean Ambient Space and Coordinate Block Projections -/

section CarriersAndProjections

/-- Five-dimensional Euclidean observation space `\mathbb{R}^5`. -/
abbrev XSpace : Type := EuclideanSpace ℝ (Fin 5)

/-- Three-dimensional Euclidean space `\mathbb{R}^3` for the active coordinate block `{0, 1, 2}`. -/
abbrev Block1Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional Euclidean space `\mathbb{R}^2` for the null coordinate block `{3, 4}`. -/
abbrev Block2Space : Type := EuclideanSpace ℝ (Fin 2)

/-- Coordinate projection onto Block 1 (coordinates `0, 1, 2`). -/
def block1Proj (x : XSpace) : Block1Space :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ x ⟨i.1, by omega⟩)

/-- Coordinatewise evaluation of `block1Proj`. -/
@[simp, grind =]
theorem block1Proj_apply (x : XSpace) (i : Fin 3) : block1Proj x i = x ⟨i.1, by omega⟩ := rfl

/-- Coordinate projection onto Block 2 (coordinates `3, 4`). -/
def block2Proj (x : XSpace) : Block2Space :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ x ⟨i.1 + 3, by omega⟩)

/-- Coordinatewise evaluation of `block2Proj`. -/
@[simp, grind =]
theorem block2Proj_apply (x : XSpace) (i : Fin 2) : block2Proj x i = x ⟨i.1 + 3, by omega⟩ := rfl

/-- Measurability of the Block 1 projection `block1Proj`. -/
theorem measurable_block1Proj : Measurable block1Proj :=
  (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp <| Measurable.of_eval fun i : Fin 3 ↦
    (measurable_pi_apply (⟨i.1, by omega⟩ : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))

/-- Measurability of the Block 2 projection `block2Proj`. -/
theorem measurable_block2Proj : Measurable block2Proj :=
  (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp <| Measurable.of_eval fun i : Fin 2 ↦
    (measurable_pi_apply (⟨i.1 + 3, by omega⟩ : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))

end CarriersAndProjections

/-! ### 2. Five-Dimensional Gaussian Segment Laws and `SegmentedTimeSeries` -/

section GaussianTimeSeries

/-- True three-segment partition `\tau^\star = (0, 8, 16, 24)` of `⟦1, 24⟧`. -/
def witnessSeg : Segmentation 24 3 where
  pts := fun | 0 => 0 | 1 => 8 | 2 => 16 | _ => 24
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj; have hi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> decide

/-- The minimal segment length of `witnessSeg` is `8`. -/
theorem witnessSeg_minSegLen : witnessSeg.minSegLen = 8 := by decide

/-- `witnessSeg` satisfies minimal spacing for localization radius `\delta_n = 1`. -/
theorem hasMinimalSpacing_witnessSeg : HasMinimalSpacing witnessSeg 1 := by
  rw [hasMinimalSpacing_iff, separabilityMargin_of_gt_two (by decide : 2 < 3), witnessSeg_minSegLen]
  omega

/-- Five-dimensional Gaussian segment law `\mathcal{N}((m, 0, 0, 0, 0), I_5)` on `XSpace`. -/
noncomputable def gaussianSegLaw (m : ℝ) : Measure XSpace :=
  Measure.map (WithLp.toLp 2)
    (Measure.pi fun j : Fin 5 ↦ if j = 0 then gaussianReal m 1 else gaussianReal 0 1)

/-- Definitional unfolding of `gaussianSegLaw`. -/
theorem gaussianSegLaw_def (m : ℝ) :
    gaussianSegLaw m = Measure.map (WithLp.toLp 2)
      (Measure.pi fun j : Fin 5 ↦ if j = 0 then gaussianReal m 1 else gaussianReal 0 1) :=
  rfl

/-- Each Gaussian segment law `gaussianSegLaw m` is a probability measure. -/
instance isProbabilityMeasure_gaussianSegLaw (m : ℝ) : IsProbabilityMeasure (gaussianSegLaw m) := by
  refine ⟨?_⟩
  rw [gaussianSegLaw_def,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin 5 → ℝ)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Pushing `gaussianSegLaw m` forward along coordinate `0` recovers `gaussianReal m 1`. -/
theorem map_coord0_gaussianSegLaw (m : ℝ) :
    Measure.map (fun x : XSpace ↦ x 0) (gaussianSegLaw m) = gaussianReal m 1 := by
  have hπ0 : Measurable (fun x : XSpace ↦ x 0) :=
    (measurable_pi_apply (0 : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))
  rw [gaussianSegLaw_def, Measure.map_map hπ0 (WithLp.measurable_toLp 2 (Fin 5 → ℝ))]
  change Measure.map (Function.eval (0 : Fin 5)) _ = _
  simpa using (MeasureTheory.measurePreserving_eval
    (fun j : Fin 5 ↦ if j = 0 then gaussianReal m 1 else gaussianReal 0 1) 0).map_eq

/-- Distinct first-coordinate means yield distinct `5`-dimensional Gaussian segment laws. -/
theorem gaussianSegLaw_ne_of_ne {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) :
    gaussianSegLaw m₁ ≠ gaussianSegLaw m₂ := by
  intro heq
  have hmap : gaussianReal m₁ 1 = gaussianReal m₂ 1 := by
    rw [← map_coord0_gaussianSegLaw m₁, ← map_coord0_gaussianSegLaw m₂, heq]
  have hint : ∫ y, y ∂gaussianReal m₁ 1 = ∫ y, y ∂gaussianReal m₂ 1 := by rw [hmap]
  rw [integral_id_gaussianReal, integral_id_gaussianReal] at hint
  exact hne hint

/-- Pushing `gaussianSegLaw m` forward along `block2Proj` yields the standard `2`-dimensional
Gaussian law independently of the mean parameter `m`. -/
theorem map_block2Proj_gaussianSegLaw (m : ℝ) :
    Measure.map block2Proj (gaussianSegLaw m) =
      Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  let μs : Fin 5 → Measure ℝ := fun j ↦ if j = 0 then gaussianReal m 1 else gaussianReal 0 1
  let ι : Fin 2 → Fin 5 := fun i ↦ ⟨i.1 + 3, by omega⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [ι] at this; omega)
  let restrict2 : (Fin 5 → ℝ) → (Fin 2 → ℝ) := fun f i ↦ f (ι i)
  have hrestrict_meas : Measurable restrict2 :=
    Measurable.of_eval fun i : Fin 2 ↦ measurable_pi_apply (ι i)
  have hcomp : block2Proj ∘ WithLp.toLp 2 = WithLp.toLp 2 ∘ restrict2 := rfl
  rw [gaussianSegLaw_def, Measure.map_map measurable_block2Proj (WithLp.measurable_toLp 2 _),
    hcomp, ← Measure.map_map (WithLp.measurable_toLp 2 (Fin 2 → ℝ)) hrestrict_meas]
  congr 1
  have hind : iIndepFun (fun j : Fin 5 ↦ Function.eval j) (Measure.pi μs) :=
    iIndepFun_pi (μ := μs) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  refine ((hind.precomp hι_inj).map_fun_eq_pi_map
    (fun i ↦ (measurable_pi_apply (ι i)).aemeasurable)).trans ?_
  congr 1; funext i
  rw [(MeasureTheory.measurePreserving_eval μs (ι i)).map_eq]
  have hne0 : ι i ≠ 0 := fun h ↦ by have := congrArg Fin.val h; dsimp [ι] at this; omega
  simp [μs, hne0]

/-- Product sample space `Fin 24 → \mathbb{R}^5` carrying `24` independent observations. -/
abbrev WitnessOmega : Type := Fin 24 → XSpace

/-- Piecewise-constant first-coordinate mean (`0` on `0..7`, `2` on `8..15`, `4` on `16..23`). -/
def witnessSegMean (t : Fin 24) : ℝ :=
  if t.1 < 8 then 0 else if t.1 < 16 then 2 else 4

/-- Product probability measure on `WitnessOmega` with independent `5`-dimensional Gaussian
observations across the three segments. -/
noncomputable def witnessMeasure : Measure WitnessOmega :=
  Measure.pi fun t : Fin 24 ↦ gaussianSegLaw (witnessSegMean t)

/-- Definitional unfolding of `witnessMeasure`. -/
theorem witnessMeasure_def :
    witnessMeasure = Measure.pi fun t : Fin 24 ↦ gaussianSegLaw (witnessSegMean t) :=
  rfl

/-- `witnessMeasure` is a probability measure on `WitnessOmega`. -/
instance isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]; infer_instance

/-- Integer-indexed observation map extracting coordinate `t - 1` for `t \in ⟦1, 24⟧`. -/
def witnessObs (t : ℤ) (ω : WitnessOmega) : XSpace :=
  if h : 1 ≤ t ∧ t ≤ 24 then ω ⟨(t - 1).toNat, by omega⟩ else 0

/-- Segment laws `P_{(1)} = \mathcal{N}(0, I_5)`, `P_{(2)} = \mathcal{N}(2 e_1, I_5)`, and
`P_{(3)} = \mathcal{N}(4 e_1, I_5)`. -/
noncomputable def witnessSegLaw : ℕ → Measure XSpace
  | 1 => gaussianSegLaw 0
  | 2 => gaussianSegLaw 2
  | _ => gaussianSegLaw 4

/-- Concrete `5`-dimensional Gaussian `SegmentedTimeSeries` with `n = 24`, `\kappa^\star = 3`,
mean jumps in coordinate `0`, and invariant standard normal Block 2 coordinates. -/
noncomputable def witnessTimeSeries :
    SegmentedTimeSeries WitnessOmega witnessMeasure XSpace 24 3 where
  two_le_n := by omega
  two_le_κ := by omega
  trueSeg := witnessSeg
  obs := witnessObs
  segLaw := witnessSegLaw
  isProb_segLaw := by intro i; dsimp only [witnessSegLaw]; split <;> infer_instance
  measurable_obs := by
    intro t
    by_cases ht : 1 ≤ t ∧ t ≤ 24
    · have hEq : witnessObs t = Function.eval ⟨(t - 1).toNat, by omega⟩ :=
        funext fun ω ↦ dite_eq_left_of_eq_true (eq_true ht)
      rw [hEq]; exact measurable_pi_apply _
    · have hEq : witnessObs t = fun _ ↦ 0 :=
        funext fun ω ↦ dite_eq_right_of_eq_false (eq_false ht)
      rw [hEq]; exact measurable_const
  indep_obs := by
    have hind_pi : iIndepFun (fun k : Fin 24 ↦ Function.eval k) witnessMeasure := by
      rw [witnessMeasure_def]; exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    let emb : ↥(Finset.Icc (1 : ℤ) 24) → Fin 24 := fun t ↦
      ⟨(t.1 - 1).toNat, by have := Finset.mem_Icc.mp t.2; omega⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
      have hcast : ((a - 1).toNat : ℤ) = ((b - 1).toNat : ℤ) :=
        congrArg Nat.cast (congrArg Fin.val hab)
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
      exact Subtype.ext (by change a = b; omega)
    have hfun : (fun t : ↥(Finset.Icc (1 : ℤ) 24) ↦ Function.eval (emb t)) =
        (fun t : ↥(Finset.Icc (1 : ℤ) 24) ↦ witnessObs t.1) := by
      funext ⟨t, ht⟩ ω
      dsimp [witnessObs, emb]
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_Icc.mp ht))]
    simpa [hfun] using hind_pi.precomp hemb_inj
  map_obs_eq := by
    intro i hi t ht
    rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    have ht_bounds : 1 ≤ t ∧ t ≤ 24 :=
      Finset.mem_Icc.mp (witnessSeg.segmentZero_subset_Icc (r := i - 1) (by omega)
        (by rwa [← Segmentation.segment_succ_eq_segmentZero, Nat.sub_add_cancel hi₁]))
    rw [Segmentation.mem_segment_iff] at ht
    let k : Fin 24 := ⟨(t - 1).toNat, by omega⟩
    have hobs_eq : witnessObs t = Function.eval k :=
      funext fun ω ↦ dite_eq_left_of_eq_true (eq_true ht_bounds)
    rw [hobs_eq, witnessMeasure_def,
      (MeasureTheory.measurePreserving_eval
        (fun s : Fin 24 ↦ gaussianSegLaw (witnessSegMean s)) k).map_eq]
    interval_cases i
    · have hk : k.1 < 8 := by dsimp [k]; change 0 + 1 ≤ t ∧ t ≤ 8 at ht; omega
      simp [witnessSegMean, witnessSegLaw, hk]
    · have hk₁ : ¬ k.1 < 8 := by dsimp [k]; change 8 + 1 ≤ t ∧ t ≤ 16 at ht; omega
      have hk₂ : k.1 < 16 := by dsimp [k]; change 8 + 1 ≤ t ∧ t ≤ 16 at ht; omega
      simp [witnessSegMean, witnessSegLaw, hk₁, hk₂]
    · have hk₁ : ¬ k.1 < 8 := by dsimp [k]; change 16 + 1 ≤ t ∧ t ≤ 24 at ht; omega
      have hk₂ : ¬ k.1 < 16 := by dsimp [k]; change 16 + 1 ≤ t ∧ t ≤ 24 at ht; omega
      simp [witnessSegMean, witnessSegLaw, hk₁, hk₂]
  segLaw_ne_succ := by
    intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
    interval_cases i <;> exact gaussianSegLaw_ne_of_ne (by norm_num)

/-- Block 2 satisfies the local null hypothesis at the first change-point `i_0 = 1`. -/
theorem witnessTimeSeries_localNull_block2_one :
    witnessTimeSeries.LocalNull block2Proj 1 := by
  rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
    SegmentedTimeSeries.projLaw_def]
  change Measure.map block2Proj (gaussianSegLaw 0) = Measure.map block2Proj (gaussianSegLaw 2)
  rw [map_block2Proj_gaussianSegLaw 0, map_block2Proj_gaussianSegLaw 2]

/-- Block 2 satisfies the local null hypothesis at the second change-point `i_0 = 2`. -/
theorem witnessTimeSeries_localNull_block2_two :
    witnessTimeSeries.LocalNull block2Proj 2 := by
  rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
    SegmentedTimeSeries.projLaw_def]
  change Measure.map block2Proj (gaussianSegLaw 2) = Measure.map block2Proj (gaussianSegLaw 4)
  rw [map_block2Proj_gaussianSegLaw 2, map_block2Proj_gaussianSegLaw 4]

private lemma map_block1Proj_gaussianSegLaw_ne {m₁ m₂ : ℝ} (hne : m₁ ≠ m₂) :
    Measure.map block1Proj (gaussianSegLaw m₁) ≠ Measure.map block1Proj (gaussianSegLaw m₂) := by
  intro heq
  have hπ0 : Measurable (fun z : Block1Space ↦ z 0) :=
    (measurable_pi_apply (0 : Fin 3)).comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  have hmap := congrArg (Measure.map (fun z : Block1Space ↦ z 0)) heq
  rw [Measure.map_map hπ0 measurable_block1Proj, Measure.map_map hπ0 measurable_block1Proj] at hmap
  change Measure.map (fun x : XSpace ↦ x 0) (gaussianSegLaw m₁) =
    Measure.map (fun x : XSpace ↦ x 0) (gaussianSegLaw m₂) at hmap
  rw [map_coord0_gaussianSegLaw m₁, map_coord0_gaussianSegLaw m₂] at hmap
  have hint : ∫ y, y ∂gaussianReal m₁ 1 = ∫ y, y ∂gaussianReal m₂ 1 := by rw [hmap]
  rw [integral_id_gaussianReal, integral_id_gaussianReal] at hint
  exact hne hint

/-- Block 1 violates the local null hypothesis at the first change-point `i_0 = 1`. -/
theorem witnessTimeSeries_not_localNull_block1_one :
    ¬ witnessTimeSeries.LocalNull block1Proj 1 := by
  rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
    SegmentedTimeSeries.projLaw_def]
  exact map_block1Proj_gaussianSegLaw_ne (by norm_num)

/-- Block 1 violates the local null hypothesis at the second change-point `i_0 = 2`. -/
theorem witnessTimeSeries_not_localNull_block1_two :
    ¬ witnessTimeSeries.LocalNull block1Proj 2 := by
  rw [SegmentedTimeSeries.localNull_iff, SegmentedTimeSeries.projLaw_def,
    SegmentedTimeSeries.projLaw_def]
  exact map_block1Proj_gaussianSegLaw_ne (by norm_num)

end GaussianTimeSeries

/-! ### 3. Data-Dependent Detection Estimator and `DetectionEvent` -/

section WitnessDetectionEvent

/-- Perturbed segmentation `(0, 8 + s, 16, 24)` of `⟦1, 24⟧` for `s \in \{0, 1\}`. -/
def witnessShiftSeg (s : ℤ) (hs : s = 0 ∨ s = 1) : Segmentation 24 3 where
  pts := fun | 0 => 0 | 1 => 8 + s | 2 => 16 | _ => 24
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj; have hi : i ≤ 2 := by omega
    rcases hs with rfl | rfl <;> interval_cases i <;> interval_cases j <;> decide

/-- The one-sided distance from `witnessSeg` to `witnessShiftSeg s hs` is at most `1`. -/
theorem oneSidedSegDist_witnessSeg_shiftSeg_le (s : ℤ) (hs : s = 0 ∨ s = 1) :
    oneSidedSegDist witnessSeg (witnessShiftSeg s hs) ≤ 1 := by
  rcases hs with rfl | rfl <;> decide

/-- The one-sided distance from `witnessSeg` to `witnessShiftSeg 1 _` equals `1`. -/
theorem oneSidedSegDist_witnessSeg_shiftOne :
    oneSidedSegDist witnessSeg (witnessShiftSeg 1 (Or.inr rfl)) = 1 := by decide

/-- Data-dependent change-point estimator returning `witnessShiftSeg 1 _` when `(X_1)_0 \ge 0` and
`witnessSeg` otherwise. -/
noncomputable def witnessEstSeg (ω : WitnessOmega) : Segmentation 24 3 :=
  if 0 ≤ (ω 0) 0 then witnessShiftSeg 1 (Or.inr rfl) else witnessSeg

/-- `witnessEstSeg` is genuinely data-dependent (non-constant across realizations). -/
theorem witnessEstSeg_nonconst : ∃ ω₁ ω₂ : WitnessOmega, witnessEstSeg ω₁ ≠ witnessEstSeg ω₂ := by
  let ω₁ : WitnessOmega := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))
  let ω₂ : WitnessOmega := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 5 ↦ (-1 : ℝ))
  refine ⟨ω₁, ω₂, fun heq ↦ ?_⟩
  have hpts := congrArg (fun τ : Segmentation 24 3 ↦ τ.pts 1) heq
  have h1 : 0 ≤ (ω₁ 0) 0 := by norm_num [ω₁]
  have h2 : ¬ 0 ≤ (ω₂ 0) 0 := by norm_num [ω₂]
  simp only [witnessEstSeg, h1, h2, ↓reduceIte] at hpts
  norm_num [witnessShiftSeg, witnessSeg] at hpts

/-- Measurable high-probability event `\Omega_{1/20} := \{\omega : |(X_1(\omega))_0| \le 5\}`. -/
def witnessDetEvent : Set WitnessOmega :=
  {ω | |(ω 0) 0| ≤ 5}

private lemma map_obs0_coord0_witnessMeasure :
    Measure.map (fun ω : WitnessOmega ↦ (ω 0) 0) witnessMeasure = gaussianReal 0 1 := by
  have hπ0 : Measurable (fun x : XSpace ↦ x 0) :=
    (measurable_pi_apply (0 : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))
  change Measure.map ((fun x : XSpace ↦ x 0) ∘ Function.eval (0 : Fin 24)) witnessMeasure = _
  rw [← Measure.map_map hπ0 (measurable_pi_apply (0 : Fin 24)), witnessMeasure_def,
    (MeasureTheory.measurePreserving_eval
      (fun t : Fin 24 ↦ gaussianSegLaw (witnessSegMean t)) 0).map_eq]
  simpa [witnessSegMean] using map_coord0_gaussianSegLaw 0

/-- Measurability of `witnessDetEvent`. -/
theorem measurableSet_witnessDetEvent : MeasurableSet witnessDetEvent :=
  measurableSet_le (continuous_abs.measurable.comp <|
    ((measurable_pi_apply (0 : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))).comp
      (measurable_pi_apply (0 : Fin 24))) measurable_const

/-- Chebyshev tail bound: `\mathbb{P}(\Omega_{1/20}^c) \le 1 / 25 \le 1 / 20`. -/
theorem witnessMeasure_compl_witnessDetEvent_le :
    witnessMeasure.real witnessDetEventᶜ ≤ 1 / 20 := by
  let f : WitnessOmega → ℝ := fun ω ↦ (ω 0) 0
  have hf_meas : Measurable f :=
    ((measurable_pi_apply (0 : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))).comp
      (measurable_pi_apply (0 : Fin 24))
  let E : Set ℝ := {x : ℝ | 5 ≤ |x - ∫ y, y ∂gaussianReal 0 1|}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_id.sub measurable_const))
  have hsub : witnessDetEventᶜ ⊆ f ⁻¹' E := fun ω hω ↦ by
    simp only [witnessDetEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, integral_id_gaussianReal, sub_zero]
    exact hω.le
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2) (by norm_num : (0 : ℝ) < 5)
  simp only [id_eq, variance_id_gaussianReal, NNReal.coe_one] at hcheb
  have hreal : (gaussianReal 0 1).real E ≤ 1 / 25 := by
    rw [Measure.real]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5 ^ 2)] at hle
    exact hle.trans (by norm_num)
  calc witnessMeasure.real witnessDetEventᶜ
      ≤ witnessMeasure.real (f ⁻¹' E) := measureReal_mono hsub
    _ = (gaussianReal 0 1).real E := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hf_meas hE_meas,
        map_obs0_coord0_witnessMeasure]
    _ ≤ 1 / 25 := hreal
    _ ≤ 1 / 20 := by norm_num

/-- Concrete `DetectionEvent` instantiation at level `\alpha_0 = 1 / 20` and `\delta_n = 1`. -/
noncomputable def witnessDetection : DetectionEvent witnessMeasure witnessSeg (1 / 20) 1 where
  δ_nonneg := by omega
  event := witnessDetEvent
  measurableSet_event := measurableSet_witnessDetEvent
  κHat := fun ω ↦ if |(ω 0) 0| ≤ 5 then 3 else 2
  estSeg := witnessEstSeg
  prob_event_ge := by
    have hc := witnessMeasure_compl_witnessDetEvent_le
    rw [measureReal_compl measurableSet_witnessDetEvent, probReal_univ] at hc; linarith
  κHat_eq_on := by intro ω hω; exact ite_eq_left_iff.2 fun h ↦ absurd hω h
  dist_le_on := by
    intro ω _; dsimp only [witnessEstSeg]; split_ifs
    · exact oneSidedSegDist_witnessSeg_shiftSeg_le 1 (Or.inr rfl)
    · decide

end WitnessDetectionEvent

/-! ### 4. Odd/Even `HoldoutSplit` and `HoldoutDetection` -/

section WitnessHoldout

/-- Odd/even hold-out partition of `⟦1, 24⟧` placing the `12` odd indices in `I_{\mathrm{det}}`
and the `12` even indices in `I_{\mathrm{inf}}`. -/
def oddEvenSplit24 : HoldoutSplit 24 12 where
  j := fun k ↦ if k ≤ 0 then k else 2 * k - 1
  j_zero := rfl
  j_last_le := by decide
  strictMono := by intro a b hab; dsimp only; split_ifs <;> omega

/-- `oddEvenSplit24` satisfies minimal coverage of `witnessSeg`. -/
theorem hasMinimalCoverage_oddEvenSplit24 : oddEvenSplit24.HasMinimalCoverage witnessSeg := by
  refine ⟨by decide, fun r hr ↦ ?_⟩
  interval_cases r
  · exact ⟨1, (oddEvenSplit24.mem_detSegSet_iff witnessSeg 0 1).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 1) le_rfl (by decide), by decide, by decide⟩⟩
  · exact ⟨9, (oddEvenSplit24.mem_detSegSet_iff witnessSeg 1 9).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 5) (by decide) (by decide), by decide, by decide⟩⟩
  · exact ⟨17, (oddEvenSplit24.mem_detSegSet_iff witnessSeg 2 17).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 9) (by decide) (by decide), by decide, by decide⟩⟩

/-- The projected true detection segmentation of `witnessSeg` has boundaries `(0, 4, 8, 12)`. -/
theorem oddEvenSplit24_projTrueSeg_pts :
    (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).pts 0 = 0 ∧
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).pts 1 = 4 ∧
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).pts 2 = 8 ∧
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).pts 3 = 12 := by
  decide

/-- The minimal segment length of the projected detection segmentation is `4`. -/
theorem oddEvenSplit24_projTrueSeg_minSegLen :
    (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).minSegLen = 4 := by
  decide

/-- The projected detection segmentation satisfies minimal spacing for `\delta_{\mathrm{det}} = 1`.
-/
theorem hasMinimalSpacing_oddEvenSplit24_projTrueSeg :
    HasMinimalSpacing
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24) 1 := by
  rw [hasMinimalSpacing_iff, separabilityMargin_of_gt_two (by decide : 2 < 3),
    oddEvenSplit24_projTrueSeg_minSegLen]
  omega

/-- The maximum consecutive gap of `oddEvenSplit24` is `q_{\mathrm{det}} = 1`. -/
theorem oddEvenSplit24_maxGap : oddEvenSplit24.maxGap = 1 := by decide

/-- At `i_0 = 1` with the projected true segmentation, the left hold-out inference segment is
`\{2, 4, 6, 8\}`. -/
theorem oddEvenSplit24_holdoutLeftSegment_eq :
    oddEvenSplit24.holdoutLeftSegment
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24) 1 1 =
      {2, 4, 6, 8} := by
  decide

/-- Strict nonemptiness of the left hold-out inference segment at `i_0 = 1`. -/
theorem oddEvenSplit24_holdoutLeftSegment_nonempty :
    (oddEvenSplit24.holdoutLeftSegment
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24) 1 1).Nonempty := by
  rw [oddEvenSplit24_holdoutLeftSegment_eq]; exact ⟨2, by simp⟩

/-- At `i_0 = 1` with the projected true segmentation, the right hold-out inference segment is
`\{10, 12\}`. -/
theorem oddEvenSplit24_holdoutRightSegment_eq :
    oddEvenSplit24.holdoutRightSegment
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24) 1 1 =
      {10, 12} := by
  decide

/-- Strict nonemptiness of the right hold-out inference segment at `i_0 = 1`. -/
theorem oddEvenSplit24_holdoutRightSegment_nonempty :
    (oddEvenSplit24.holdoutRightSegment
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24) 1 1).Nonempty := by
  rw [oddEvenSplit24_holdoutRightSegment_eq]; exact ⟨10, by simp⟩

/-- Perturbed detection segmentation `(0, 5, 8, 12)` on `⟦1, 12⟧`. -/
def witnessDetShiftSeg : Segmentation 12 3 where
  pts := fun | 0 => 0 | 1 => 5 | 2 => 8 | _ => 12
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj; have hi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> decide

/-- Detection-data-dependent segmentation estimator on `⟦1, 12⟧` shifting `\hat{\tau}_1` from `4`
to `5` when `(X_1)_0 \ge 0` (with index `1 = j_1 \in I_{\mathrm{det}}`). -/
noncomputable def witnessDetEstSeg (ω : WitnessOmega) : Segmentation 12 3 :=
  if 0 ≤ (ω 0) 0 then witnessDetShiftSeg
  else oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24

private lemma one_mem_oddEvenSplit24_detSet : (1 : ℤ) ∈ oddEvenSplit24.detSet :=
  oddEvenSplit24.j_mem_detSet (k := 1) le_rfl (by decide)

private lemma detSample_coord0_measurable :
    Measurable (fun y : ↥oddEvenSplit24.detSet → XSpace ↦
      (y ⟨1, one_mem_oddEvenSplit24_detSet⟩) 0) :=
  ((measurable_pi_apply (0 : Fin 5)).comp (WithLp.measurable_ofLp 2 (Fin 5 → ℝ))).comp
    (measurable_pi_apply (⟨1, one_mem_oddEvenSplit24_detSet⟩ : ↥oddEvenSplit24.detSet))

/-- Concrete `HoldoutDetection` instantiation at level `\alpha_0 = 1 / 20` and
`\delta_{\mathrm{det}} = 1` for `witnessTimeSeries` and `oddEvenSplit24`. -/
noncomputable def witnessHoldoutDetection :
    HoldoutDetection witnessTimeSeries oddEvenSplit24 hasMinimalCoverage_oddEvenSplit24
      (1 / 20) 1 where
  δ_det_nonneg := by omega
  event := witnessDetEvent
  measurableSet_event := measurableSet_witnessDetEvent
  prob_compl_le := witnessMeasure_compl_witnessDetEvent_le
  estKappa := fun ω ↦ if |(ω 0) 0| ≤ 5 then 3 else 2
  estSeg := witnessDetEstSeg
  estKappa_eq := by intro ω hω; exact ite_eq_left_iff.2 fun h ↦ absurd hω h
  dist_le := by
    intro ω _
    change oneSidedSegDist
      (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24)
      (witnessDetEstSeg ω) ≤ 1
    dsimp only [witnessDetEstSeg]; split_ifs <;> decide
  event_from_det := by
    exact ⟨{y : ↥oddEvenSplit24.detSet → XSpace | |(y ⟨1, one_mem_oddEvenSplit24_detSet⟩) 0| ≤ 5},
      measurableSet_le (continuous_abs.measurable.comp detSample_coord0_measurable)
        measurable_const, rfl⟩
  pts_from_det := by
    intro r _ v
    let a : ℤ := witnessDetShiftSeg.pts r
    let b : ℤ := (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24).pts r
    let P : Set (↥oddEvenSplit24.detSet → XSpace) :=
      {y | 0 ≤ (y ⟨1, one_mem_oddEvenSplit24_detSet⟩) 0}
    let E : Set (↥oddEvenSplit24.detSet → XSpace) :=
      (P ∩ {(_ : ↥oddEvenSplit24.detSet → XSpace) | a = v}) ∪
        (Pᶜ ∩ {(_ : ↥oddEvenSplit24.detSet → XSpace) | b = v})
    have hP : MeasurableSet P := measurableSet_le measurable_const detSample_coord0_measurable
    refine ⟨E, (hP.inter (MeasurableSet.const _)).union
      (hP.compl.inter (MeasurableSet.const _)), ?_⟩
    ext ω
    have hdet : oddEvenSplit24.detSample witnessTimeSeries ω ⟨1, one_mem_oddEvenSplit24_detSet⟩ =
        ω 0 := rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, P, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, witnessDetEstSeg, a, b, hdet]
    by_cases h : 0 ≤ (ω 0) 0 <;> simp [h]

end WitnessHoldout

/-! ### 5. Gaussian RBF Kernel MMD Tests and Headline Theorem Instantiations -/

section MainTheoremInstantiations

/-- Theoretical-threshold Gaussian RBF MMD test (`\sigma = 1`, `M = 1`) on Block 1 (`\mathbb{R}^3`)
satisfies `IsLevelTwoSampleTest` at level `1 / 20`. -/
theorem isLevelTwoSampleTest_mmdThreshold_block1 :
    IsLevelTwoSampleTest WitnessOmega Block1Space
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block1Space) 1) 1 (1 / 20)) (1 / 20) :=
  isLevelTwoSampleTest_mmdThresholdTest WitnessOmega
    (posSemidef_gaussianKernel (E := Block1Space) 1)
    (measurable_gaussianKernel (E := Block1Space) 1)
    (by norm_num) (by norm_num) (by norm_num)
    fun x y ↦ ⟨gaussianKernel_nonneg 1 x y, by simpa using gaussianKernel_le_one 1 x y⟩

/-- Theoretical-threshold Gaussian RBF MMD test (`\sigma = 1`, `M = 1`) on Block 2 (`\mathbb{R}^2`)
satisfies `IsLevelTwoSampleTest` at level `1 / 20`. -/
theorem isLevelTwoSampleTest_mmdThreshold_block2 :
    IsLevelTwoSampleTest WitnessOmega Block2Space
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20)) (1 / 20) :=
  isLevelTwoSampleTest_mmdThresholdTest WitnessOmega
    (posSemidef_gaussianKernel (E := Block2Space) 1)
    (measurable_gaussianKernel (E := Block2Space) 1)
    (by norm_num) (by norm_num) (by norm_num)
    fun x y ↦ ⟨gaussianKernel_nonneg 1 x y, by simpa using gaussianKernel_le_one 1 x y⟩

/-- Exact permutation Gaussian RBF MMD test (`\sigma = 1`) on Block 2 (`\mathbb{R}^2`) satisfies
`IsLevelTwoSampleTest` at level `1 / 20`. -/
theorem isLevelTwoSampleTest_mmdExactPerm_block2 :
    IsLevelTwoSampleTest WitnessOmega Block2Space
      (mmdExactPermTest (posSemidef_gaussianKernel (E := Block2Space) 1) (1 / 20)) (1 / 20) :=
  isLevelTwoSampleTest_mmdExactPermTest WitnessOmega
    (posSemidef_gaussianKernel (E := Block2Space) 1)
    (measurable_gaussianKernel (E := Block2Space) 1) (by norm_num)

/-- Exact GTST Type I error control (`\le 1 / 10`) on Block 2 with the threshold RBF MMD test. -/
theorem witness_gtst_mmdThreshold_typeI_le :
    witnessMeasure.real {ω | gtstStat
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
      (restrictedGridCandidateSet witnessSeg (witnessDetection.estSeg ω) 1 1 1)
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (gtst_typeI_error_le witnessTimeSeries measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block2 (η := 1) le_rfl witnessDetection
    hasMinimalSpacing_witnessSeg (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Exact GTST Type I error control (`\le 1 / 10`) on Block 2 with the permutation RBF MMD test. -/
theorem witness_gtst_mmdExactPerm_typeI_le :
    witnessMeasure.real {ω | gtstStat
      (mmdExactPermTest (posSemidef_gaussianKernel (E := Block2Space) 1) (1 / 20))
      (restrictedGridCandidateSet witnessSeg (witnessDetection.estSeg ω) 1 1 1)
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (gtst_typeI_error_le witnessTimeSeries measurable_block2Proj
    isLevelTwoSampleTest_mmdExactPerm_block2 (η := 1) le_rfl witnessDetection
    hasMinimalSpacing_witnessSeg (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Computable GTST Type I error control (`\le 1 / 10`) on Block 2 with the threshold RBF MMD test.
-/
theorem witness_gtst_computable_mmdThreshold_typeI_le :
    witnessMeasure.real {ω | gtstStat
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
      (computableGridCandidateSet (witnessDetection.estSeg ω) 1 1 1)
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (gtst_computable_typeI_error_le witnessTimeSeries measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block2 (η := 1) le_rfl witnessDetection
    hasMinimalSpacing_witnessSeg (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Guarded GTST algorithm Type I error control (`\le 1 / 10`) on Block 2 with threshold RBF MMD. -/
theorem witness_gtstAlgo_mmdThreshold_typeI_le :
    witnessMeasure.real {ω | gtstAlgoStat
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
      (witnessDetection.estSeg ω) 1
      (restrictedGridCandidateSet witnessSeg (witnessDetection.estSeg ω) 1 1 1)
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (gtstAlgo_typeI_error_le witnessTimeSeries measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block2 (η := 1) le_rfl witnessDetection
    hasMinimalSpacing_witnessSeg (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Hold-out Type I error control (`\le 1 / 10`) on Block 2 with the threshold RBF MMD test. -/
theorem witness_holdout_mmdThreshold_typeI_le :
    witnessMeasure.real {ω | holdoutStat
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
      oddEvenSplit24 (witnessHoldoutDetection.estSeg ω) 1 1
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (holdout_typeI_error_le witnessTimeSeries oddEvenSplit24
    hasMinimalCoverage_oddEvenSplit24 witnessHoldoutDetection
    hasMinimalSpacing_oddEvenSplit24_projTrueSeg measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block2 (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Hold-out Type I error control (`\le 1 / 10`) on Block 2 with the permutation RBF MMD test. -/
theorem witness_holdout_mmdExactPerm_typeI_le :
    witnessMeasure.real {ω | holdoutStat
      (mmdExactPermTest (posSemidef_gaussianKernel (E := Block2Space) 1) (1 / 20))
      oddEvenSplit24 (witnessHoldoutDetection.estSeg ω) 1 1
      (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 10 :=
  (holdout_typeI_error_le witnessTimeSeries oddEvenSplit24
    hasMinimalCoverage_oddEvenSplit24 witnessHoldoutDetection
    hasMinimalSpacing_oddEvenSplit24_projTrueSeg measurable_block2Proj
    isLevelTwoSampleTest_mmdExactPerm_block2 (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one).trans_eq (by norm_num)

/-- Two-block GTST FWER control (`\le 3 / 20`) testing active Block 1 and null Block 2. -/
theorem witness_gtst_twoBlock_fwer_le :
    witnessMeasure.real {ω |
      (witnessTimeSeries.LocalNull block1Proj 1 ∧
        gtstStat
          (mmdThresholdTest (posSemidef_gaussianKernel (E := Block1Space) 1) 1 (1 / 20))
          (restrictedGridCandidateSet witnessSeg (witnessDetection.estSeg ω) 1 1 1)
          (fun t ↦ witnessTimeSeries.projObs block1Proj t ω) = 1) ∨
      (witnessTimeSeries.LocalNull block2Proj 1 ∧
        gtstStat
          (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
          (restrictedGridCandidateSet witnessSeg (witnessDetection.estSeg ω) 1 1 1)
          (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1)} ≤ 3 / 20 :=
  (gtst_twoBlock_fwer_le witnessTimeSeries measurable_block1Proj measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block1 isLevelTwoSampleTest_mmdThreshold_block2
    (η := 1) le_rfl witnessDetection hasMinimalSpacing_witnessSeg (i₀ := 1) le_rfl
    (by decide)).trans_eq (by norm_num)

/-- Two-block Hold-out FWER control (`\le 3 / 20`) testing active Block 1 and null Block 2. -/
theorem witness_holdout_twoBlock_fwer_le :
    witnessMeasure.real {ω |
      (witnessTimeSeries.LocalNull block1Proj 1 ∧
        holdoutStat
          (mmdThresholdTest (posSemidef_gaussianKernel (E := Block1Space) 1) 1 (1 / 20))
          oddEvenSplit24 (witnessHoldoutDetection.estSeg ω) 1 1
          (fun t ↦ witnessTimeSeries.projObs block1Proj t ω) = 1) ∨
      (witnessTimeSeries.LocalNull block2Proj 1 ∧
        holdoutStat
          (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
          oddEvenSplit24 (witnessHoldoutDetection.estSeg ω) 1 1
          (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1)} ≤ 3 / 20 :=
  (holdout_twoBlock_fwer_le witnessTimeSeries oddEvenSplit24
    hasMinimalCoverage_oddEvenSplit24 witnessHoldoutDetection
    hasMinimalSpacing_oddEvenSplit24_projTrueSeg measurable_block1Proj measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block1 isLevelTwoSampleTest_mmdThreshold_block2
    (i₀ := 1) le_rfl (by decide)).trans_eq (by norm_num)

/-- Oracle benchmark Type I error control (`\le 1 / 20`) on Block 2 with threshold RBF MMD. -/
theorem witness_oracle_mmdThreshold_typeI_le :
    witnessMeasure.real {ω | oracleStat
      (mmdThresholdTest (posSemidef_gaussianKernel (E := Block2Space) 1) 1 (1 / 20))
      witnessSeg 1 (fun t ↦ witnessTimeSeries.projObs block2Proj t ω) = 1} ≤ 1 / 20 :=
  oracleStat_typeI_error_le witnessTimeSeries measurable_block2Proj
    isLevelTwoSampleTest_mmdThreshold_block2 (i₀ := 1) le_rfl (by decide)
    witnessTimeSeries_localNull_block2_one

/-- Calibration example instantiating `c0Sup_eq_sSup_min` on a three-configuration `(SNR, Q)` set
and `garreauArlotCMin_lt_CMax_iff` for `\kappa = 3`, `\underline{\Lambda} = 1 / 3`, `M = 1`,
`\underline{\Delta}^2 = 1`, `y = 3`, and `n = 200000`. -/
theorem witness_c0Sup_calibration_example :
    c0Sup ({(200, 12), (50, 100), (160, 14)} : Set (ℝ × ℝ)) = 50 ∧
      garreauArlotCMin 3 3 200000 < garreauArlotCMax 1 1 (1 / 3) 3 200000 ∧
      148 < garreauArlotSNR 1 1 (1 / 3) 3 3 200000 := by
  have hc0 : c0Sup ({(200, 12), (50, 100), (160, 14)} : Set (ℝ × ℝ)) = 50 := by
    let C : Set (ℝ × ℝ) := {(200, 12), (50, 100), (160, 14)}
    have himg : (fun p : ℝ × ℝ ↦ min p.1 p.2) '' C = ({12, 50, 14} : Set ℝ) := by
      ext x; simp only [C, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl | rfl | rfl, rfl⟩ <;> [exact Or.inl (by norm_num);
          exact Or.inr (Or.inl (by norm_num)); exact Or.inr (Or.inr (by norm_num))]
      · rintro (rfl | rfl | rfl) <;> [exact ⟨(200, 12), Or.inl rfl, by norm_num⟩;
          exact ⟨(50, 100), Or.inr (Or.inl rfl), by norm_num⟩;
          exact ⟨(160, 14), Or.inr (Or.inr rfl), by norm_num⟩]
    have hbdd_set : ∀ x ∈ ({12, 50, 14} : Set ℝ), x ≤ 50 := by
      rintro x (rfl | rfl | rfl) <;> norm_num
    rw [c0Sup_eq_sSup_min ⟨(200, 12), by simp⟩
      (fun p hp ↦ by rcases hp with rfl | rfl | rfl <;> norm_num) (himg ▸ ⟨50, hbdd_set⟩), himg]
    exact le_antisymm (csSup_le ⟨50, by simp⟩ hbdd_set) (le_csSup ⟨50, hbdd_set⟩ (by simp))
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog : Real.log 200000 < 18 :=
    calc Real.log 200000 ≤ Real.log ((2 : ℝ) ^ 18) := Real.log_le_log (by norm_num) (by norm_num)
      _ = (18 : ℝ) * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ < 18 := by linarith
  have hwin : garreauArlotCMin 3 3 200000 < garreauArlotCMax 1 1 (1 / 3) 3 200000 := by
    rw [garreauArlotCMin_def, garreauArlotCMax_def]; norm_num; linarith
  have hpos_log : 0 < 3 + Real.log 200000 + 1 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200000)]
  exact ⟨hc0, hwin, (garreauArlotCMin_lt_CMax_iff (by norm_num) (by norm_num) hpos_log).mp hwin⟩

end MainTheoremInstantiations

/-! ### 6. Counterexamples to the Global True-Segment Spacing-Violation Claim -/

section HoldoutSpacingViolationCounterexamples

/-- Estimated detection segmentation `(0, 3, 9, 12)` on `⟦1, 12⟧`, lying within one-sided distance
`1` of the projected true segmentation `(0, 4, 8, 12)`. -/
def holdoutSpacingCounterexampleEstSeg : Segmentation 12 3 where
  pts := fun | 0 => 0 | 1 => 3 | 2 => 9 | _ => 12
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj; have hi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> decide

/-- Counterexample showing that for `\kappa = 3 > 2`, even when minimal coverage, the global true
spacing violation `n_{\mathrm{det}} \underline{\Lambda}_{\tau^\star}^{\mathrm{det}} \le
\delta_{n_{\mathrm{det}}}` (`4 \le 4`), and detection accuracy
`d_\infty^{(1)}(\tau^{\star,\mathrm{det}}, \hat{\tau}^{\mathrm{det}}) \le
\delta_{n_{\mathrm{det}}}` (`1 \le 4`) all hold, both hold-out inference segments
`S_{i_0}^{-,\mathrm{inf}}` and `S_{i_0}^{+,\mathrm{inf}}` can remain nonempty for every interior
change-point `i_0 \in \{1, 2\}`. -/
theorem holdout_remark7_counterexample_all_interior :
    2 < (3 : ℕ) ∧
      oddEvenSplit24.HasMinimalCoverage witnessSeg ∧
      oddEvenSplit24.minDetSegCard witnessSeg ≤ 4 ∧
      oneSidedSegDist
        (oddEvenSplit24.projTrueSeg witnessSeg hasMinimalCoverage_oddEvenSplit24)
        holdoutSpacingCounterexampleEstSeg ≤ 4 ∧
      ∀ i₀ ∈ Finset.Icc 1 2,
        (oddEvenSplit24.holdoutLeftSegment holdoutSpacingCounterexampleEstSeg 4 i₀).Nonempty ∧
        (oddEvenSplit24.holdoutRightSegment holdoutSpacingCounterexampleEstSeg 4 i₀).Nonempty := by
  refine ⟨by decide, hasMinimalCoverage_oddEvenSplit24, by decide, by decide, fun i₀ hi₀ ↦ ?_⟩
  rw [Finset.mem_Icc] at hi₀
  have hi₀1 : 1 ≤ i₀ := hi₀.1
  have hi₀2 : i₀ ≤ 2 := hi₀.2
  interval_cases i₀
  · exact ⟨⟨2, by decide⟩, ⟨8, by decide⟩⟩
  · exact ⟨⟨16, by decide⟩, ⟨20, by decide⟩⟩

/-- Unequal three-segment partition `(0, 4, 20, 24)` of `⟦1, 24⟧` whose boundary detection segment
has cardinality `2`. -/
def holdoutUnequalSeg : Segmentation 24 3 where
  pts := fun | 0 => 0 | 1 => 4 | 2 => 20 | _ => 24
  pts_zero := rfl
  pts_last := rfl
  strictMonoOn := by
    intro i j hij hj; have hi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> decide

/-- `oddEvenSplit24` satisfies minimal coverage of `holdoutUnequalSeg`. -/
theorem hasMinimalCoverage_oddEvenSplit24_unequal :
    oddEvenSplit24.HasMinimalCoverage holdoutUnequalSeg := by
  refine ⟨by decide, fun r hr ↦ ?_⟩
  interval_cases r
  · exact ⟨1, (oddEvenSplit24.mem_detSegSet_iff holdoutUnequalSeg 0 1).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 1) le_rfl (by decide), by decide, by decide⟩⟩
  · exact ⟨5, (oddEvenSplit24.mem_detSegSet_iff holdoutUnequalSeg 1 5).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 3) (by decide) (by decide), by decide, by decide⟩⟩
  · exact ⟨21, (oddEvenSplit24.mem_detSegSet_iff holdoutUnequalSeg 2 21).mpr
      ⟨oddEvenSplit24.j_mem_detSet (k := 11) (by decide) (by decide), by decide, by decide⟩⟩

/-- Counterexample under exact detection (`\hat{\tau}^{\mathrm{det}} = \tau^{\star,\mathrm{det}}`):
when the short segment (`\mathrm{Card} = 2 \le 3 = \delta_{n_{\mathrm{det}}}`) lies on a boundary
side (`i_0 - 1 = 0`), the vanishing boundary indicator leaves both `S_1^{-,\mathrm{inf}}` and
`S_1^{+,\mathrm{inf}}` nonempty. -/
theorem holdout_remark7_counterexample_exact_est :
    let τdet := oddEvenSplit24.projTrueSeg holdoutUnequalSeg
      hasMinimalCoverage_oddEvenSplit24_unequal
    2 < (3 : ℕ) ∧
      oddEvenSplit24.HasMinimalCoverage holdoutUnequalSeg ∧
      oddEvenSplit24.minDetSegCard holdoutUnequalSeg ≤ 3 ∧
      oneSidedSegDist τdet τdet ≤ 3 ∧
      (oddEvenSplit24.holdoutLeftSegment τdet 3 1).Nonempty ∧
      (oddEvenSplit24.holdoutRightSegment τdet 3 1).Nonempty := by
  refine ⟨by decide, hasMinimalCoverage_oddEvenSplit24_unequal, by decide, by decide,
    ⟨2, by decide⟩, ⟨6, by decide⟩⟩

end HoldoutSpacingViolationCounterexamples

end Papers.arxiv_2607_14814
