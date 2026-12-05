module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_17305.Curvature

/-!
# Chi-Squared Geometry for Discrete Memoryless Channels: Third-Order Ratio Expansion

Formalization of Section III.B of Tavakoli, Nguyen, and Bose, *"Chi-Squared
Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Third-order ratio expansion with skewness correction**: `aggSkewness`, `ratioExpansionRem`,
column-mean and mutual-information
   third-order sandwich bounds, and Theorem 1 (`natMutualInfo_div_chiSqMutualInfo_eq`,
   `abs_aggSkewness_le`, `ratioExpansionRem_nonneg`, `abs_ratioExpansionRem_le`,
   `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_le`, `tendsto_ratioExpansionBound_zero`,
   `exists_delta_abs_natMutualInfo_div_chiSqMutualInfo_sub_half_lt`).
2. **Vanishing skewness for symmetric binary channels**: Remark 2 for
   `binarySymmetricChannel` under uniform input.
3. **Weak vs. strong variation benchmarks**: Example 1 for
   $\mathrm{BSC}(0.45)$ and the binary Z-channel `zChannel`.

## Main declarations

- `Papers.arxiv_2608_17305.aggSkewness`, `Papers.arxiv_2608_17305.ratioExpansionRem`.
- `Papers.arxiv_2608_17305.colMean_sub_quadratic_cubic_nonneg`,
  `Papers.arxiv_2608_17305.colMean_sub_quadratic_cubic_le`,
  `Papers.arxiv_2608_17305.natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_nonneg`,
  `Papers.arxiv_2608_17305.natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_le`.
- `Papers.arxiv_2608_17305.natMutualInfo_div_chiSqMutualInfo_eq`,
  `Papers.arxiv_2608_17305.abs_aggSkewness_le`,
  `Papers.arxiv_2608_17305.ratioExpansionRem_nonneg`,
  `Papers.arxiv_2608_17305.abs_ratioExpansionRem_le`,
  `Papers.arxiv_2608_17305.abs_natMutualInfo_div_chiSqMutualInfo_sub_half_le`,
  `Papers.arxiv_2608_17305.tendsto_ratioExpansionBound_zero`,
  `Papers.arxiv_2608_17305.exists_delta_abs_natMutualInfo_div_chiSqMutualInfo_sub_half_lt`.
- `Papers.arxiv_2608_17305.concParam_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.colRelMoment_three_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.aggSkewness_uniformFintype_binarySymmetricChannel`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_uniformFintype_binarySymmetricChannel`,
  `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_uniformFintype_binarySymmetricChannel_le`.
- `Papers.arxiv_2608_17305.concParam_uniformFintype_binarySymmetricChannel_nine_twentieths`,
  `Papers.arxiv_2608_17305.ratioExpansionBound_binarySymmetricChannel_nine_twentieths_le`,
  `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_bsc_nine_twentieths_le_seventeen_thousandths`,
  `Papers.arxiv_2608_17305.zChannel`,
  `Papers.arxiv_2608_17305.concParam_uniformFintype_zChannel`,
  `Papers.arxiv_2608_17305.not_concParam_uniformFintype_zChannel_three_tenths_lt_one`,
  `Papers.arxiv_2608_17305.chiSqMutualInfo_uniformFintype_zChannel`,
  `Papers.arxiv_2608_17305.natMutualInfo_uniformFintype_zChannel`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section III.B:
  - `\label{thm:mi_expansion}`, `\label{eq:IA3}`: `aggSkewness`, `aggSkewness_def`,
    `ratioExpansionRem`, `ratioExpansionRem_def`, `colMean_sub_quadratic_cubic_nonneg`,
    `colMean_sub_quadratic_cubic_le`, `natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_nonneg`,
    `natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_le`, `natMutualInfo_div_chiSqMutualInfo_eq`,
    `abs_aggSkewness_le`, `ratioExpansionRem_nonneg`, `abs_ratioExpansionRem_le`,
    `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_le`, `tendsto_ratioExpansionBound_zero`,
    `exists_delta_abs_natMutualInfo_div_chiSqMutualInfo_sub_half_lt`.
  - `\label{rem:odd}`: `colRelMoment_three_uniformFintype_binarySymmetricChannel`,
    `aggSkewness_uniformFintype_binarySymmetricChannel`,
    `concParam_uniformFintype_binarySymmetricChannel`,
    `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_uniformFintype_binarySymmetricChannel_le`.
  - `\label{ex:ratios}`:
    `concParam_uniformFintype_binarySymmetricChannel_nine_twentieths`,
    `ratioExpansionBound_binarySymmetricChannel_nine_twentieths_le`,
    `abs_natMutualInfo_div_chiSqMutualInfo_sub_half_bsc_nine_twentieths_le_seventeen_thousandths`,
    `zChannel`, `zChannel_def`, `concParam_uniformFintype_zChannel`,
    `not_concParam_uniformFintype_zChannel_three_tenths_lt_one`,
    `chiSqMutualInfo_uniformFintype_zChannel`, `natMutualInfo_uniformFintype_zChannel`.

## Formalization Notes

- In Theorem 1, $r_4''(u) = u^2 / (1 + u) \ge 0$ on $(-1, \infty)$, so
  the remainder is everywhere nonnegative (`ratioExpansionRem_nonneg`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 1. Third-order ratio expansion with skewness correction -/

section RatioExpansionAndBenchmarks

private lemma nonneg_of_deriv_deriv_nonneg {f f' f'' : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hd1 : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u)
    (hd2 : ∀ u ∈ Set.Icc a b, HasDerivAt f' (f'' u) u)
    (hnn : ∀ u ∈ Set.Icc a b, 0 ≤ f'' u)
    {u : ℝ} (hu : u ∈ Set.Icc a b) : 0 ≤ f u := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc a b := ⟨ha, hb⟩
  have hf'_mono : MonotoneOn f' (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd2 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hnn x (interior_subset hx))
  rcases le_total 0 u with hu0 | hu0
  · have hsub : Set.Icc 0 b ⊆ Set.Icc a b := Icc_subset_Icc_left ha
    have hf_mono : MonotoneOn f (Set.Icc 0 b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
        (fun x hx ↦ (hd1 x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd1 x (hsub (interior_subset hx))).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          rw [← hf'0]
          exact hf'_mono h0_mem (hsub hx') hx'.1)
    rw [← hf0]
    exact hf_mono ⟨le_rfl, hb⟩ ⟨hu0, hu.2⟩ hu0
  · have hsub : Set.Icc a 0 ⊆ Set.Icc a b := Icc_subset_Icc_right hb
    have hf_anti : AntitoneOn f (Set.Icc a 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 0)
        (fun x hx ↦ (hd1 x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd1 x (hsub (interior_subset hx))).hasDerivWithinAt)
        (fun x hx ↦ by
          have hx' := interior_subset hx
          rw [← hf'0]
          exact hf'_mono (hsub hx') h0_mem hx'.2)
    rw [← hf0]
    exact hf_anti ⟨hu.1, hu0⟩ ⟨ha, le_rfl⟩ hu0

private lemma hasDerivAt_one_add (v : ℝ) : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 v := by
  simpa [add_comm] using (hasDerivAt_id v).add_const (1 : ℝ)

private lemma mulLog_one_add_sub_cubic_nonneg {u η : ℝ} (hu : |u| ≤ η) (hη : η < 1) :
    0 ≤ (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) := by
  have hη0 : 0 ≤ η := (abs_nonneg u).trans hu
  have hu_mem : u ∈ Set.Icc (-η) η := abs_le.mp hu
  let f : ℝ → ℝ := fun v ↦ (1 + v) * Real.log (1 + v) - (v + v ^ 2 / 2 - v ^ 3 / 6)
  let f' : ℝ → ℝ := fun v ↦ Real.log (1 + v) - v + v ^ 2 / 2
  let f'' : ℝ → ℝ := fun v ↦ v ^ 2 / (1 + v)
  have hpos : ∀ v ∈ Set.Icc (-η) η, 0 < 1 + v := fun v hv ↦ by linarith [hv.1]
  have hd1 : ∀ v ∈ Set.Icc (-η) η, HasDerivAt f (f' v) v := fun v hv ↦ by
    have hpv : 1 + v ≠ 0 := (hpos v hv).ne'
    have hlin := hasDerivAt_one_add v
    have hml : HasDerivAt (fun w : ℝ ↦ (1 + w) * Real.log (1 + w))
        (1 * Real.log (1 + v) + (1 + v) * (1 / (1 + v))) v :=
      hlin.mul (hlin.log hpv)
    have hpoly : HasDerivAt (fun w : ℝ ↦ w + w ^ 2 / 2 - w ^ 3 / 6)
        (1 + (2 * v ^ (2 - 1) * 1) / 2 - (3 * v ^ (3 - 1) * 1) / 6) v :=
      ((hasDerivAt_id v).add (((hasDerivAt_id v).pow 2).div_const 2)).sub
        (((hasDerivAt_id v).pow 3).div_const 6)
    refine (hml.sub hpoly).congr_deriv ?_
    dsimp [f']
    field_simp [hpv]
    ring
  have hd2 : ∀ v ∈ Set.Icc (-η) η, HasDerivAt f' (f'' v) v := fun v hv ↦ by
    have hpv : 1 + v ≠ 0 := (hpos v hv).ne'
    have hlin := hasDerivAt_one_add v
    have h1 : HasDerivAt f' (1 / (1 + v) - 1 + (2 * v ^ (2 - 1) * 1) / 2) v :=
      ((hlin.log hpv).sub (hasDerivAt_id v)).add (((hasDerivAt_id v).pow 2).div_const 2)
    refine h1.congr_deriv ?_
    dsimp [f'']
    field_simp [hpv]
    ring
  exact nonneg_of_deriv_deriv_nonneg (by linarith) hη0 (by simp [f]) (by simp [f']) hd1 hd2
    (fun v hv ↦ div_nonneg (sq_nonneg v) (hpos v hv).le) hu_mem

private lemma mulLog_one_add_sub_cubic_le {u η : ℝ} (hu : |u| ≤ η) (hη : η < 1) :
    (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) ≤
      u ^ 4 / (12 * (1 - η) ^ 3) := by
  have hη0 : 0 ≤ η := (abs_nonneg u).trans hu
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hu_mem : u ∈ Set.Icc (-η) η := abs_le.mp hu
  let g : ℝ → ℝ := fun v ↦
    v ^ 4 / (12 * (1 - η) ^ 3) - ((1 + v) * Real.log (1 + v) - (v + v ^ 2 / 2 - v ^ 3 / 6))
  let g' : ℝ → ℝ := fun v ↦
    v ^ 3 / (3 * (1 - η) ^ 3) - (Real.log (1 + v) - v + v ^ 2 / 2)
  let g'' : ℝ → ℝ := fun v ↦ v ^ 2 / (1 - η) ^ 3 - v ^ 2 / (1 + v)
  have hpos : ∀ v ∈ Set.Icc (-η) η, 0 < 1 + v := fun v hv ↦ by linarith [hv.1]
  have hd1 : ∀ v ∈ Set.Icc (-η) η, HasDerivAt g (g' v) v := fun v hv ↦ by
    have hpv : 1 + v ≠ 0 := (hpos v hv).ne'
    have hlin := hasDerivAt_one_add v
    have hml : HasDerivAt (fun w : ℝ ↦ (1 + w) * Real.log (1 + w))
        (1 * Real.log (1 + v) + (1 + v) * (1 / (1 + v))) v :=
      hlin.mul (hlin.log hpv)
    have hpoly : HasDerivAt (fun w : ℝ ↦ w + w ^ 2 / 2 - w ^ 3 / 6)
        (1 + (2 * v ^ (2 - 1) * 1) / 2 - (3 * v ^ (3 - 1) * 1) / 6) v :=
      ((hasDerivAt_id v).add (((hasDerivAt_id v).pow 2).div_const 2)).sub
        (((hasDerivAt_id v).pow 3).div_const 6)
    have hq : HasDerivAt (fun w : ℝ ↦ w ^ 4 / (12 * (1 - η) ^ 3))
        ((4 * v ^ (4 - 1) * 1) / (12 * (1 - η) ^ 3)) v :=
      ((hasDerivAt_id v).pow 4).div_const (12 * (1 - η) ^ 3)
    refine (hq.sub (hml.sub hpoly)).congr_deriv ?_
    dsimp [g']
    field_simp [hpv, h1η.ne']
    ring
  have hd2 : ∀ v ∈ Set.Icc (-η) η, HasDerivAt g' (g'' v) v := fun v hv ↦ by
    have hpv : 1 + v ≠ 0 := (hpos v hv).ne'
    have hlin := hasDerivAt_one_add v
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w) - w + w ^ 2 / 2)
        (1 / (1 + v) - 1 + (2 * v ^ (2 - 1) * 1) / 2) v :=
      ((hlin.log hpv).sub (hasDerivAt_id v)).add (((hasDerivAt_id v).pow 2).div_const 2)
    have hq : HasDerivAt (fun w : ℝ ↦ w ^ 3 / (3 * (1 - η) ^ 3))
        ((3 * v ^ (3 - 1) * 1) / (3 * (1 - η) ^ 3)) v :=
      ((hasDerivAt_id v).pow 3).div_const (3 * (1 - η) ^ 3)
    refine (hq.sub h1).congr_deriv ?_
    dsimp [g'']
    field_simp [hpv, h1η.ne']
    ring
  have hnn : ∀ v ∈ Set.Icc (-η) η, 0 ≤ g'' v := fun v hv ↦ by
    dsimp [g'']
    rw [sub_nonneg]
    have h1 : (1 - η) ^ 3 ≤ 1 - η := by
      have hle1 : 1 - η ≤ 1 := by linarith
      have hsq1 : (1 - η) ^ 2 ≤ 1 := by nlinarith
      calc (1 - η) ^ 3 = (1 - η) * (1 - η) ^ 2 := by ring
        _ ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left hsq1 h1η.le
        _ = 1 - η := mul_one _
    have h2 : (1 - η) ^ 3 ≤ 1 + v := by linarith [hv.1]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (pow_pos h1η 3) h2
  have hg := nonneg_of_deriv_deriv_nonneg (by linarith) hη0 (by simp [g]) (by simp [g']) hd1 hd2 hnn
    hu_mem
  dsimp [g] at hg
  linarith

variable {X Y : Type*}

private lemma colMean_sub_cubic_eq_sum [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    colMean p W y - (1 / 2 * colRelMoment p W 2 y - 1 / 6 * colRelMoment p W 3 y) =
      ∑ x : X, (p x).toReal *
        ((1 + colRelDev p W x y) * Real.log (1 + colRelDev p W x y) -
          (colRelDev p W x y + (colRelDev p W x y) ^ 2 / 2 -
            (colRelDev p W x y) ^ 3 / 6)) := by
  have hm1 := colRelMoment_one p W y
  rw [colMean_def, colRelMoment_def, colRelMoment_def]
  rw [colRelMoment_def] at hm1
  have hterm : ∀ x : X,
      (p x).toReal *
        ((1 + colRelDev p W x y) * Real.log (1 + colRelDev p W x y) -
          (colRelDev p W x y + (colRelDev p W x y) ^ 2 / 2 -
            (colRelDev p W x y) ^ 3 / 6)) =
      posteriorWeight p W x y * natInfoDensity p W x y -
        (p x).toReal * (colRelDev p W x y) ^ 1 -
        1 / 2 * ((p x).toReal * (colRelDev p W x y) ^ 2) +
        1 / 6 * ((p x).toReal * (colRelDev p W x y) ^ 3) := fun x ↦ by
    rw [posteriorWeight_eq_mul_one_add_colRelDev p W x y hy,
      natInfoDensity_eq_log_one_add_colRelDev p W x y hy]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm1]
  ring

/-- Column-mean third-order expansion lower bound. -/
theorem colMean_sub_quadratic_cubic_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) (hη : η < 1) :
    0 ≤ colMean p W y - (1 / 2 * colRelMoment p W 2 y - 1 / 6 * colRelMoment p W 3 y) := by
  by_cases hy : channelOutputPMF p W y = 0
  · simp [colMean_def, posteriorWeight_def, colRelMoment_def, colRelDev_def, hy]
  · rw [colMean_sub_cubic_eq_sum p W y hy]
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mulLog_one_add_sub_cubic_nonneg (h x) hη)

/-- Column-mean third-order expansion upper bound. -/
theorem colMean_sub_quadratic_cubic_le [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) (hη : η < 1) :
    colMean p W y - (1 / 2 * colRelMoment p W 2 y - 1 / 6 * colRelMoment p W 3 y) ≤
      colRelMoment p W 4 y / (12 * (1 - η) ^ 3) := by
  by_cases hy : channelOutputPMF p W y = 0
  · simp [colMean_def, posteriorWeight_def, colRelMoment_def, colRelDev_def, hy]
  · rw [colMean_sub_cubic_eq_sum p W y hy, colRelMoment_def, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mulLog_one_add_sub_cubic_le (h x) hη) ENNReal.toReal_nonneg

/-- Aggregate skewness coefficient
$A_3(W, p) = (\sum_{y \in Y} (p W)(y) m_{3,y}) / \chi^2(X; Y)$. -/
def aggSkewness [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  (∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) / chiSqMutualInfo p W

lemma aggSkewness_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    aggSkewness p W =
      (∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) / chiSqMutualInfo p W := rfl

/-- Remainder $\varepsilon(W, p) = I(X; Y) / \chi^2(X; Y) - (\frac{1}{2} - \frac{1}{6} A_3)$. -/
def ratioExpansionRem [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  natMutualInfo p W / chiSqMutualInfo p W - (1 / 2 - (1 / 6) * aggSkewness p W)

lemma ratioExpansionRem_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    ratioExpansionRem p W =
      natMutualInfo p W / chiSqMutualInfo p W - (1 / 2 - (1 / 6) * aggSkewness p W) := rfl

private lemma natMutualInfo_sub_cubic_eq_sum [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W -
      (1 / 2 * chiSqMutualInfo p W -
        1 / 6 * ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) =
      ∑ y : Y, (channelOutputPMF p W y).toReal *
        (colMean p W y - (1 / 2 * colRelMoment p W 2 y - 1 / 6 * colRelMoment p W 3 y)) := by
  rw [natMutualInfo_eq_sum_mul_colMean, chiSqMutualInfo_eq_sum_colRelMoment_two,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Mutual-information third-order expansion lower bound. -/
theorem natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_nonneg [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη_le : concParam p W ≤ η) (hη_lt : η < 1) :
    0 ≤ natMutualInfo p W -
      (1 / 2 * chiSqMutualInfo p W -
        1 / 6 * ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hη_le
  rw [natMutualInfo_sub_cubic_eq_sum]
  exact Finset.sum_nonneg fun y _ ↦
    mul_nonneg ENNReal.toReal_nonneg (colMean_sub_quadratic_cubic_nonneg p W y (hdev · y) hη_lt)

/-- Mutual-information third-order expansion upper bound. -/
theorem natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_le [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη_le : concParam p W ≤ η) (hη_lt : η < 1) :
    natMutualInfo p W -
      (1 / 2 * chiSqMutualInfo p W -
        1 / 6 * ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y) ≤
      η ^ 2 / (12 * (1 - η) ^ 3) * chiSqMutualInfo p W := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη_lt
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hη_le
  rw [natMutualInfo_sub_cubic_eq_sum, chiSqMutualInfo_eq_sum_colRelMoment_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← mul_left_comm (channelOutputPMF p W y).toReal]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine (colMean_sub_quadratic_cubic_le p W y (hdev · y) hη_lt).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (colRelMoment_four_le_sq_mul_colRelMoment_two p W y (hdev · y)) (by positivity)

/-- **Theorem 1**:
$I(X; Y) / \chi^2(X; Y) = \frac{1}{2} - \frac{1}{6} A_3(W, p) + \varepsilon(W, p)$. -/
theorem natMutualInfo_div_chiSqMutualInfo_eq [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    natMutualInfo p W / chiSqMutualInfo p W =
      1 / 2 - (1 / 6) * aggSkewness p W + ratioExpansionRem p W := by
  rw [ratioExpansionRem_def]
  ring

/-- **Theorem 1**: $|A_3(W, p)| \le \eta$ when `concParam p W ≤ η`.
-/
theorem abs_aggSkewness_le [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ}
    (hη_le : concParam p W ≤ η) :
    |aggSkewness p W| ≤ η := by
  have hη0 : 0 ≤ η := (concParam_nonneg p W).trans hη_le
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η := fun x y ↦
    (abs_colRelDev_le_concParam p W x y).trans hη_le
  rcases eq_or_lt_of_le (chiSqMutualInfo_nonneg p W) with hchi0 | hchi_pos
  · simp [aggSkewness_def, ← hchi0, hη0]
  · rw [aggSkewness_def, abs_div, abs_of_pos hchi_pos, div_le_iff₀ hchi_pos]
    calc |∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y|
        ≤ ∑ y : Y, |(channelOutputPMF p W y).toReal * colRelMoment p W 3 y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Y, (channelOutputPMF p W y).toReal * (η * colRelMoment p W 2 y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left
            (abs_colRelMoment_three_le_mul_colRelMoment_two p W y (hdev · y))
            ENNReal.toReal_nonneg
      _ = η * chiSqMutualInfo p W := by
          rw [chiSqMutualInfo_eq_sum_colRelMoment_two, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma ratioExpansionRem_eq_div [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (hchi : 0 < chiSqMutualInfo p W) :
    ratioExpansionRem p W =
      (natMutualInfo p W -
        (1 / 2 * chiSqMutualInfo p W -
          1 / 6 * ∑ y : Y, (channelOutputPMF p W y).toReal * colRelMoment p W 3 y)) /
        chiSqMutualInfo p W := by
  rw [ratioExpansionRem_def, aggSkewness_def]
  field_simp [hchi.ne']

/-- **Theorem 1**: `0 ≤ ratioExpansionRem p W` when
`concParam p W ≤ η < 1` and `0 < chiSqMutualInfo p W`. -/
theorem ratioExpansionRem_nonneg [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    {η : ℝ} (hη_le : concParam p W ≤ η) (hη_lt : η < 1) (hchi : 0 < chiSqMutualInfo p W) :
    0 ≤ ratioExpansionRem p W := by
  rw [ratioExpansionRem_eq_div p W hchi]
  exact div_nonneg (natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_nonneg p W hη_le hη_lt)
    hchi.le

/-- **Theorem 1**:
$|\varepsilon(W, p)| \le \eta^2 / (12 (1 - \eta)^3)$ when `concParam p W ≤ η < 1` and
`0 < chiSqMutualInfo p W`. -/
theorem abs_ratioExpansionRem_le [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y)
    {η : ℝ} (hη_le : concParam p W ≤ η) (hη_lt : η < 1) (hchi : 0 < chiSqMutualInfo p W) :
    |ratioExpansionRem p W| ≤ η ^ 2 / (12 * (1 - η) ^ 3) := by
  rw [abs_of_nonneg (ratioExpansionRem_nonneg p W hη_le hη_lt hchi),
    ratioExpansionRem_eq_div p W hchi, div_le_iff₀ hchi]
  exact natMutualInfo_sub_half_chiSqMutualInfo_add_sixth_le p W hη_le hη_lt

/-- **Theorem 1**:
$|I(X; Y) / \chi^2(X; Y) - 1 / 2| \le \eta / 6 + \eta^2 / (12 (1 - \eta)^3)$. -/
theorem abs_natMutualInfo_div_chiSqMutualInfo_sub_half_le [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) {η : ℝ} (hη_le : concParam p W ≤ η) (hη_lt : η < 1)
    (hchi : 0 < chiSqMutualInfo p W) :
    |natMutualInfo p W / chiSqMutualInfo p W - 1 / 2| ≤
      η / 6 + η ^ 2 / (12 * (1 - η) ^ 3) := by
  have heq : natMutualInfo p W / chiSqMutualInfo p W - 1 / 2 =
      -(1 / 6 * aggSkewness p W) + ratioExpansionRem p W := by
    rw [ratioExpansionRem_def]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_ratioExpansionRem_le p W hη_le hη_lt hchi))
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_aggSkewness_le p W hη_le) (by norm_num)

/-- **Theorem 1**:
$\eta / 6 + \eta^2 / (12 (1 - \eta)^3) \to 0$ as $\eta \to 0$. -/
theorem tendsto_ratioExpansionBound_zero :
    Tendsto (fun η : ℝ ↦ η / 6 + η ^ 2 / (12 * (1 - η) ^ 3)) (𝓝 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun η : ℝ ↦ η / 6 + η ^ 2 / (12 * (1 - η) ^ 3)) 0 :=
    (continuousAt_id.div_const 6).add
      ((continuousAt_id.pow 2).div
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 3))
        (by norm_num))
  simpa using hcont.tendsto

/-- **Theorem 1**: $I(X; Y) / \chi^2(X; Y) \to 1 / 2$ uniformly as
$\eta \to 0$. -/
theorem exists_delta_abs_natMutualInfo_div_chiSqMutualInfo_sub_half_lt.{u, v}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
        (p : PMF X) (W : DiscreteChannel X Y),
        concParam p W ≤ δ → 0 < chiSqMutualInfo p W →
        |natMutualInfo p W / chiSqMutualInfo p W - 1 / 2| < ε := by
  have hmem : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (tendsto_ratioExpansionBound_zero hmem)
  refine ⟨min (r / 2) (1 / 2), lt_min (half_pos hr_pos) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro X Y _ _ p W hconc hchi
  set δ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hbound_lt : δ / 6 + δ ^ 2 / (12 * (1 - δ) ^ 3) < ε := by
    have hball : δ / 6 + δ ^ 2 / (12 * (1 - δ) ^ 3) ∈ Metric.ball (0 : ℝ) ε := hr hδ_mem
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    exact (le_abs_self _).trans_lt hball
  exact (abs_natMutualInfo_div_chiSqMutualInfo_sub_half_le p W hconc hδ_lt_one hchi).trans_lt
    hbound_lt

/-! ### 2. Remark 2 and Example 1: BSC and Z-channel -/

/-- Under uniform input, every output symbol of `binarySymmetricChannel p hp0 hp1` has marginal
probability `1 / 2`. -/
theorem toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (y : Bool) :
    (channelOutputPMF (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) y).toReal =
      1 / 2 := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_binarySymmetricChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
  cases y <;> simp <;> ring

/-- Centered relative deviation of `binarySymmetricChannel p hp0 hp1` under uniform input. -/
theorem colRelDev_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Bool) :
    colRelDev (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) x y =
      if y = x then 1 - 2 * p else 2 * p - 1 := by
  rw [colRelDev_def, toReal_binarySymmetricChannel_apply,
    toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel]
  split_ifs <;> ring

/-- **Remark 2**: for `binarySymmetricChannel p hp0 hp1` with uniform input,
`concParam = |1 - 2 * p|`. -/
theorem concParam_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    concParam (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) = |1 - 2 * p| := by
  have habs : ∀ x y : Bool,
      |colRelDev (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) x y| =
        |1 - 2 * p| := fun x y ↦ by
    rw [colRelDev_uniformFintype_binarySymmetricChannel]
    split_ifs
    · rfl
    · rw [← abs_neg, neg_sub]
  refine le_antisymm ?_ ?_
  · rw [concParam_le_iff _ _ (abs_nonneg _)]
    intro x y
    rw [habs]
  · rw [← habs true true]
    exact abs_colRelDev_le_concParam _ _ true true

@[simp, grind =]
theorem colRelMoment_three_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (y : Bool) :
    colRelMoment (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) 3 y = 0 := by
  rw [colRelMoment_def]
  simp_rw [colRelDev_uniformFintype_binarySymmetricChannel, PMF.uniformFintype_apply,
    Fintype.card_bool]
  cases y <;> simp <;> ring

@[simp, grind =]
theorem aggSkewness_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    aggSkewness (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) = 0 := by
  simp [aggSkewness_def]

/-- For `binarySymmetricChannel p hp0 hp1` with uniform input, $\chi^2(X; Y) = (1 - 2p)^2$. -/
theorem chiSqMutualInfo_uniformFintype_binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    chiSqMutualInfo (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) =
      (1 - 2 * p) ^ 2 := by
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two]
  have hm2 : ∀ y : Bool,
      colRelMoment (PMF.uniformFintype Bool) (binarySymmetricChannel p hp0 hp1) 2 y =
        (1 - 2 * p) ^ 2 := fun y ↦ by
    rw [colRelMoment_def]
    simp_rw [colRelDev_uniformFintype_binarySymmetricChannel, PMF.uniformFintype_apply,
      Fintype.card_bool]
    cases y <;> simp <;> ring
  simp_rw [hm2, toReal_channelOutputPMF_uniformFintype_binarySymmetricChannel]
  simp

/-- **Remark 2**: for `binarySymmetricChannel p` ($p \in (0, 1) \setminus
\{1/2\}$) under uniform input,
$|I(X; Y) / \chi^2(X; Y) - 1 / 2| \le \eta^2 / (12 (1 - \eta)^3)$ with $\eta = |1 - 2p|$. -/
theorem abs_natMutualInfo_div_chiSqMutualInfo_sub_half_uniformFintype_binarySymmetricChannel_le
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) :
    let W := binarySymmetricChannel p hp0.le hp1.le
    let u := PMF.uniformFintype Bool
    let η := |1 - 2 * p|
    |natMutualInfo u W / chiSqMutualInfo u W - 1 / 2| ≤ η ^ 2 / (12 * (1 - η) ^ 3) := by
  dsimp only
  have hη_le : concParam (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0.le hp1.le) ≤ |1 - 2 * p| :=
    (concParam_uniformFintype_binarySymmetricChannel p hp0.le hp1.le).le
  have hη_lt : |1 - 2 * p| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hchi : 0 < chiSqMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0.le hp1.le) := by
    rw [chiSqMutualInfo_uniformFintype_binarySymmetricChannel]
    refine sq_pos_of_ne_zero ?_
    intro h
    apply hp_half
    linarith
  have heq : natMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0.le hp1.le) /
      chiSqMutualInfo (PMF.uniformFintype Bool)
      (binarySymmetricChannel p hp0.le hp1.le) - 1 / 2 =
      ratioExpansionRem (PMF.uniformFintype Bool)
        (binarySymmetricChannel p hp0.le hp1.le) := by
    rw [ratioExpansionRem_def, aggSkewness_uniformFintype_binarySymmetricChannel]
    ring
  rw [heq]
  exact abs_ratioExpansionRem_le _ _ hη_le hη_lt hchi

/-- **Example 1**: for $\mathrm{BSC}(9/20)$ with uniform input, $\eta = 1/10$.
-/
theorem concParam_uniformFintype_binarySymmetricChannel_nine_twentieths :
    concParam (PMF.uniformFintype Bool)
      (binarySymmetricChannel (9 / 20) (by norm_num) (by norm_num)) = 1 / 10 := by
  rw [concParam_uniformFintype_binarySymmetricChannel]
  norm_num

/-- **Example 1**: for $\mathrm{BSC}(9/20)$ ($\eta = 1 / 10$), the general
Theorem 1 bound evaluates to $\eta / 6 + \eta^2 / (12 (1 - \eta)^3) = 779 / 43740 \approx 0.0178$,
while the symmetric Remark 2 bound evaluates to $\eta^2 / (12 (1 - \eta)^3) = 5 / 4374 \approx
0.00114$, giving $|I(X; Y) / \chi^2(X; Y) - 1 / 2| \le 5 / 4374$. -/
theorem ratioExpansionBound_binarySymmetricChannel_nine_twentieths_le :
    let W := binarySymmetricChannel (9 / 20) (by norm_num) (by norm_num)
    let u := PMF.uniformFintype Bool
    let η : ℝ := 1 / 10
    η / 6 + η ^ 2 / (12 * (1 - η) ^ 3) = 779 / 43740 ∧
      η ^ 2 / (12 * (1 - η) ^ 3) = 5 / 4374 ∧
      |natMutualInfo u W / chiSqMutualInfo u W - 1 / 2| ≤ 5 / 4374 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hsym :=
    abs_natMutualInfo_div_chiSqMutualInfo_sub_half_uniformFintype_binarySymmetricChannel_le
      (p := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsym
  refine hsym.trans ?_
  norm_num

/-- **Example 1**: for $\mathrm{BSC}(0.45)$ with uniform input,
$|I(X; Y) / \chi^2(X; Y) - 1 / 2| \le 0.017$. -/
theorem
    abs_natMutualInfo_div_chiSqMutualInfo_sub_half_bsc_nine_twentieths_le_seventeen_thousandths :
    let W := binarySymmetricChannel (9 / 20) (by norm_num) (by norm_num)
    let u := PMF.uniformFintype Bool
    |natMutualInfo u W / chiSqMutualInfo u W - 1 / 2| ≤ 17 / 1000 := by
  dsimp only
  exact ratioExpansionBound_binarySymmetricChannel_nine_twentieths_le.2.2.trans (by norm_num)

/-- Binary Z-channel $Z(q)$ on `Bool` for crossover probability $q \in [0, 1]$. -/
def zChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : DiscreteChannel Bool Bool :=
  InformationTheory.binaryAsymmetricChannel 0 q le_rfl zero_le_one hq0 hq1

lemma zChannel_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    zChannel q hq0 hq1 =
      InformationTheory.binaryAsymmetricChannel 0 q le_rfl zero_le_one hq0 hq1 := rfl

@[simp, grind =]
theorem zChannel_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : Bool) :
    zChannel q hq0 hq1 x y =
      ENNReal.ofReal (if x then (if y then 1 - q else q) else (if y then 0 else 1)) := by
  rw [zChannel_def, binaryAsymmetricChannel_apply]
  cases x <;> cases y <;> simp

/-- Real-valued pointwise transition probability of `zChannel q hq0 hq1`. -/
theorem toReal_zChannel_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x y : Bool) :
    (zChannel q hq0 hq1 x y).toReal =
      if x then (if y then 1 - q else q) else (if y then 0 else 1) := by
  rw [zChannel_def, toReal_binaryAsymmetricChannel_apply]
  cases x <;> cases y <;> simp

/-- **Example 1**: for `zChannel q hq0 hq1` with $q < 1$ under uniform input,
`concParam = 1`. -/
theorem concParam_uniformFintype_zChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    concParam (PMF.uniformFintype Bool) (zChannel q hq0 hq1.le) = 1 := by
  have hs_false : (channelOutputPMF (PMF.uniformFintype Bool)
      (zChannel q hq0 hq1.le) false).toReal = (1 + q) / 2 := by
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_zChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
    simp
    ring
  have hs_true : (channelOutputPMF (PMF.uniformFintype Bool)
      (zChannel q hq0 hq1.le) true).toReal = (1 - q) / 2 := by
    rw [toReal_channelOutputPMF_apply]
    simp_rw [toReal_zChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
    simp
    ring
  have h1q_pos : 0 < 1 + q := by linarith
  have h1subq_pos : 0 < 1 - q := sub_pos.mpr hq1
  refine le_antisymm ?_ ?_
  · rw [concParam_le_iff _ _ zero_le_one]
    intro x y
    rw [colRelDev_def, toReal_zChannel_apply]
    cases x <;> cases y
    · rw [hs_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrew : (1 - (1 + q) / 2) / ((1 + q) / 2) = (1 - q) / (1 + q) := by
        field_simp [h1q_pos.ne']
        ring
      rw [hrew, abs_of_pos (div_pos h1subq_pos h1q_pos), div_le_one h1q_pos]
      linarith
    · rw [hs_true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrew : (0 - (1 - q) / 2) / ((1 - q) / 2) = -1 := by
        field_simp [h1subq_pos.ne']
        ring
      rw [hrew, abs_neg, abs_one]
    · rw [hs_false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hrew : (q - (1 + q) / 2) / ((1 + q) / 2) = -(1 - q) / (1 + q) := by
        field_simp [h1q_pos.ne']
        ring
      rw [hrew, neg_div, abs_neg, abs_of_pos (div_pos h1subq_pos h1q_pos), div_le_one h1q_pos]
      linarith
    · rw [hs_true]
      simp only [↓reduceIte]
      have hrew : (1 - q - (1 - q) / 2) / ((1 - q) / 2) = 1 := by
        field_simp [h1subq_pos.ne']
        ring
      rw [hrew, abs_one]
  · have htrue : |colRelDev (PMF.uniformFintype Bool) (zChannel q hq0 hq1.le) true true| = 1 := by
      rw [colRelDev_def, toReal_zChannel_apply, hs_true]
      simp only [↓reduceIte]
      have hrew : (1 - q - (1 - q) / 2) / ((1 - q) / 2) = 1 := by
        field_simp [h1subq_pos.ne']
        ring
      rw [hrew, abs_one]
    exact htrue.symm.le.trans (abs_colRelDev_le_concParam _ _ true true)

/-- **Example 1**: for $Z(3/10)$ under uniform input, `concParam < 1` fails.
-/
theorem not_concParam_uniformFintype_zChannel_three_tenths_lt_one :
    ¬ (concParam (PMF.uniformFintype Bool)
        (zChannel (3 / 10) (by norm_num) (by norm_num)) < 1) := by
  rw [concParam_uniformFintype_zChannel (3 / 10) (by norm_num) (by norm_num)]
  exact lt_irrefl 1

private lemma toReal_channelOutputPMF_uniformFintype_zChannel_false (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool) (zChannel q hq0 hq1) false).toReal =
      (1 + q) / 2 := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_zChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
  simp
  ring

private lemma toReal_channelOutputPMF_uniformFintype_zChannel_true (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool) (zChannel q hq0 hq1) true).toReal =
      (1 - q) / 2 := by
  rw [toReal_channelOutputPMF_apply]
  simp_rw [toReal_zChannel_apply, PMF.uniformFintype_apply, Fintype.card_bool]
  simp
  ring

/-- **Example 1**: for `zChannel q hq0 hq1` ($q < 1$) with uniform input,
$\chi^2(X; Y) = (1 - q) / (1 + q)$ (so $\chi^2 = 7 / 13$ at $q = 3 / 10$). -/
theorem chiSqMutualInfo_uniformFintype_zChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    chiSqMutualInfo (PMF.uniformFintype Bool) (zChannel q hq0 hq1.le) = (1 - q) / (1 + q) := by
  have h1q : 1 + q ≠ 0 := by linarith
  have h1subq : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rw [chiSqMutualInfo_def, Fintype.sum_bool]
  simp_rw [colVar_def, Fintype.sum_bool, toReal_zChannel_apply, PMF.uniformFintype_apply,
    Fintype.card_bool, toReal_channelOutputPMF_uniformFintype_zChannel_true,
    toReal_channelOutputPMF_uniformFintype_zChannel_false]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  field_simp [h1q, h1subq]
  ring

/-- **Example 1**: for `zChannel q hq0 hq1` with uniform input,
$I(X; Y) = h_b((1 - q) / 2) - \frac{1}{2} h_b(q)$. -/
theorem natMutualInfo_uniformFintype_zChannel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    natMutualInfo (PMF.uniformFintype Bool) (zChannel q hq0 hq1) =
      Real.binEntropy ((1 - q) / 2) - (1 / 2) * Real.binEntropy q := by
  rw [natMutualInfo_eq_sub_pmfShannonEntropyReal]
  have hout : pmfShannonEntropyReal
      (channelOutputPMF (PMF.uniformFintype Bool) (zChannel q hq0 hq1)) =
      Real.binEntropy ((1 - q) / 2) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
      toReal_channelOutputPMF_uniformFintype_zChannel_true,
      toReal_channelOutputPMF_uniformFintype_zChannel_false,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hsub : 1 - (1 - q) / 2 = (1 + q) / 2 := by ring
    rw [hsub]
  have hcond : (∑ x : Bool, (PMF.uniformFintype Bool x).toReal *
      pmfShannonEntropyReal (zChannel q hq0 hq1 x)) = (1 / 2) * Real.binEntropy q := by
    rw [Fintype.sum_bool]
    simp_rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_zChannel_apply,
      PMF.uniformFintype_apply, Fintype.card_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.negMulLog_zero, Real.negMulLog_one, add_zero, mul_zero]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring
  rw [hout, hcond]

end RatioExpansionAndBenchmarks

end Papers.arxiv_2608_17305

end
