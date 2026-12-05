module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.TimeSeries.MixingMoments

import Mathlib.Analysis.MeanInequalities

/-!
# Hansen's Truncation Decomposition and $L^1$ / Markov Partial-Sum Bounds

Formalizes the truncation core (`TruncationCore`) for Hansen's strong-mixing $L^1$ and Markov
partial-sum bounds (`arXiv:2610.15974v1`, Lemma 2.2 and Remark 2.3).

## Main declarations

* `Papers.«arxiv-2610.15974».one_sub_posPart_one_sub_eq_min`
* `Papers.«arxiv-2610.15974».integral_abs_avg_shifted_le_of_sum_alphaMixing_le`
* `Papers.«arxiv-2610.15974».measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 2
(`\label{lem:Hansen}`, `\label{eq:decomp}`, `\label{eq:final-bound}`).

-/

@[expose] public section

open Filter Finset MeasureTheory

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

/-- The positive-part exponent factor $1 - (1 - a)_+$ equals $\min(a, 1)$ for every real $a$. -/
theorem one_sub_posPart_one_sub_eq_min (a : ℝ) :
    1 - max (0 : ℝ) (1 - a) = min a 1 := by
  rcases le_total (0 : ℝ) (1 - a) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]
    ring

private lemma sum_le_sum_range_of_injOn {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) {s : Finset ℕ}
    {g : ℕ → ℕ} {n : ℕ} (hinj : Set.InjOn g ↑s) (hlt : ∀ l ∈ s, g l < n) :
    ∑ l ∈ s, f (g l) ≤ ∑ d ∈ Finset.range n, f d := by
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d _ _ ↦ hf d
  rcases Finset.mem_image.mp hd with ⟨l, hl, rfl⟩
  exact Finset.mem_range.mpr (hlt l hl)

private lemma sum_Icc_sum_Icc_natDist_le {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, f ((k - l) + (l - k)) ≤
      2 * (n : ℝ) * ∑ d ∈ Finset.range n, f d := by
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∑ l ∈ Finset.Icc 1 n, f ((k - l) + (l - k)) ≤ 2 * ∑ d ∈ Finset.range n, f d := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun l ↦ l ≤ k)]
    have hle₁ : ∑ l ∈ {l ∈ Finset.Icc 1 n | l ≤ k}, f ((k - l) + (l - k)) ≤
        ∑ d ∈ Finset.range n, f d := by
      rw [Finset.sum_congr rfl fun l hl ↦ by
        have := (Finset.mem_filter.mp hl).2; rw [show (k - l) + (l - k) = k - l by omega]]
      refine sum_le_sum_range_of_injOn hf (fun l₁ hl₁ l₂ hl₂ heq ↦ ?_) fun l hl ↦ ?_
      · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hl₁ hl₂; omega
      · have := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1; omega
    have hle₂ : ∑ l ∈ {l ∈ Finset.Icc 1 n | ¬ l ≤ k}, f ((k - l) + (l - k)) ≤
        ∑ d ∈ Finset.range n, f d := by
      rw [Finset.sum_congr rfl fun l hl ↦ by
        have := (Finset.mem_filter.mp hl).2; rw [show (k - l) + (l - k) = l - k by omega]]
      refine sum_le_sum_range_of_injOn hf (fun l₁ hl₁ l₂ hl₂ heq ↦ ?_) fun l hl ↦ ?_
      · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hl₁ hl₂; omega
      · have := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1; omega
    linarith
  refine (Finset.sum_le_sum hinner).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show n + 1 - 1 = n by omega]; ring

/-! ### Truncation decomposition, covariance control, and Markov inequality -/

section TruncationCore

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private noncomputable def hansenTrunc (M x : ℝ) : ℝ :=
  ({y : ℝ | |y| < M}).indicator id x

private lemma measurable_hansenTrunc (M : ℝ) : Measurable (hansenTrunc M) :=
  measurable_id.indicator (measurableSet_lt continuous_abs.measurable measurable_const)

private lemma abs_hansenTrunc_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |hansenTrunc M x| ≤ M := by
  simp only [hansenTrunc, Set.indicator, Set.mem_ofPred_eq, id_eq]
  split_ifs with hx
  · exact hx.le
  · simpa only [abs_zero] using hM

private lemma abs_sub_hansenTrunc_le_rpow {M r : ℝ} (hM : 0 < M) (hr : 1 < r) (x : ℝ) :
    |x - hansenTrunc M x| ≤ |x| ^ r * M ^ (-(r - 1)) := by
  simp only [hansenTrunc, Set.indicator, Set.mem_ofPred_eq, id_eq]
  split_ifs with hx
  · rw [sub_self, abs_zero]
    positivity
  · have hge : M ≤ |x| := not_lt.mp hx
    have hx_pos : 0 < |x| := hM.trans_le hge
    rw [sub_zero]
    have hpow : M ^ (r - 1) ≤ |x| ^ (r - 1) :=
      Real.rpow_le_rpow hM.le hge (by linarith)
    calc
      |x| = |x| * (M ^ (r - 1) * M ^ (-(r - 1))) := by
        rw [← Real.rpow_add hM, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ |x| * (|x| ^ (r - 1) * M ^ (-(r - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hM.le _)) hx_pos.le
      _ = (|x| ^ (1 : ℝ) * |x| ^ (r - 1)) * M ^ (-(r - 1)) := by
        rw [Real.rpow_one]
        ring
      _ = |x| ^ r * M ^ (-(r - 1)) := by
        rw [← Real.rpow_add hx_pos, show (1 : ℝ) + (r - 1) = r by ring]

private lemma integrable_of_rpow_mom [IsProbabilityMeasure μ] {f : Ω → ℝ} {r : ℝ}
    (hf_meas : Measurable f) (hr : 1 < r) (hf_mom : Integrable (fun ω ↦ |f ω| ^ r) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf_mom).mono' hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg (f ω)) r]
  · have hpow : |f ω| ≤ |f ω| ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hr.le
    linarith

private lemma measureReal_ge_le_mul_inv_integral [IsFiniteMeasure μ] {f : Ω → ℝ} {δ : ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ) (hδ : 0 < δ) :
    μ.real {ω | δ ≤ f ω} ≤ (∫ ω, f ω ∂μ) * δ⁻¹ := by
  let S : Set Ω := {ω | δ ≤ f ω}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const hf_meas
  have hpt : ∀ ω, S.indicator (fun _ ↦ δ) ω ≤ f ω := fun ω ↦ by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]; exact hω
    · simpa only [Set.indicator_of_notMem hω] using hf_nn ω
  have hint_le : μ.real S * δ ≤ ∫ ω, f ω ∂μ := by
    calc
      μ.real S * δ = ∫ ω, S.indicator (fun _ ↦ δ) ω ∂μ := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ ω, f ω ∂μ := integral_mono ((integrable_const δ).indicator hS_meas) hf_int hpt
  exact (le_mul_inv_iff₀ hδ).mpr hint_le

private noncomputable def hansenCentered (M : ℝ) (X : ℕ → Ω → ℝ) (μ : Measure Ω)
    (j : ℕ) (ω : Ω) : ℝ :=
  hansenTrunc M (X j ω) - ∫ ω', hansenTrunc M (X j ω') ∂μ

private lemma abs_hansenCentered_le [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (j : ℕ) (ω : Ω) :
    |hansenCentered M X μ j ω| ≤ 2 * M := by
  have hT_int : Integrable (fun ω' ↦ hansenTrunc M (X j ω')) μ :=
    Integrable.of_bound ((measurable_hansenTrunc M).comp (hX_meas j)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω' ↦ by
        simpa only [Real.norm_eq_abs] using abs_hansenTrunc_le hM (X j ω'))
  have hmean : |∫ ω', hansenTrunc M (X j ω') ∂μ| ≤ M := by
    calc
      |∫ ω', hansenTrunc M (X j ω') ∂μ| ≤ ∫ ω', |hansenTrunc M (X j ω')| ∂μ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω' ↦ hansenTrunc M (X j ω'))
      _ ≤ ∫ _, M ∂μ := integral_mono hT_int.abs (integrable_const M)
          (fun ω' ↦ abs_hansenTrunc_le hM (X j ω'))
      _ = M := by rw [integral_const, probReal_univ, one_smul]
  dsimp only [hansenCentered]
  linarith [abs_sub (hansenTrunc M (X j ω)) (∫ ω', hansenTrunc M (X j ω') ∂μ),
    abs_hansenTrunc_le hM (X j ω)]

private lemma memLp_hansenCentered [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (j : ℕ) :
    MemLp (hansenCentered M X μ j) 2 μ :=
  MemLp.of_bound (((measurable_hansenTrunc M).comp (hX_meas j)).sub
      measurable_const).aestronglyMeasurable (2 * M)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_hansenCentered_le hM hX_meas j ω)

private lemma integral_hansenCentered_eq_zero [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (j : ℕ) :
    ∫ ω, hansenCentered M X μ j ω ∂μ = 0 := by
  have hT_int : Integrable (fun ω' ↦ hansenTrunc M (X j ω')) μ :=
    Integrable.of_bound ((measurable_hansenTrunc M).comp (hX_meas j)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω' ↦ by
        simpa only [Real.norm_eq_abs] using abs_hansenTrunc_le hM (X j ω'))
  simp only [hansenCentered]
  rw [integral_sub hT_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_abs_sub_hansenCentered_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {M : ℝ} (hM : 0 < M) (j : ℕ) :
    ∫ ω, |X j ω - hansenCentered M X μ j ω| ∂μ ≤
      2 * (∫ ω, |X 0 ω| ^ r ∂μ) * M ^ (-(r - 1)) := by
  have hXj_int : Integrable (X j) μ :=
    (hX_id j).integrable_iff.mpr (integrable_of_rpow_mom (hX_meas 0) hr hX_mom)
  have hT_int : Integrable (fun ω ↦ hansenTrunc M (X j ω)) μ :=
    Integrable.of_bound ((measurable_hansenTrunc M).comp (hX_meas j)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_hansenTrunc_le hM.le (X j ω))
  let R : Ω → ℝ := fun ω ↦ X j ω - hansenTrunc M (X j ω)
  have hR_int : Integrable R μ := hXj_int.sub hT_int
  have hTR_zero : (∫ ω', hansenTrunc M (X j ω') ∂μ) + ∫ ω', R ω' ∂μ = 0 := by
    rw [← integral_add hT_int hR_int,
      show (fun ω' ↦ hansenTrunc M (X j ω') + R ω') = X j from funext fun _ ↦ add_sub_cancel _ _,
      (hX_id j).integral_eq, hX_zero]
  have hZ_int : Integrable (fun ω ↦ X j ω - hansenCentered M X μ j ω) μ :=
    hXj_int.sub ((memLp_hansenCentered hM.le hX_meas j).integrable one_le_two)
  have hpt : ∀ ω, |X j ω - hansenCentered M X μ j ω| ≤ |R ω| + |∫ ω', R ω' ∂μ| := fun ω ↦ by
    rw [show X j ω - hansenCentered M X μ j ω = R ω - ∫ ω', R ω' ∂μ by
      dsimp only [hansenCentered, R]; linarith]
    exact abs_sub _ _
  have habs_R : |∫ ω', R ω' ∂μ| ≤ ∫ ω, |R ω| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm R
  have hZ_le : ∫ ω, |X j ω - hansenCentered M X μ j ω| ∂μ ≤ 2 * ∫ ω, |R ω| ∂μ := by
    have h1 := integral_mono hZ_int.abs (hR_int.abs.add (integrable_const _)) hpt
    rw [integral_add' hR_int.abs (integrable_const _), integral_const, probReal_univ,
      one_smul] at h1
    linarith
  have hid_r : IdentDistrib (fun ω ↦ |X j ω| ^ r) (fun ω ↦ |X 0 ω| ^ r) μ μ :=
    (hX_id j).comp ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable)
  have hR_le : ∫ ω, |R ω| ∂μ ≤ (∫ ω, |X 0 ω| ^ r ∂μ) * M ^ (-(r - 1)) := by
    calc
      ∫ ω, |R ω| ∂μ ≤ ∫ ω, |X j ω| ^ r * M ^ (-(r - 1)) ∂μ :=
        integral_mono hR_int.abs ((hid_r.integrable_iff.mpr hX_mom).mul_const _)
          (fun ω ↦ abs_sub_hansenTrunc_le_rpow hM hr (X j ω))
      _ = (∫ ω, |X 0 ω| ^ r ∂μ) * M ^ (-(r - 1)) := by
        rw [integral_mul_const, hid_r.integral_eq]
  linarith

private lemma integral_mul_hansenCentered_le [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (m k l : ℕ) :
    ∫ ω, hansenCentered M X μ (m + k) ω * hansenCentered M X μ (m + l) ω ∂μ ≤
      16 * M ^ 2 * natProcessAlphaMixing X μ ((k - l) + (l - k)) := by
  let Y := hansenCentered M X μ
  have hcov_eq : cov[Y (m + k), Y (m + l); μ] = ∫ ω, Y (m + k) ω * Y (m + l) ω ∂μ := by
    rw [covariance_eq_sub (memLp_hansenCentered hM hX_meas (m + k))
      (memLp_hansenCentered hM hX_meas (m + l)),
      integral_hansenCentered_eq_zero hM hX_meas (m + k), zero_mul, sub_zero]
    rfl
  have hord : ∀ s d : ℕ, |cov[Y s, Y (s + d); μ]| ≤ 16 * M ^ 2 * natProcessAlphaMixing X μ d := by
    intro s d
    have hUs : StronglyMeasurable[natPastSigma X s] (Y s) :=
      (((measurable_hansenTrunc M).sub measurable_const).comp
        (measurable_natPastSigma_self X s)).stronglyMeasurable
    have hVsd : StronglyMeasurable[natFutureSigma X (s + d)] (Y (s + d)) :=
      (((measurable_hansenTrunc M).sub measurable_const).comp
        (measurable_natFutureSigma_self X (s + d))).stronglyMeasurable
    have hcov_le := abs_covariance_le_four_mul_alphaMixing (μ := μ)
      (natPastSigma_le hX_meas s) (natFutureSigma_le hX_meas (s + d)) hUs hVsd
      (Filter.Eventually.of_forall (abs_hansenCentered_le hM hX_meas s))
      (Filter.Eventually.of_forall (abs_hansenCentered_le hM hX_meas (s + d)))
    have hα_le := alphaMixing_natPastSigma_natFutureSigma_le X μ s d
    have h4M : 0 ≤ (2 * M) * (2 * M) := by positivity
    linarith [hcov_le, show 4 * natProcessAlphaMixing X μ d * (2 * M) * (2 * M) =
      16 * M ^ 2 * natProcessAlphaMixing X μ d by ring, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_le (by norm_num : (0 : ℝ) ≤ 4)) h4M]
  rw [← hcov_eq]
  rcases le_total l k with hlk | hkl
  · rw [covariance_comm, show m + k = (m + l) + (k - l) by omega,
      show (k - l) + (l - k) = k - l by omega]
    exact (le_abs_self _).trans (hord (m + l) (k - l))
  · rw [show m + l = (m + k) + (l - k) by omega, show (k - l) + (l - k) = l - k by omega]
    exact (le_abs_self _).trans (hord (m + k) (l - k))

/-- General Hansen $L^1$ bound given an explicit upper bound `Sα` on the initial mixing sum. -/
lemma integral_abs_avg_shifted_le_of_sum_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {Sα : ℝ} (hSα : 0 ≤ Sα) (τ : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hα_sum : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤ Sα) :
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
      Real.sqrt (32 * Sα) * (n : ℝ) ^ (τ - 1 / 2) +
        2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (n : ℝ) ^ τ
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn_pos τ
  have hXj_int : ∀ j, Integrable (X j) μ := fun j ↦
    (hX_id j).integrable_iff.mpr (integrable_of_rpow_mom (hX_meas 0) hr hX_mom)
  let Y : ℕ → Ω → ℝ := hansenCentered M X μ
  let Z : ℕ → Ω → ℝ := fun j ω ↦ X j ω - Y j ω
  have hY_memLp : ∀ j, MemLp (Y j) 2 μ := memLp_hansenCentered hM_pos.le hX_meas
  have hZ_int : ∀ j, Integrable (Z j) μ := fun j ↦
    (hXj_int j).sub ((hY_memLp j).integrable one_le_two)
  let S' : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Icc 1 n, Y (m + k) ω
  have hS'_memLp : MemLp S' 2 μ := memLp_finsetSum (Finset.Icc 1 n) fun k _ ↦ hY_memLp (m + k)
  have hS'_int : Integrable S' μ := hS'_memLp.integrable one_le_two
  have hS'_sq_int : Integrable (fun ω ↦ S' ω ^ 2) μ := hS'_memLp.integrable_sq
  have hL1_sq : (∫ ω, |S' ω| ∂μ) ^ 2 ≤ ∫ ω, S' ω ^ 2 ∂μ := by
    let μS : ℝ := ∫ ω, |S' ω| ∂μ
    have hsub_int : Integrable (fun ω ↦ S' ω ^ 2 - 2 * μS * |S' ω|) μ :=
      hS'_sq_int.sub (hS'_int.abs.const_mul (2 * μS))
    have hnn : 0 ≤ ∫ ω, (S' ω ^ 2 - 2 * μS * |S' ω| + μS ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ by
        simp only [Pi.zero_apply]; nlinarith [sq_nonneg (|S' ω| - μS), sq_abs (S' ω)]
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hS'_sq_int (hS'_int.abs.const_mul (2 * μS)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hnn
    nlinarith
  have hS'_L2_le : ∫ ω, S' ω ^ 2 ∂μ ≤ 32 * Sα * M ^ 2 * (n : ℝ) := by
    have hprod_int : ∀ k l : ℕ, Integrable (fun ω ↦ Y (m + k) ω * Y (m + l) ω) μ := fun k l ↦
      (hY_memLp (m + k)).integrable_mul (hY_memLp (m + l))
    have hexpand : ∫ ω, S' ω ^ 2 ∂μ =
        ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, ∫ ω, Y (m + k) ω * Y (m + l) ω ∂μ := by
      rw [show (fun ω ↦ S' ω ^ 2) = fun ω ↦ ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
          Y (m + k) ω * Y (m + l) ω from funext fun _ ↦ by simp only [S', sq, Finset.sum_mul_sum],
        integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hprod_int k l]
      exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hprod_int k l
    rw [hexpand]
    calc
      ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n, ∫ ω, Y (m + k) ω * Y (m + l) ω ∂μ ≤
          16 * M ^ 2 * ∑ k ∈ Finset.Icc 1 n, ∑ l ∈ Finset.Icc 1 n,
            natProcessAlphaMixing X μ ((k - l) + (l - k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ (Finset.sum_le_sum fun l _ ↦
          integral_mul_hansenCentered_le hM_pos.le hX_meas m k l).trans_eq ?_
        exact (Finset.mul_sum _ _ _).symm
      _ ≤ 16 * M ^ 2 * (2 * (n : ℝ) * Sα) :=
        mul_le_mul_of_nonneg_left
          ((sum_Icc_sum_Icc_natDist_le (natProcessAlphaMixing_nonneg X μ) hn).trans
            (mul_le_mul_of_nonneg_left hα_sum (by positivity))) (by positivity)
      _ = 32 * Sα * M ^ 2 * (n : ℝ) := by ring
  have hS'_L1_le : ∫ ω, |S' ω| ∂μ ≤ Real.sqrt (32 * Sα) * M * Real.sqrt (n : ℝ) := by
    let B₁ : ℝ := Real.sqrt (32 * Sα) * M * Real.sqrt (n : ℝ)
    have hB₁_nn : 0 ≤ B₁ := by positivity
    have hL1_nn : 0 ≤ ∫ ω, |S' ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    have hB₁_sq : B₁ ^ 2 = 32 * Sα * M ^ 2 * (n : ℝ) := by
      calc
        B₁ ^ 2 = Real.sqrt (32 * Sα) ^ 2 * M ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = 32 * Sα * M ^ 2 * (n : ℝ) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    have hsq_le : (∫ ω, |S' ω| ∂μ) ^ 2 ≤ B₁ ^ 2 := hL1_sq.trans (hS'_L2_le.trans_eq hB₁_sq.symm)
    by_contra! hgt; nlinarith
  have havg_S' : (1 / (n : ℝ)) * ∫ ω, |S' ω| ∂μ ≤
      Real.sqrt (32 * Sα) * (n : ℝ) ^ (τ - 1 / 2) := by
    calc
      (1 / (n : ℝ)) * ∫ ω, |S' ω| ∂μ ≤
          (1 / (n : ℝ)) * (Real.sqrt (32 * Sα) * M * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hS'_L1_le (by positivity)
      _ = Real.sqrt (32 * Sα) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ τ * (n : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one (n : ℝ), Real.sqrt_eq_rpow (n : ℝ)]
        dsimp only [M]; ring
      _ = Real.sqrt (32 * Sα) * (n : ℝ) ^ (τ - 1 / 2) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          show (-1 : ℝ) + τ + 1 / 2 = τ - 1 / 2 by ring]
  have hZ_each : ∀ j, ∫ ω, |Z j ω| ∂μ ≤ 2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)) := by
    intro j
    have hM_rpow : M ^ (-(r - 1)) = (n : ℝ) ^ (-τ * (r - 1)) := by
      rw [← Real.rpow_mul hn_pos.le, show τ * -(r - 1) = -τ * (r - 1) by ring]
    exact (integral_abs_sub_hansenCentered_le hX_meas hX_id hX_zero hr hX_mom hM_pos j).trans_eq
      (by rw [hM_rpow])
  have havg_Z : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, ∫ ω, |Z (m + k) ω| ∂μ ≤
      2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)) := by
    calc
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, ∫ ω, |Z (m + k) ω| ∂μ ≤
          (1 / (n : ℝ)) * ((n : ℝ) * (2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)))) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hZ_each (m + k))
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
      _ = 2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)) := by field_simp [hn_pos.ne']
  have hsumX_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, X (m + k) ω) μ :=
    integrable_finsetSum _ fun k _ ↦ hXj_int (m + k)
  have hsumZ_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, |Z (m + k) ω|) μ :=
    integrable_finsetSum _ fun k _ ↦ (hZ_int (m + k)).abs
  have hint_le : ∫ ω, |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
      (∫ ω, |S' ω| ∂μ) + ∑ k ∈ Finset.Icc 1 n, ∫ ω, |Z (m + k) ω| ∂μ := by
    refine (integral_mono hsumX_int.abs (hS'_int.abs.add hsumZ_int) fun ω ↦ ?_).trans_eq ?_
    · rw [show (∑ k ∈ Finset.Icc 1 n, X (m + k) ω) = S' ω + ∑ k ∈ Finset.Icc 1 n, Z (m + k) ω
        by simp only [S', Z, ← Finset.sum_add_distrib, add_sub_cancel]]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    · rw [integral_add' hS'_int.abs hsumZ_int, integral_finsetSum _ fun k _ ↦ (hZ_int (m + k)).abs]
  rw [integral_const_mul]
  exact ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (mul_add _ _ _)).trans
    (add_le_add havg_S' havg_Z)

/-- Markov tail bound deduced from an $L^1$ bound `B` on the shifted partial average. -/
lemma measureReal_abs_avg_shifted_ge_le_of_integral_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    (m n : ℕ) {B δ : ℝ} (hδ : 0 < δ)
    (hL1 : ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤ B) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤ B * δ⁻¹ := by
  have hX0_int : Integrable (X 0) μ := integrable_of_rpow_mom (hX_meas 0) hr hX_mom
  let f : Ω → ℝ := fun ω ↦ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|
  have hf_meas : Measurable f :=
    measurable_const.mul (continuous_abs.measurable.comp
      (Finset.measurable_sum (Finset.Icc 1 n) fun k _ ↦ hX_meas (m + k)))
  have hf_int : Integrable f μ :=
    ((integrable_finsetSum (Finset.Icc 1 n) fun k _ ↦
      (hX_id (m + k)).integrable_iff.mpr hX0_int).abs).const_mul _
  exact (measureReal_ge_le_mul_inv_integral hf_meas (fun _ ↦ by positivity) hf_int hδ).trans
    (mul_le_mul_of_nonneg_right hL1 (inv_nonneg.mpr hδ.le))

/-- **Hansen truncation $L^1$ bound for shifted partial averages**: for an identically distributed
centered sequence `X` with finite $r$-th absolute moment ($r > 1$), if
$\sum_{k=0}^{n-1} \alpha^X(k) \le c' n^{(1-a)_+}$ with $c' \ge 0$ and $n \ge 1$, then
$\mathbb{E}[\frac{1}{n} |\sum_{k=1}^n X_{m+k}|] \le (\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r)
n^{-\frac{1}{2}(1 - (1-a)_+)(1 - 1/r)}$. -/
theorem integral_abs_avg_shifted_le_of_sum_alphaMixing_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0)
    {r : ℝ} (hr : 1 < r) (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ)
    {a c' : ℝ} (hc' : 0 ≤ c') (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hα_sum : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
      c' * (n : ℝ) ^ max (0 : ℝ) (1 - a)) :
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
      (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr_ne : r ≠ 0 := by linarith
  let p : ℝ := max (0 : ℝ) (1 - a)
  let τ : ℝ := (1 / (2 * r)) * (1 - p)
  let b : ℝ := (1 / 2 : ℝ) * (1 - p) * (1 - 1 / r)
  have hSα_nn : 0 ≤ c' * (n : ℝ) ^ p := mul_nonneg hc' (Real.rpow_nonneg hn_pos.le p)
  have hbase := integral_abs_avg_shifted_le_of_sum_le hX_meas hX_id hX_zero hr hX_mom
    hSα_nn τ m hn hα_sum
  have hterm1 :
      Real.sqrt (32 * (c' * (n : ℝ) ^ p)) * (n : ℝ) ^ (τ - 1 / 2) =
        Real.sqrt (32 * c') * (n : ℝ) ^ (-b) := by
    rw [show 32 * (c' * (n : ℝ) ^ p) = (32 * c') * (n : ℝ) ^ p by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ p),
      ← Real.rpow_mul hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos]
    congr 2; dsimp only [τ, b]; field_simp [hr_ne]; ring
  have hterm2 : -τ * (r - 1) = -b := by dsimp only [τ, b]; field_simp [hr_ne]
  calc
    ∫ ω, (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω| ∂μ ≤
        Real.sqrt (32 * (c' * (n : ℝ) ^ p)) * (n : ℝ) ^ (τ - 1 / 2) +
          2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-τ * (r - 1)) := hbase
    _ = Real.sqrt (32 * c') * (n : ℝ) ^ (-b) +
          2 * (∫ ω, |X 0 ω| ^ r ∂μ) * (n : ℝ) ^ (-b) := by rw [hterm1, hterm2]
    _ = (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) *
          (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) := by
      rw [← add_mul,
        show -b = -(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r) by dsimp only [b, p]; ring]

/-- **Hansen truncation tail inequality for shifted partial averages**: under the hypotheses of
`integral_abs_avg_shifted_le_of_sum_alphaMixing_le`, Markov's inequality yields for all
$\delta > 0$ the tail bound $\mu(\{\frac{1}{n}|\sum_{k=1}^n X_{m+k}| \ge \delta\}) \le
(\sqrt{32 c'} + 2 \mathbb{E}|X_0|^r) \delta^{-1} n^{-\frac{1}{2}(1-(1-a)_+)(1-1/r)}$. -/
theorem measureReal_abs_avg_shifted_ge_le_of_sum_alphaMixing_le [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hX_id : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX_zero : ∫ ω, X 0 ω ∂μ = 0) {r : ℝ} (hr : 1 < r)
    (hX_mom : Integrable (fun ω ↦ |X 0 ω| ^ r) μ) {a c' : ℝ} (hc' : 0 ≤ c')
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hα_sum : ∑ k ∈ Finset.range n, natProcessAlphaMixing X μ k ≤
      c' * (n : ℝ) ^ max (0 : ℝ) (1 - a))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ (1 / (n : ℝ)) * |∑ k ∈ Finset.Icc 1 n, X (m + k) ω|} ≤
      (Real.sqrt (32 * c') + 2 * ∫ ω, |X 0 ω| ^ r ∂μ) * δ⁻¹ *
        (n : ℝ) ^ (-(1 / 2 : ℝ) * (1 - max (0 : ℝ) (1 - a)) * (1 - 1 / r)) :=
  (measureReal_abs_avg_shifted_ge_le_of_integral_le hX_meas hX_id hr hX_mom m n hδ
    (integral_abs_avg_shifted_le_of_sum_alphaMixing_le hX_meas hX_id hX_zero hr hX_mom hc' m hn
      hα_sum)).trans_eq (by ring)

end TruncationCore

end Papers.arxiv_2610_15974
