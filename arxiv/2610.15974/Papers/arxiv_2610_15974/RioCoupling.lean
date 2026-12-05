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

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Rio's Coupling Construction for Bounded Discrete Strongly Mixing Sequences

Constructs the auxiliary probability space `RioProd Ω s` equipped with independent uniform rank
variables `rioRank` and coupled integer-valued variables `rioCoupled`, establishing the $L^1$
coupling bound in terms of $\alpha$-mixing coefficients for `arXiv:2610.15974v1` (Lemma 2.1).

## Main declarations

* `Papers.«arxiv-2610.15974».RioProd`, `Papers.«arxiv-2610.15974».rioProdMeasure`
* `Papers.«arxiv-2610.15974».iIndepFun_rioRank`
* `Papers.«arxiv-2610.15974».rioCoupled`, `Papers.«arxiv-2610.15974».integral_rioCoupled_eq`
* `Papers.«arxiv-2610.15974».integral_abs_sub_rioCoupled_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 2
(`\label{lem:Rio61}`).

-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section DiscreteRioCoupling

/-- Uniform probability measure on `[0, 1]`. -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- `unif01` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnif01 : IsProbabilityMeasure unif01 :=
  ⟨by rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Clamping map onto `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

private lemma measurable_clamp01 : Measurable clamp01 := by unfold clamp01; fun_prop

private lemma clamp01_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp01 x = x := by
  rw [clamp01, min_eq_left hx.2, max_eq_right hx.1]

private lemma unif01_Iic (t : ℝ) : unif01 (Iic t) = ENNReal.ofReal (min t 1) := by
  have hinter : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [unif01, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc, sub_zero]

private lemma unif01_real_Iic (t : ℝ) : unif01.real (Iic t) = min t 1 - min t 0 := by
  rw [measureReal_def, unif01_Iic]
  by_cases ht : 0 ≤ t
  · rw [ENNReal.toReal_ofReal (le_min ht zero_le_one), min_eq_right ht, sub_zero]
  · push Not at ht
    rw [min_eq_left (ht.le.trans zero_le_one), min_eq_left ht.le,
      ENNReal.ofReal_of_nonpos ht.le, ENNReal.toReal_zero, sub_self]

private lemma mul_unif01_real_slice_eq {c p t : ℝ} (hp : 0 ≤ p) :
    p * unif01.real {v : ℝ | c + clamp01 v * p ≤ t} = min t (c + p) - min t c := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  have hset : {v : ℝ | c + clamp01 v * p ≤ t} ∩ Icc (0 : ℝ) 1 =
      {v : ℝ | c + v * p ≤ t} ∩ Icc (0 : ℝ) 1 := by
    ext v; simp only [mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, hv⟩ ↦ ⟨by rwa [clamp01_of_mem_Icc hv] at h1, hv⟩,
      fun ⟨h1, hv⟩ ↦ ⟨by rwa [clamp01_of_mem_Icc hv], hv⟩⟩
  rw [measureReal_def, unif01, Measure.restrict_apply' measurableSet_Icc, hset]
  by_cases htc : t < c
  · rw [show {v : ℝ | c + v * p ≤ t} ∩ Icc (0 : ℝ) 1 = ∅ by
      ext v; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hle, hv0, _⟩; linarith [mul_nonneg hv0 hp_pos.le],
      measure_empty, ENNReal.toReal_zero, mul_zero, min_eq_left htc.le,
      min_eq_left (by linarith), sub_self]
  · push Not at htc
    rw [show {v : ℝ | c + v * p ≤ t} = Iic ((t - c) / p) by
      ext v; simp only [Set.mem_ofPred_eq, mem_Iic, ← le_sub_iff_add_le', le_div_iff₀ hp_pos],
      show volume (Iic ((t - c) / p) ∩ Icc (0 : ℝ) 1) = unif01 (Iic ((t - c) / p)) by
        rw [unif01, Measure.restrict_apply measurableSet_Iic],
      unif01_Iic, ENNReal.toReal_ofReal (le_min (div_nonneg (sub_nonneg.mpr htc) hp_pos.le)
        zero_le_one), min_eq_right htc]
    by_cases htcp : t ≤ c + p
    · rw [min_eq_left ((div_le_one hp_pos).mpr (by linarith)), min_eq_left htcp,
        mul_div_cancel₀ _ hp_pos.ne']
    · push Not at htcp
      rw [min_eq_right ((one_le_div hp_pos).mpr (by linarith)), min_eq_right htcp.le, mul_one]; ring

private lemma unif01_real_slice_eq_ite {c p t : ℝ} (hp : 0 ≤ p) :
    unif01.real {v : ℝ | c + clamp01 v * p ≤ t} =
      if p = 0 then (if c ≤ t then 1 else 0) else (min t (c + p) - min t c) / p := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp only [↓reduceIte, mul_zero, add_zero]; by_cases hct : c ≤ t <;> simp [hct]
  · simp only [hp_pos.ne', ↓reduceIte]; rw [eq_div_iff hp_pos.ne', mul_comm]
    exact mul_unif01_real_slice_eq hp_pos.le

private lemma unif01_compl_Ioo_eq_zero : unif01 (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [unif01, Measure.restrict_apply measurableSet_Ioo.compl]
  have hsub : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ {1} := by
    intro x ⟨hx1, hx0, hx2⟩
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx1
    rcases hx1 with hle0 | hge1
    · exact Or.inl (le_antisymm hle0 hx0)
    · exact Or.inr (le_antisymm hx2 hge1)
  exact measure_mono_null hsub (measure_union_null (measure_singleton 0) (measure_singleton 1))

/-- Past $\sigma$-algebra generated by coordinates strictly before `j`. -/
abbrev pastBlockSigma {Ω : Type*} {s : ℕ} (W : Fin s → Ω → ℕ) (j : Fin s) :
    MeasurableSpace Ω :=
  ⨆ (i : Fin s) (_ : i < j), MeasurableSpace.comap (W i) inferInstance

private lemma pastBlockSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {s : ℕ}
    {W : Fin s → Ω → ℕ} (hW : ∀ i, Measurable (W i)) (j : Fin s) : pastBlockSigma W j ≤ mΩ :=
  iSup₂_le fun i _ ↦ (hW i).comap_le

private lemma measurable_eval_nat_bounded {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} {N : Ω → ℕ} {M : ℕ}
    (hf : ∀ k ≤ M, Measurable[m₀] (f k)) (hN : Measurable[m₀] N) (hN_le : ∀ ω, N ω ≤ M) :
    Measurable[m₀] (fun ω ↦ f (N ω) ω) := by
  classical
  have heq : (fun ω ↦ f (N ω) ω) =
      fun ω ↦ ∑ k ∈ Finset.range (M + 1), if N ω = k then f k ω else 0 := by
    ext ω
    have hmem : N ω ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hN_le ω))
    rw [Finset.sum_eq_single (N ω)]
    · simp
    · intro k _ hkn; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn
    · intro hnot; exact absurd hmem hnot
  rw [heq]
  exact Finset.measurable_fun_sum _ fun k hk ↦
    Measurable.ite (hN (measurableSet_singleton k))
      (hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) measurable_const

private lemma measurable_unif01_slice {Ω : Type*} {m₀ : MeasurableSpace Ω} {c p ψ : Ω → ℝ}
    (hc : Measurable[m₀] c) (hp : Measurable[m₀] p) (hp_nn : ∀ ω, 0 ≤ p ω)
    (hψ : Measurable[m₀] ψ) :
    Measurable[m₀] (fun ω ↦ unif01.real {v : ℝ | c ω + clamp01 v * p ω ≤ ψ ω}) := by
  classical
  rw [show (fun ω ↦ unif01.real {v : ℝ | c ω + clamp01 v * p ω ≤ ψ ω}) =
    fun ω ↦ if p ω = 0 then (if c ω ≤ ψ ω then 1 else 0)
      else (min (ψ ω) (c ω + p ω) - min (ψ ω) (c ω)) / p ω from
    funext fun ω ↦ unif01_real_slice_eq_ite (hp_nn ω)]
  exact Measurable.ite (measurableSet_eq_fun hp measurable_const)
    (Measurable.ite (measurableSet_le hc hψ) measurable_const measurable_const)
    (((hψ.min (hc.add hp)).sub (hψ.min hc)).div hp)

section FixedSequence
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ} {W : Fin s → Ω → ℕ} {m : Fin s → ℕ}

/-- Raw conditional probability of `{W j = k}` given `pastBlockSigma W j`. -/
noncomputable def rioCondProbRaw (μ : Measure Ω) (W : Fin s → Ω → ℕ) (j : Fin s) (k : ℕ) :
    Ω → ℝ := μ[(W j ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) | pastBlockSigma W j]

/-- Measurable regularity locus where conditional probabilities are nonnegative and sum to 1. -/
def rioGoodSet (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ) (j : Fin s) : Set Ω :=
  {ω | (∀ k ∈ Finset.range (m j + 1), 0 ≤ rioCondProbRaw μ W j k ω) ∧
    ∑ k ∈ Finset.range (m j + 1), rioCondProbRaw μ W j k ω = 1}

private lemma measurableSet_rioGoodSet (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) : MeasurableSet[pastBlockSigma W j] (rioGoodSet μ W m j) := by
  have h1 : MeasurableSet[pastBlockSigma W j]
      {ω | ∀ k ∈ Finset.range (m j + 1), 0 ≤ rioCondProbRaw μ W j k ω} := by
    rw [show {ω | ∀ k ∈ Finset.range (m j + 1), 0 ≤ rioCondProbRaw μ W j k ω} =
      ⋂ k ∈ Finset.range (m j + 1), {ω | 0 ≤ rioCondProbRaw μ W j k ω} by ext ω; simp]
    exact MeasurableSet.biInter (Finset.range (m j + 1)).countable_toSet fun k _ ↦
      measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  exact h1.inter (measurableSet_eq_fun
    (Finset.measurable_fun_sum _ fun _ _ ↦ stronglyMeasurable_condExp.measurable) measurable_const)

private lemma ae_mem_rioGoodSet [IsProbabilityMeasure μ] (hW_meas : ∀ i, Measurable (W i))
    (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) : ∀ᵐ ω ∂μ, ω ∈ rioGoodSet μ W m j := by
  let indFn : ℕ → Ω → ℝ := fun k ↦ (W j ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))
  have hnn : ∀ k ∈ Finset.range (m j + 1), ∀ᵐ ω ∂μ, 0 ≤ rioCondProbRaw μ W j k ω := fun k _ ↦
    condExp_nonneg (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ W j ⁻¹' {k} <;> simp [h])
  have hsum_ind : (∑ k ∈ Finset.range (m j + 1), indFn k) = fun _ ↦ (1 : ℝ) := by
    ext ω; simp only [Finset.sum_apply, indFn]
    have hmem : W j ω ∈ Finset.range (m j + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hW_le j ω))
    rw [Finset.sum_eq_single (W j ω)]
    · simp
    · intro k _ hkw; exact indicator_of_notMem (by simpa [eq_comm] using hkw) _
    · intro hnot; exact absurd hmem hnot
  have hce : (∑ k ∈ Finset.range (m j + 1), rioCondProbRaw μ W j k) =ᵐ[μ]
      μ[∑ k ∈ Finset.range (m j + 1), indFn k | pastBlockSigma W j] :=
    (condExp_finsetSum (μ := μ) (m := pastBlockSigma W j) (s := Finset.range (m j + 1)) fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (hW_meas j (measurableSet_singleton k))).symm
  have hsum_ae : (fun ω ↦ ∑ k ∈ Finset.range (m j + 1), rioCondProbRaw μ W j k ω) =ᵐ[μ]
      fun _ ↦ (1 : ℝ) := by
    have hce' : (fun ω ↦ ∑ k ∈ Finset.range (m j + 1), rioCondProbRaw μ W j k ω) =ᵐ[μ]
        μ[∑ k ∈ Finset.range (m j + 1), indFn k | pastBlockSigma W j] :=
      hce.mono fun ω hω ↦ by simpa only [Finset.sum_apply] using hω
    refine hce'.trans ?_
    rw [hsum_ind]
    exact EventuallyEq.of_eq (condExp_const (pastBlockSigma_le hW_meas j) (1 : ℝ))
  filter_upwards [(Filter.eventually_all_finset (Finset.range (m j + 1))).mpr hnn, hsum_ae]
    with ω h1 h2 using ⟨h1, h2⟩

/-- Regularized conditional probability mass function of `W j` given `pastBlockSigma W j`. -/
noncomputable def rioCondProb (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if k ≤ m j then
    if ω ∈ rioGoodSet μ W m j then rioCondProbRaw μ W j k ω else if k = 0 then 1 else 0
  else 0

private lemma measurable_rioCondProb (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) : Measurable[pastBlockSigma W j] (rioCondProb μ W m j k) := by
  classical
  by_cases hk : k ≤ m j
  · rw [show rioCondProb μ W m j k = fun ω ↦ if ω ∈ rioGoodSet μ W m j then
      rioCondProbRaw μ W j k ω else (if k = 0 then (1 : ℝ) else 0) by ext ω; simp [rioCondProb, hk]]
    exact Measurable.ite (measurableSet_rioGoodSet μ W m j)
      stronglyMeasurable_condExp.measurable measurable_const
  · rw [show rioCondProb μ W m j k = fun _ ↦ (0 : ℝ) by ext ω; simp [rioCondProb, hk]]
    exact measurable_const

private lemma rioCondProb_nonneg (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) (ω : Ω) : 0 ≤ rioCondProb μ W m j k ω := by
  classical
  dsimp only [rioCondProb]
  split_ifs with hk hgood hk0
  · exact hgood.1 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  all_goals norm_num

private lemma sum_rioCondProb (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (ω : Ω) : ∑ k ∈ Finset.range (m j + 1), rioCondProb μ W m j k ω = 1 := by
  classical
  by_cases hgood : ω ∈ rioGoodSet μ W m j
  · exact (Finset.sum_congr rfl fun k hk ↦ by
      have hkle : k ≤ m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [rioCondProb, hkle, hgood]).trans hgood.2
  · calc ∑ k ∈ Finset.range (m j + 1), rioCondProb μ W m j k ω
        = ∑ k ∈ Finset.range (m j + 1), (if k = 0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkle : k ≤ m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            simp [rioCondProb, hkle, hgood]
      _ = 1 := by simp

private lemma rioCondProb_ae_eq [IsProbabilityMeasure μ] (hW_meas : ∀ i, Measurable (W i))
    (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) {k : ℕ} (hk : k ≤ m j) :
    rioCondProb μ W m j k =ᵐ[μ] rioCondProbRaw μ W j k := by
  classical
  filter_upwards [ae_mem_rioGoodSet hW_meas hW_le j] with ω hgood
  simp [rioCondProb, hk, hgood]

/-- Regularized conditional cumulative distribution function of `W j` given `pastBlockSigma W j`. -/
noncomputable def rioCumProb (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) (ω : Ω) : ℝ := ∑ l ∈ Finset.range k, rioCondProb μ W m j l ω

private lemma rioCumProb_mono (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (ω : Ω) : Monotone (fun k ↦ rioCumProb μ W m j k ω) := fun _ _ hk ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun l _ _ ↦ rioCondProb_nonneg μ W m j l ω

private lemma rioCumProb_le_one (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) (ω : Ω) : rioCumProb μ W m j k ω ≤ 1 := by
  by_cases hk : k ≤ m j + 1
  · exact (rioCumProb_mono μ W m j ω hk).trans_eq (sum_rioCondProb μ W m j ω)
  · have heq : rioCumProb μ W m j k ω = 1 := by
      dsimp only [rioCumProb]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m j + 1 ≤ k), sum_rioCondProb,
        Finset.sum_eq_zero, add_zero]
      intro l hl; have hgt : ¬ l ≤ m j := by have := (Finset.mem_Ico.mp hl).1; omega
      simp [rioCondProb, hgt]
    exact heq.le

private lemma measurable_rioCumProb (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (k : ℕ) : Measurable[pastBlockSigma W j] (rioCumProb μ W m j k) :=
  Finset.measurable_fun_sum _ fun l _ ↦ measurable_rioCondProb μ W m j l

private lemma integral_mul_unif01_slice_eq [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i)
    (j : Fin s) {Φ ψ : Ω → ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hΦ : Measurable[pastBlockSigma W j] Φ) (hΦ_bdd : ∀ ω, |Φ ω| ≤ B)
    (hψ : Measurable[pastBlockSigma W j] ψ) :
    ∫ ω, Φ ω * unif01.real {v : ℝ |
        rioCumProb μ W m j (W j ω) ω + clamp01 v * rioCondProb μ W m j (W j ω) ω ≤ ψ ω} ∂μ =
      ∫ ω, Φ ω * unif01.real (Iic (ψ ω)) ∂μ := by
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  let gk : ℕ → Ω → ℝ := fun k ω ↦
    unif01.real {v : ℝ | rioCumProb μ W m j k ω + clamp01 v * rioCondProb μ W m j k ω ≤ ψ ω}
  let Ik : ℕ → Ω → ℝ := fun k ↦ (W j ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))
  have hgk_meas : ∀ k, Measurable[pastBlockSigma W j] (gk k) := fun k ↦
    measurable_unif01_slice (measurable_rioCumProb μ W m j k) (measurable_rioCondProb μ W m j k)
      (rioCondProb_nonneg μ W m j k) hψ
  have hgk_bdd : ∀ k ω, |gk k ω| ≤ 1 := fun k ω ↦ by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hIk_int : ∀ k, Integrable (Ik k) μ := fun k ↦
    (integrable_const (1 : ℝ)).indicator (hW_meas j (measurableSet_singleton k))
  have hterm_int : ∀ k, Integrable (fun ω ↦ (Φ ω * gk k ω) * Ik k ω) μ := fun k ↦ by
    refine Integrable.of_bound
      ((((hΦ.mul (hgk_meas k)).mono hm le_rfl).aestronglyMeasurable).mul
        (hIk_int k).aestronglyMeasurable) B (Eventually.of_forall fun ω ↦ ?_)
    have hI : |Ik k ω| ≤ 1 := by dsimp only [Ik]; by_cases h : ω ∈ W j ⁻¹' {k} <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |Φ ω| * |gk k ω| ≤ B :=
      (mul_le_mul (hΦ_bdd ω) (hgk_bdd k ω) (abs_nonneg _) hB_nn).trans_eq (mul_one B)
    exact (mul_le_mul h1 hI (abs_nonneg _) hB_nn).trans_eq (mul_one B)
  have hterm_p_int : ∀ k, Integrable (fun ω ↦ Φ ω * (rioCondProb μ W m j k ω * gk k ω)) μ :=
    fun k ↦ by
      refine Integrable.of_bound
        (((hΦ.mul ((measurable_rioCondProb μ W m j k).mul (hgk_meas k))).mono hm
          le_rfl).aestronglyMeasurable) B (Eventually.of_forall fun ω ↦ ?_)
      have hp1 : |rioCondProb μ W m j k ω| ≤ 1 := by
        rw [abs_of_nonneg (rioCondProb_nonneg μ W m j k ω)]
        by_cases hk : k ≤ m j
        · exact (Finset.single_le_sum (fun l _ ↦ rioCondProb_nonneg μ W m j l ω)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans_eq (sum_rioCondProb μ W m j ω)
        · simp [rioCondProb, hk]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |rioCondProb μ W m j k ω| * |gk k ω| ≤ 1 :=
        (mul_le_mul hp1 (hgk_bdd k ω) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul (hΦ_bdd ω) h1 (by positivity) hB_nn).trans_eq (mul_one B)
  have hpoint_decomp : (fun ω ↦ Φ ω * gk (W j ω) ω) =
      fun ω ↦ ∑ k ∈ Finset.range (m j + 1), (Φ ω * gk k ω) * Ik k ω := by
    ext ω
    have hmem : W j ω ∈ Finset.range (m j + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hW_le j ω))
    rw [Finset.sum_eq_single (W j ω)]
    · simp [Ik]
    · intro k _ hkw
      have h0 : Ik k ω = 0 := indicator_of_notMem (by simpa [eq_comm] using hkw) _
      rw [h0, mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hcond_step : ∀ k ∈ Finset.range (m j + 1),
      ∫ ω, (Φ ω * gk k ω) * Ik k ω ∂μ = ∫ ω, Φ ω * (rioCondProb μ W m j k ω * gk k ω) ∂μ := by
    intro k hk
    have hkle : k ≤ m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ∫ ω, (Φ ω * gk k ω) * Ik k ω ∂μ
        = ∫ ω, μ[(fun ω' ↦ Φ ω' * gk k ω') * Ik k | pastBlockSigma W j] ω ∂μ :=
          (integral_condExp hm).symm
      _ = ∫ ω, (Φ ω * gk k ω) * rioCondProbRaw μ W j k ω ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
            (hΦ.mul (hgk_meas k)).stronglyMeasurable (hterm_int k) (hIk_int k))
      _ = ∫ ω, Φ ω * (rioCondProb μ W m j k ω * gk k ω) ∂μ :=
          integral_congr_ae ((rioCondProb_ae_eq (μ := μ) hW_meas hW_le j hkle).mono
            fun ω hω ↦ by dsimp only; rw [← hω]; ring)
  have htelescope : ∀ ω, ∑ k ∈ Finset.range (m j + 1), rioCondProb μ W m j k ω * gk k ω =
      unif01.real (Iic (ψ ω)) := fun ω ↦ by
    calc ∑ k ∈ Finset.range (m j + 1), rioCondProb μ W m j k ω * gk k ω
        = ∑ k ∈ Finset.range (m j + 1),
            (min (ψ ω) (rioCumProb μ W m j (k + 1) ω) - min (ψ ω) (rioCumProb μ W m j k ω)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [rioCumProb, Finset.sum_range_succ]
            exact mul_unif01_real_slice_eq (rioCondProb_nonneg μ W m j k ω)
      _ = min (ψ ω) (rioCumProb μ W m j (m j + 1) ω) - min (ψ ω) (rioCumProb μ W m j 0 ω) :=
          Finset.sum_range_sub (fun k ↦ min (ψ ω) (rioCumProb μ W m j k ω)) (m j + 1)
      _ = unif01.real (Iic (ψ ω)) := by
          rw [show rioCumProb μ W m j (m j + 1) ω = 1 from sum_rioCondProb μ W m j ω,
            show rioCumProb μ W m j 0 ω = 0 by simp [rioCumProb], unif01_real_Iic]
  calc ∫ ω, Φ ω * gk (W j ω) ω ∂μ
      = ∫ ω, (∑ k ∈ Finset.range (m j + 1), (Φ ω * gk k ω) * Ik k ω) ∂μ := by rw [hpoint_decomp]
    _ = ∑ k ∈ Finset.range (m j + 1), ∫ ω, (Φ ω * gk k ω) * Ik k ω ∂μ :=
          integral_finsetSum (Finset.range (m j + 1)) fun k _ ↦ hterm_int k
    _ = ∑ k ∈ Finset.range (m j + 1), ∫ ω, Φ ω * (rioCondProb μ W m j k ω * gk k ω) ∂μ :=
          Finset.sum_congr rfl hcond_step
    _ = ∫ ω, (∑ k ∈ Finset.range (m j + 1), Φ ω * (rioCondProb μ W m j k ω * gk k ω)) ∂μ :=
          (integral_finsetSum (Finset.range (m j + 1)) fun k _ ↦ hterm_p_int k).symm
    _ = ∫ ω, Φ ω * unif01.real (Iic (ψ ω)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [← Finset.mul_sum, htelescope ω])

/-- Auxiliary product space `Ω × (Fin s → ℝ)` for Rio's coupling construction. -/
abbrev RioProd (Ω : Type*) (s : ℕ) : Type _ := Ω × (Fin s → ℝ)

/-- Product measure `μ ⊗ Unif([0,1])^s` on `RioProd Ω s`. -/
noncomputable def rioProdMeasure (μ : Measure Ω) (s : ℕ) : Measure (RioProd Ω s) :=
  μ.prod (Measure.pi fun _ : Fin s ↦ unif01)

/-- Definitional equality for `rioProdMeasure`. -/
lemma rioProdMeasure_def (μ : Measure Ω) (s : ℕ) :
    rioProdMeasure μ s = μ.prod (Measure.pi fun _ : Fin s ↦ unif01) := rfl

/-- `rioProdMeasure μ s` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureRioProdMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ) :
    IsProbabilityMeasure (rioProdMeasure μ s) := by
  unfold rioProdMeasure; infer_instance

/-- Randomized conditional probability integral transform of `W j` given `pastBlockSigma W j`. -/
noncomputable def rioRank (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ) (j : Fin s)
    (p : RioProd Ω s) : ℝ :=
  rioCumProb μ W m j (W j p.1) p.1 + clamp01 (p.2 j) * rioCondProb μ W m j (W j p.1) p.1

private lemma measurable_rioRank (μ : Measure Ω) (hW_meas : ∀ i, Measurable (W i))
    (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) : Measurable (rioRank μ W m j) := by
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  have hC : Measurable (fun ω ↦ rioCumProb μ W m j (W j ω) ω) :=
    measurable_eval_nat_bounded
      (fun k _ ↦ (measurable_rioCumProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j)
  have hp : Measurable (fun ω ↦ rioCondProb μ W m j (W j ω) ω) :=
    measurable_eval_nat_bounded
      (fun k _ ↦ (measurable_rioCondProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j)
  exact (hC.comp measurable_fst).add
    ((measurable_clamp01.comp ((measurable_pi_apply j).comp measurable_snd)).mul
      (hp.comp measurable_fst))

private lemma rioRank_le_one (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ) (j : Fin s)
    (p : RioProd Ω s) : rioRank μ W m j p ≤ 1 := by
  have hcl : clamp01 (p.2 j) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  calc rioRank μ W m j p
      ≤ rioCumProb μ W m j (W j p.1) p.1 + 1 * rioCondProb μ W m j (W j p.1) p.1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcl (rioCondProb_nonneg μ W m j _ _))
    _ = rioCumProb μ W m j (W j p.1 + 1) p.1 := by
        rw [one_mul]; exact (Finset.sum_range_succ _ (W j p.1)).symm
    _ ≤ 1 := rioCumProb_le_one μ W m j _ _

private lemma rioProdMeasure_iInter_Iic [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (t : Fin s → ℝ) :
    rioProdMeasure μ s (⋂ j : Fin s, rioRank μ W m j ⁻¹' Iic (t j)) =
      ∏ j : Fin s, unif01 (Iic (t j)) := by
  let S : Fin s → Ω → Set ℝ := fun j ω ↦
    {v : ℝ | rioCumProb μ W m j (W j ω) ω + clamp01 v * rioCondProb μ W m j (W j ω) ω ≤ t j}
  let E : Set (RioProd Ω s) := ⋂ j : Fin s, rioRank μ W m j ⁻¹' Iic (t j)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iInter fun j ↦ measurable_rioRank μ hW_meas hW_le j measurableSet_Iic
  have hS_meas : ∀ j, Measurable (fun ω ↦ unif01.real (S j ω)) := fun j ↦ by
    have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
    exact measurable_unif01_slice
      (measurable_eval_nat_bounded
        (fun k _ ↦ (measurable_rioCumProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j))
      (measurable_eval_nat_bounded
        (fun k _ ↦ (measurable_rioCondProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j))
      (fun ω ↦ rioCondProb_nonneg μ W m j (W j ω) ω) measurable_const
  have hfubini : (rioProdMeasure μ s).real E = ∫ ω, (∏ j : Fin s, unif01.real (S j ω)) ∂μ := by
    have hf_meas : Measurable (fun ω ↦ ∏ j : Fin s, unif01.real (S j ω)) :=
      Finset.measurable_fun_prod Finset.univ fun j _ ↦ hS_meas j
    rw [measureReal_def, rioProdMeasure, Measure.prod_apply hE_meas]
    have hlint : (∫⁻ ω, Measure.pi (fun _ : Fin s ↦ unif01) (Prod.mk ω ⁻¹' E) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (∏ j : Fin s, unif01.real (S j ω)) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      have hslice : Prod.mk ω ⁻¹' E = univ.pi (fun j ↦ S j ω) := by ext u; simp [E, S, rioRank]
      rw [hslice, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hlint, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      hf_meas.aestronglyMeasurable]
  have hS_past : ∀ {i j : Fin s}, i < j →
      Measurable[pastBlockSigma W j] (fun ω ↦ unif01.real (S i ω)) := by
    intro i j hij
    have hm_ij : pastBlockSigma W i ≤ pastBlockSigma W j :=
      iSup₂_le fun l hl ↦ le_iSup₂_of_le l (lt_trans hl hij) le_rfl
    have hWi : Measurable[pastBlockSigma W j] (W i) :=
      (Measurable.of_comap_le le_rfl).mono
        (le_iSup₂_of_le (f := fun l (_ : l < j) ↦ MeasurableSpace.comap (W l) inferInstance)
          i hij le_rfl) le_rfl
    exact measurable_unif01_slice
      (measurable_eval_nat_bounded
        (fun k _ ↦ (measurable_rioCumProb μ W m i k).mono hm_ij le_rfl) hWi (hW_le i))
      (measurable_eval_nat_bounded
        (fun k _ ↦ (measurable_rioCondProb μ W m i k).mono hm_ij le_rfl) hWi (hW_le i))
      (fun ω ↦ rioCondProb_nonneg μ W m i (W i ω) ω) measurable_const
  have hprefix : ∀ n : ℕ, n ≤ s →
      ∫ ω, (∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < n), unif01.real (S j ω)) ∂μ =
        ∏ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < n), unif01.real (Iic (t j)) := by
    intro n hn
    induction n with
    | zero =>
        rw [show Finset.univ.filter (fun j : Fin s ↦ j.1 < 0) = ∅ by ext j; simp,
          Finset.prod_empty]; simp
    | succ n ih =>
        let j₀ : Fin s := ⟨n, hn⟩
        let Jn : Finset (Fin s) := Finset.univ.filter (fun j : Fin s ↦ j.1 < n)
        have hj₀_not : j₀ ∉ Jn := by simp [Jn, j₀]
        have hJ_succ : Finset.univ.filter (fun j : Fin s ↦ j.1 < n + 1) = insert j₀ Jn := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Jn,
            j₀, Fin.ext_iff]; omega
        let Φ : Ω → ℝ := fun ω ↦ ∏ j ∈ Jn, unif01.real (S j ω)
        have hΦ_meas : Measurable[pastBlockSigma W j₀] Φ :=
          Finset.measurable_fun_prod Jn fun i hi ↦ by
            have hilt : i < j₀ := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Jn] at hi
              exact hi
            exact hS_past hilt
        have hΦ_bdd : ∀ ω, |Φ ω| ≤ 1 := fun ω ↦ by
          rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)]
          exact Finset.prod_le_one₀ (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦
            measureReal_le_one (μ := unif01)
        rw [hJ_succ, Finset.prod_insert hj₀_not,
          show (fun ω ↦ ∏ j ∈ insert j₀ Jn, unif01.real (S j ω)) =
            fun ω ↦ Φ ω * unif01.real (S j₀ ω) from funext fun ω ↦ by
              rw [Finset.prod_insert hj₀_not, mul_comm],
          integral_mul_unif01_slice_eq hW_meas hW_le j₀ zero_le_one hΦ_meas hΦ_bdd measurable_const,
          integral_mul_const, ih (Nat.le_of_succ_le hn), mul_comm]
  have huniv : Finset.univ.filter (fun j : Fin s ↦ j.1 < s) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.2
  have hreal : (rioProdMeasure μ s).real E = ∏ j : Fin s, unif01.real (Iic (t j)) := by
    rw [hfubini, ← huniv, hprefix s le_rfl]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (rioProdMeasure μ s) E), ← measureReal_def,
    hreal, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top unif01 _)]

private lemma rioProdMeasure_preimage_Iic_rioRank [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (j₀ : Fin s) (x : ℝ) :
    rioProdMeasure μ s (rioRank μ W m j₀ ⁻¹' Iic x) = unif01 (Iic x) := by
  classical
  let t : Fin s → ℝ := fun j ↦ if j = j₀ then x else 1
  have hInter : (⋂ j : Fin s, rioRank μ W m j ⁻¹' Iic (t j)) = rioRank μ W m j₀ ⁻¹' Iic x := by
    ext p; simp only [mem_iInter, mem_preimage, mem_Iic, t]
    refine ⟨fun h ↦ by simpa using h j₀, fun hx j ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj; simpa using hx
    · simp [hj, rioRank_le_one μ W m j p]
  have hprod : (∏ j : Fin s, unif01 (Iic (t j))) = unif01 (Iic x) := by
    rw [Finset.prod_eq_single j₀]
    · simp [t]
    · intro j _ hj; simp [t, hj, unif01_Iic]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  rw [← hInter, rioProdMeasure_iInter_Iic hW_meas hW_le t, hprod]

/-- Mutual independence of the conditional probability integral transforms `rioRank`. -/
lemma iIndepFun_rioRank [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) :
    iIndepFun (rioRank μ W m) (rioProdMeasure μ s) := by
  classical
  rw [iIndepFun_iff_iIndep]
  let πsys : Fin s → Set (Set (RioProd Ω s)) :=
    fun j ↦ range (fun x : ℝ ↦ rioRank μ W m j ⁻¹' Iic x)
  refine iIndepSets.iIndep (fun j ↦ (measurable_rioRank μ hW_meas hW_le j).comap_le) πsys ?_ ?_ ?_
  · intro j A hA B hB _; rcases hA with ⟨a, rfl⟩; rcases hB with ⟨b, rfl⟩
    exact ⟨min a b, by ext p; simp⟩
  · intro j
    rw [show (Real.measurableSpace : MeasurableSpace ℝ) =
      MeasurableSpace.generateFrom (range (Iic : ℝ → Set ℝ)) from
        BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ),
      MeasurableSpace.comap_generateFrom]
    congr 1; ext A; simp [πsys]
  · rw [iIndepSets_iff]; intro S f hf
    let t : Fin s → ℝ := fun j ↦ if hj : j ∈ S then (hf j hj).choose else 1
    have ht_mem : ∀ j ∈ S, f j = rioRank μ W m j ⁻¹' Iic (t j) := fun j hj ↦ by
      have ht_eq : t j = (hf j hj).choose := by simp [t, hj]
      rw [ht_eq]; exact (hf j hj).choose_spec.symm
    have hInter : (⋂ j ∈ S, f j) = ⋂ j : Fin s, rioRank μ W m j ⁻¹' Iic (t j) := by
      ext p; simp only [mem_iInter, mem_preimage, mem_Iic]
      refine ⟨fun h j ↦ ?_, fun h j hj ↦ by rw [ht_mem j hj]; exact h j⟩
      by_cases hj : j ∈ S
      · have hp := h j hj; rwa [ht_mem j hj] at hp
      · have ht_eq : t j = 1 := by simp [t, hj]
        rw [ht_eq]; exact rioRank_le_one μ W m j p
    have hprod : (∏ j : Fin s, unif01 (Iic (t j))) = ∏ j ∈ S, rioProdMeasure μ s (f j) := by
      calc ∏ j : Fin s, unif01 (Iic (t j))
          = ∏ j ∈ S, unif01 (Iic (t j)) :=
              (Finset.prod_subset (Finset.subset_univ S) fun j _ hj ↦ by
                simp [t, hj, unif01_Iic]).symm
        _ = ∏ j ∈ S, rioProdMeasure μ s (f j) :=
              Finset.prod_congr rfl fun j hj ↦ by
                rw [ht_mem j hj, rioProdMeasure_preimage_Iic_rioRank hW_meas hW_le j (t j)]
    rw [hInter, rioProdMeasure_iInter_Iic hW_meas hW_le t, hprod]

private lemma integral_abs_sub_ind_rioRank_eq [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i)
    (j : Fin s) {ψ : Ω → ℝ} (hψ : Measurable[pastBlockSigma W j] ψ)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ p, |(if ψ p.1 < rioRank μ W m j p then (1 : ℝ) else 0) -
        (if c < rioRank μ W m j p then (1 : ℝ) else 0)| ∂(rioProdMeasure μ s) =
      ∫ ω, |ψ ω - c| ∂μ := by
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  have hψm : Measurable ψ := hψ.mono hm le_rfl
  let V := rioRank μ W m j
  have hVm : Measurable V := measurable_rioRank μ hW_meas hW_le j
  let B₁ : Set (RioProd Ω s) := {p | V p ≤ min (ψ p.1) c}
  let B₂ : Set (RioProd Ω s) := {p | V p ≤ max (ψ p.1) c}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_le hVm ((hψm.comp measurable_fst).min measurable_const)
  have hB₂_meas : MeasurableSet B₂ :=
    measurableSet_le hVm ((hψm.comp measurable_fst).max measurable_const)
  have hB_sub : B₁ ⊆ B₂ := fun p hp ↦ show V p ≤ max (ψ p.1) c from le_trans hp min_le_max
  have hpt : ∀ p : RioProd Ω s,
      |(if ψ p.1 < V p then (1 : ℝ) else 0) - (if c < V p then (1 : ℝ) else 0)| =
        (B₂ \ B₁).indicator (fun _ ↦ (1 : ℝ)) p := fun p ↦ by
    by_cases h1 : ψ p.1 < V p <;> by_cases h2 : c < V p
    · have hnot : p ∉ B₂ \ B₁ := fun ⟨h, _⟩ ↦ not_le_of_gt (max_lt h1 h2) h
      simp [h1, h2, hnot]
    · have hmem : p ∈ B₂ \ B₁ := ⟨le_trans (not_lt.mp h2) (le_max_right _ _),
        not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) h1)⟩
      simp [h1, h2, hmem]
    · have hmem : p ∈ B₂ \ B₁ := ⟨le_trans (not_lt.mp h1) (le_max_left _ _),
        not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) h2)⟩
      simp [h1, h2, hmem]
    · have hnot : p ∉ B₂ \ B₁ := fun ⟨_, h⟩ ↦ h (le_min (not_lt.mp h1) (not_lt.mp h2))
      simp [h1, h2, hnot]
  have hmeas_le : ∀ {φ : Ω → ℝ}, Measurable[pastBlockSigma W j] φ →
      (∀ ω, 0 ≤ φ ω) → (∀ ω, φ ω ≤ 1) →
      (rioProdMeasure μ s).real {p | V p ≤ φ p.1} = ∫ ω, φ ω ∂μ := by
    intro φ hφ hφ0 hφ1
    let E : Set (RioProd Ω s) := {p | V p ≤ φ p.1}
    have hE_meas : MeasurableSet E := measurableSet_le hVm ((hφ.mono hm le_rfl).comp measurable_fst)
    let S : Ω → Set ℝ := fun ω ↦
      {v : ℝ | rioCumProb μ W m j (W j ω) ω + clamp01 v * rioCondProb μ W m j (W j ω) ω ≤ φ ω}
    have hS_meas : Measurable (fun ω ↦ unif01.real (S ω)) :=
      measurable_unif01_slice
        (measurable_eval_nat_bounded
          (fun k _ ↦ (measurable_rioCumProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j))
        (measurable_eval_nat_bounded
          (fun k _ ↦ (measurable_rioCondProb μ W m j k).mono hm le_rfl) (hW_meas j) (hW_le j))
        (fun ω ↦ rioCondProb_nonneg μ W m j (W j ω) ω) (hφ.mono hm le_rfl)
    rw [measureReal_def, rioProdMeasure, Measure.prod_apply hE_meas]
    have hlint : (∫⁻ ω, Measure.pi (fun _ : Fin s ↦ unif01) (Prod.mk ω ⁻¹' E) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (unif01.real (S ω)) ∂μ := by
      refine lintegral_congr fun ω ↦ ?_
      have hslice : Prod.mk ω ⁻¹' E = Function.eval j ⁻¹' S ω := by ext u; simp [E, S, V, rioRank]
      rw [hslice]
      have hS_m : MeasurableSet (S ω) :=
        measurableSet_le (measurable_const.add (measurable_clamp01.mul measurable_const))
          measurable_const
      rw [(measurePreserving_eval (fun _ : Fin s ↦ unif01) j).measure_preimage
          hS_m.nullMeasurableSet, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top unif01 _)]
    rw [hlint, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hS_meas.aestronglyMeasurable]
    have h1 := integral_mul_unif01_slice_eq (μ := μ) (Φ := fun _ ↦ (1 : ℝ)) (B := 1) hW_meas hW_le j
      zero_le_one measurable_const (fun _ ↦ by norm_num) hφ
    simp only [one_mul] at h1
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [unif01_real_Iic, min_eq_left (hφ1 ω), min_eq_right (hφ0 ω), sub_zero])
  have hmax_int : Integrable (fun ω ↦ max (ψ ω) c) μ :=
    Integrable.of_bound (hψm.max measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (hψ0 ω) (le_max_left _ _))]
        exact max_le (hψ1 ω) hc1)
  have hmin_int : Integrable (fun ω ↦ min (ψ ω) c) μ :=
    Integrable.of_bound (hψm.min measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hψ0 ω) hc0)]
        exact le_trans (min_le_right _ _) hc1)
  calc ∫ p, |(if ψ p.1 < V p then (1 : ℝ) else 0) - (if c < V p then (1 : ℝ) else 0)|
        ∂(rioProdMeasure μ s)
      = ∫ p, (B₂ \ B₁).indicator (fun _ ↦ (1 : ℝ)) p ∂(rioProdMeasure μ s) :=
          integral_congr_ae (Eventually.of_forall hpt)
    _ = (rioProdMeasure μ s).real (B₂ \ B₁) := by
          rw [integral_indicator (hB₂_meas.diff hB₁_meas), MeasureTheory.setIntegral_const,
            smul_eq_mul, mul_one]
    _ = (rioProdMeasure μ s).real B₂ - (rioProdMeasure μ s).real B₁ :=
          measureReal_sdiff hB_sub hB₁_meas
    _ = (∫ ω, max (ψ ω) c ∂μ) - ∫ ω, min (ψ ω) c ∂μ := by
          rw [hmeas_le (hψ.max measurable_const)
              (fun ω ↦ le_trans (hψ0 ω) (le_max_left _ _)) (fun ω ↦ max_le (hψ1 ω) hc1),
            hmeas_le (hψ.min measurable_const)
              (fun ω ↦ le_min (hψ0 ω) hc0) (fun ω ↦ le_trans (min_le_right _ _) hc1)]
    _ = ∫ ω, (max (ψ ω) c - min (ψ ω) c) ∂μ := (integral_sub hmax_int hmin_int).symm
    _ = ∫ ω, |ψ ω - c| ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [max_sub_min_eq_abs, abs_sub_comm])

private lemma integral_abs_rioCumProb_sub_le_two_mul_alphaMixing [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i)
    (j : Fin s) {k : ℕ} (hk : k < m j) :
    ∫ ω, |rioCumProb μ W m j (k + 1) ω - μ.real {ω' | W j ω' ≤ k}| ∂μ ≤
      2 * alphaMixing (pastBlockSigma W j) (MeasurableSpace.comap (W j) inferInstance) μ := by
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  let B : Set Ω := {ω | W j ω ≤ k}
  have hBmB : MeasurableSet[MeasurableSpace.comap (W j) inferInstance] B :=
    ⟨Iic k, measurableSet_Iic, rfl⟩
  have hB : MeasurableSet B := hW_meas j measurableSet_Iic
  let c : ℝ := μ.real B
  let Ck : Ω → ℝ := rioCumProb μ W m j (k + 1)
  have hCk_meas : Measurable[pastBlockSigma W j] Ck := measurable_rioCumProb μ W m j (k + 1)
  have hCk_int : Integrable Ck μ :=
    Integrable.of_bound (hCk_meas.mono hm le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ Ck ω := Finset.sum_nonneg fun l _ ↦ rioCondProb_nonneg μ W m j l ω
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact rioCumProb_le_one μ W m j (k + 1) ω)
  have hCk_ae : Ck =ᵐ[μ] μ[B.indicator (fun _ ↦ (1 : ℝ)) | pastBlockSigma W j] := by
    let indFn : ℕ → Ω → ℝ := fun l ↦ (W j ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ))
    have hsum_ind : (∑ l ∈ Finset.range (k + 1), indFn l) = B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [Finset.sum_apply, indFn]
      by_cases hω : W j ω ≤ k
      · rw [indicator_of_mem (show ω ∈ B from hω)]
        have hmem : W j ω ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hω)
        rw [Finset.sum_eq_single (W j ω)]
        · simp
        · intro l _ hlw; exact indicator_of_notMem (by simpa [eq_comm] using hlw) _
        · intro hnot; exact absurd hmem hnot
      · rw [indicator_of_notMem (show ω ∉ B from hω)]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        exact indicator_of_notMem (by simp only [mem_preimage, mem_singleton_iff]; omega) _
    have hce : (∑ l ∈ Finset.range (k + 1), rioCondProbRaw μ W j l) =ᵐ[μ]
        μ[B.indicator (fun _ ↦ (1 : ℝ)) | pastBlockSigma W j] := by
      have h := (condExp_finsetSum (μ := μ) (m := pastBlockSigma W j)
        (s := Finset.range (k + 1)) fun l _ ↦
          (integrable_const (1 : ℝ)).indicator (hW_meas j (measurableSet_singleton l))).symm
      rwa [hsum_ind] at h
    have hsum_p : Ck =ᵐ[μ] fun ω ↦ ∑ l ∈ Finset.range (k + 1), rioCondProbRaw μ W j l ω := by
      classical
      filter_upwards [ae_mem_rioGoodSet hW_meas hW_le j] with ω hgood
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ m j := by have := Finset.mem_range.mp hl; omega
      simp [rioCondProb, hl_le, hgood]
    exact hsum_p.trans (hce.mono fun ω hω ↦ by simpa only [Finset.sum_apply] using hω)
  let D : Ω → ℝ := fun ω ↦ Ck ω - c
  have hD_int : Integrable D μ := hCk_int.sub (integrable_const c)
  have hD_set : ∀ A : Set Ω, MeasurableSet[pastBlockSigma W j] A →
      ∫ ω in A, D ω ∂μ = μ.real (A ∩ B) - μ.real A * μ.real B := by
    intro A hA
    have hAm : MeasurableSet A := hm A hA
    calc ∫ ω in A, D ω ∂μ
        = (∫ ω in A, Ck ω ∂μ) - ∫ ω in A, c ∂μ :=
            integral_sub hCk_int.integrableOn (integrable_const c)
      _ = (∫ ω in A, μ[B.indicator (fun _ ↦ (1 : ℝ)) | pastBlockSigma W j] ω ∂μ) -
            μ.real A * c := by
            rw [setIntegral_congr_ae hAm (hCk_ae.mono fun ω hω _ ↦ hω),
              MeasureTheory.setIntegral_const, smul_eq_mul]
      _ = (∫ ω in A, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) - μ.real A * μ.real B := by
            rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hB) hA]
      _ = μ.real (A ∩ B) - μ.real A * μ.real B := by
            rw [setIntegral_indicator hB, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  let Apos : Set Ω := {ω | 0 ≤ D ω}
  have hApos_m : MeasurableSet[pastBlockSigma W j] Apos :=
    measurableSet_le measurable_const (hCk_meas.sub measurable_const)
  have hApos : MeasurableSet Apos := hm Apos hApos_m
  calc ∫ ω, |D ω| ∂μ
      = (∫ ω in Apos, |D ω| ∂μ) + ∫ ω in Aposᶜ, |D ω| ∂μ :=
          (integral_add_compl hApos hD_int.abs).symm
    _ = (∫ ω in Apos, D ω ∂μ) + -(∫ ω in Aposᶜ, D ω ∂μ) := by
          rw [setIntegral_congr_fun hApos fun _ hω ↦ abs_of_nonneg hω,
            ← integral_neg, setIntegral_congr_fun hApos.compl fun _ hω ↦ abs_of_neg (not_le.mp hω)]
    _ ≤ |∫ ω in Apos, D ω ∂μ| + |∫ ω in Aposᶜ, D ω ∂μ| :=
          add_le_add (le_abs_self _) (neg_le_abs _)
    _ = |μ.real (Apos ∩ B) - μ.real Apos * μ.real B| +
          |μ.real (Aposᶜ ∩ B) - μ.real Aposᶜ * μ.real B| := by
          rw [hD_set Apos hApos_m, hD_set Aposᶜ hApos_m.compl]
    _ ≤ alphaMixing (pastBlockSigma W j) (MeasurableSpace.comap (W j) inferInstance) μ +
          alphaMixing (pastBlockSigma W j) (MeasurableSpace.comap (W j) inferInstance) μ :=
          add_le_add (le_alphaMixing hApos_m hBmB) (le_alphaMixing hApos_m.compl hBmB)
    _ = 2 * alphaMixing (pastBlockSigma W j) (MeasurableSpace.comap (W j) inferInstance) μ := by
          ring

private lemma ae_rioCondProb_pos_at_self [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) :
    ∀ᵐ ω ∂μ, 0 < rioCondProb μ W m j (W j ω) ω := by
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  have hzero_k : ∀ k ∈ Finset.range (m j + 1),
      μ {ω | W j ω = k ∧ rioCondProb μ W m j k ω = 0} = 0 := by
    intro k hk
    have hkle : k ≤ m j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let Ak : Set Ω := {ω | rioCondProb μ W m j k ω = 0}
    have hAk_m : MeasurableSet[pastBlockSigma W j] Ak :=
      measurableSet_eq_fun (measurable_rioCondProb μ W m j k) measurable_const
    have hAk : MeasurableSet Ak := hm Ak hAk_m
    have hreal0 : μ.real {ω | W j ω = k ∧ rioCondProb μ W m j k ω = 0} = 0 := by
      rw [show {ω | W j ω = k ∧ rioCondProb μ W m j k ω = 0} = Ak ∩ (W j ⁻¹' {k}) by
        ext ω; simp [Ak, and_comm]]
      calc μ.real (Ak ∩ (W j ⁻¹' {k}))
          = ∫ ω in Ak, (W j ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
              rw [setIntegral_indicator (hW_meas j (measurableSet_singleton k)),
                MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω in Ak, rioCondProbRaw μ W j k ω ∂μ :=
              (setIntegral_condExp hm
                ((integrable_const (1 : ℝ)).indicator (hW_meas j (measurableSet_singleton k)))
                hAk_m).symm
        _ = ∫ ω in Ak, rioCondProb μ W m j k ω ∂μ :=
              setIntegral_congr_ae hAk
                ((rioCondProb_ae_eq hW_meas hW_le j hkle).symm.mono fun _ hω _ ↦ hω)
        _ = ∫ ω in Ak, (0 : ℝ) ∂μ := setIntegral_congr_fun hAk fun _ hω ↦ hω
        _ = 0 := integral_zero _ _
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal0
  have hnull : μ {ω | rioCondProb μ W m j (W j ω) ω = 0} = 0 := by
    have hsub : {ω | rioCondProb μ W m j (W j ω) ω = 0} ⊆
        ⋃ k ∈ Finset.range (m j + 1), {ω | W j ω = k ∧ rioCondProb μ W m j k ω = 0} :=
      fun ω hω ↦ mem_iUnion₂.mpr
        ⟨W j ω, Finset.mem_range.mpr (Nat.lt_succ_of_le (hW_le j ω)), rfl, hω⟩
    exact measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.range (m j + 1)).countable_toSet).mpr hzero_k)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
  exact lt_of_le_of_ne (rioCondProb_nonneg μ W m j (W j ω) ω) (Ne.symm hω)

private lemma nat_cast_eq_sum_lt_rioRank (hW_le : ∀ i ω, W i ω ≤ m i)
    (j : Fin s) {p : RioProd Ω s} (hu : p.2 j ∈ Ioo (0 : ℝ) 1)
    (hp_pos : 0 < rioCondProb μ W m j (W j p.1) p.1) :
    (W j p.1 : ℝ) = ∑ k ∈ Finset.range (m j),
      if rioCumProb μ W m j (k + 1) p.1 < rioRank μ W m j p then (1 : ℝ) else 0 := by
  have hclamp : clamp01 (p.2 j) = p.2 j := clamp01_of_mem_Icc ⟨hu.1.le, hu.2.le⟩
  have hV_gt : rioCumProb μ W m j (W j p.1) p.1 < rioRank μ W m j p := by
    dsimp only [rioRank]; rw [hclamp]; linarith [mul_pos hu.1 hp_pos]
  have hV_lt : rioRank μ W m j p < rioCumProb μ W m j (W j p.1 + 1) p.1 := by
    have hsucc : rioCumProb μ W m j (W j p.1 + 1) p.1 =
        rioCumProb μ W m j (W j p.1) p.1 + rioCondProb μ W m j (W j p.1) p.1 :=
      Finset.sum_range_succ _ (W j p.1)
    dsimp only [rioRank]; rw [hclamp, hsucc]; nlinarith [hu.2, hp_pos]
  have hcond : ∀ k ∈ Finset.range (m j),
      (rioCumProb μ W m j (k + 1) p.1 < rioRank μ W m j p) ↔ k < W j p.1 := fun k _ ↦
    ⟨fun hlt ↦ by
      by_contra hnot; push Not at hnot
      have hmono := rioCumProb_mono μ W m j p.1 (Nat.succ_le_succ hnot); linarith,
     fun hkw ↦ lt_of_le_of_lt (rioCumProb_mono μ W m j p.1 (Nat.succ_le_of_lt hkw)) hV_gt⟩
  calc (W j p.1 : ℝ)
      = ∑ k ∈ Finset.range (m j), if k < W j p.1 then (1 : ℝ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          have hfilt : (Finset.range (m j)).filter (fun k ↦ k < W j p.1) =
              Finset.range (W j p.1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hW_le j p.1; omega
          rw [hfilt, Finset.card_range]
    _ = ∑ k ∈ Finset.range (m j),
          if rioCumProb μ W m j (k + 1) p.1 < rioRank μ W m j p then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hcond k hk]

/-- Independent coupled integer variables constructed via marginal quantile inversion. -/
noncomputable def rioCoupled (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (p : RioProd Ω s) : ℝ :=
  ∑ k ∈ Finset.range (m j),
    if μ.real {ω | W j ω ≤ k} < rioRank μ W m j p then (1 : ℝ) else 0

/-- Measurability of the marginal quantile inversion map. -/
lemma measurable_rioCoupled_fn (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) : Measurable (fun v : ℝ ↦ ∑ k ∈ Finset.range (m j),
      if μ.real {ω | W j ω ≤ k} < v then (1 : ℝ) else 0) :=
  Finset.measurable_fun_sum _ fun _ _ ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const

/-- Measurability of `rioCoupled μ W m j` on `RioProd Ω s`. -/
lemma measurable_rioCoupled (μ : Measure Ω) (hW_meas : ∀ i, Measurable (W i))
    (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) : Measurable (rioCoupled μ W m j) :=
  (measurable_rioCoupled_fn μ W m j).comp (measurable_rioRank μ hW_meas hW_le j)

/-- Pointwise bounds `0 ≤ rioCoupled μ W m j p ≤ m j`. -/
lemma rioCoupled_bounds (μ : Measure Ω) (W : Fin s → Ω → ℕ) (m : Fin s → ℕ)
    (j : Fin s) (p : RioProd Ω s) :
    0 ≤ rioCoupled μ W m j p ∧ rioCoupled μ W m j p ≤ (m j : ℝ) :=
  ⟨Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
   (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num :
     rioCoupled μ W m j p ≤ ∑ _k ∈ Finset.range (m j), (1 : ℝ)).trans_eq (by simp)⟩

/-- Marginal expectation preservation `𝔼[rioCoupled] = 𝔼[W j]`. -/
lemma integral_rioCoupled_eq [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) :
    ∫ p, rioCoupled μ W m j p ∂(rioProdMeasure μ s) = ∫ ω, (W j ω : ℝ) ∂μ := by
  let P := rioProdMeasure μ s
  have hV_meas : Measurable (rioRank μ W m j) := measurable_rioRank μ hW_meas hW_le j
  have hterm_int : ∀ k : ℕ, Integrable (fun p : RioProd Ω s ↦
      if μ.real {ω | W j ω ≤ k} < rioRank μ W m j p then (1 : ℝ) else 0) P := fun k ↦
    Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_const hV_meas)
        measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by split_ifs <;> norm_num)
  have hW_tail : ∀ ω : Ω, (W j ω : ℝ) =
      ∑ k ∈ Finset.range (m j), if k < W j ω then (1 : ℝ) else 0 := fun ω ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.range (m j)).filter (fun k ↦ k < W j ω) = Finset.range (W j ω) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hW_le j ω; omega,
      Finset.card_range]
  have hW_ind_int : ∀ k : ℕ, Integrable (fun ω : Ω ↦ if k < W j ω then (1 : ℝ) else 0) μ :=
    fun k ↦ Integrable.of_bound
      (Measurable.ite (measurableSet_lt measurable_const (hW_meas j))
        measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  calc ∫ p, rioCoupled μ W m j p ∂P
      = ∑ k ∈ Finset.range (m j),
          ∫ p, (if μ.real {ω | W j ω ≤ k} < rioRank μ W m j p then (1 : ℝ) else 0) ∂P :=
          integral_finsetSum _ fun k _ ↦ hterm_int k
    _ = ∑ k ∈ Finset.range (m j), ∫ ω, (if k < W j ω then (1 : ℝ) else 0) ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          let c := μ.real {ω | W j ω ≤ k}
          have hset1 : {p : RioProd Ω s | c < rioRank μ W m j p} =
              (rioRank μ W m j ⁻¹' Iic c)ᶜ := by ext p; simp
          have hmeas1 : MeasurableSet (rioRank μ W m j ⁻¹' Iic c) := hV_meas measurableSet_Iic
          have hmeas2 : MeasurableSet {ω | W j ω ≤ k} := hW_meas j measurableSet_Iic
          have hite1 : (fun p : RioProd Ω s ↦ if c < rioRank μ W m j p then (1 : ℝ) else 0) =
              {p | c < rioRank μ W m j p}.indicator (fun _ ↦ (1 : ℝ)) :=
            funext fun p ↦ by by_cases h : c < rioRank μ W m j p <;> simp [h]
          have hite2 : (fun ω : Ω ↦ if k < W j ω then (1 : ℝ) else 0) =
              ({ω | W j ω ≤ k}ᶜ).indicator (fun _ ↦ (1 : ℝ)) := funext fun ω ↦ by
            by_cases h : k < W j ω
            · simp [h, not_le.mpr h]
            · simp [h, not_lt.mp h]
          rw [hite1, hite2, integral_indicator (hset1 ▸ hmeas1.compl),
            integral_indicator hmeas2.compl, MeasureTheory.setIntegral_const,
            MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
            hset1, probReal_compl_eq_one_sub hmeas1, probReal_compl_eq_one_sub hmeas2,
            show P.real (rioRank μ W m j ⁻¹' Iic c) = c by
              rw [measureReal_def, rioProdMeasure_preimage_Iic_rioRank hW_meas hW_le j c,
                ← measureReal_def, unif01_real_Iic, min_eq_left measureReal_le_one,
                min_eq_right measureReal_nonneg, sub_zero]]
    _ = ∫ ω, (∑ k ∈ Finset.range (m j), if k < W j ω then (1 : ℝ) else 0) ∂μ :=
          (integral_finsetSum _ fun k _ ↦ hW_ind_int k).symm
    _ = ∫ ω, (W j ω : ℝ) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ (hW_tail ω).symm)

/-- Integrability of `|W j p.1 - rioCoupled μ W m j p|` under `rioProdMeasure μ s`. -/
lemma integrable_abs_sub_rioCoupled [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) :
    Integrable (fun p : RioProd Ω s ↦ |(W j p.1 : ℝ) - rioCoupled μ W m j p|)
      (rioProdMeasure μ s) := by
  have hmeas : Measurable (fun p : RioProd Ω s ↦ |(W j p.1 : ℝ) - rioCoupled μ W m j p|) :=
    continuous_abs.measurable.comp
      (((measurable_from_top.comp (hW_meas j)).comp measurable_fst).sub
        (measurable_rioCoupled μ hW_meas hW_le j))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * (m j : ℝ))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have h1 : (W j p.1 : ℝ) ≤ (m j : ℝ) := Nat.cast_le.mpr (hW_le j p.1)
  have ⟨h2, h3⟩ := rioCoupled_bounds μ W m j p
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (W j p.1)]

/-- Coupling $L^1$ bound `𝔼|W j - rioCoupled| ≤ 2 * m j * α(past, W j)`. -/
lemma integral_abs_sub_rioCoupled_le [IsProbabilityMeasure μ]
    (hW_meas : ∀ i, Measurable (W i)) (hW_le : ∀ i ω, W i ω ≤ m i) (j : Fin s) :
    ∫ p, |(W j p.1 : ℝ) - rioCoupled μ W m j p| ∂(rioProdMeasure μ s) ≤
      2 * (m j : ℝ) * alphaMixing (pastBlockSigma W j)
        (MeasurableSpace.comap (W j) inferInstance) μ := by
  have hae_u : ∀ᵐ p : RioProd Ω s ∂(rioProdMeasure μ s), p.2 j ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff, show {p : RioProd Ω s | ¬ p.2 j ∈ Ioo (0 : ℝ) 1} =
        univ ×ˢ (Function.eval j ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) by ext p; simp,
      rioProdMeasure, Measure.prod_prod,
      Measure.pi_eval_preimage_null (fun _ : Fin s ↦ unif01) unif01_compl_Ioo_eq_zero, mul_zero]
  have hae_p : ∀ᵐ p : RioProd Ω s ∂(rioProdMeasure μ s),
      0 < rioCondProb μ W m j (W j p.1) p.1 := by
    rw [ae_iff, show {p : RioProd Ω s | ¬ 0 < rioCondProb μ W m j (W j p.1) p.1} =
        {ω | ¬ 0 < rioCondProb μ W m j (W j ω) ω} ×ˢ univ by ext p; simp,
      rioProdMeasure, Measure.prod_prod, ae_iff.mp (ae_rioCondProb_pos_at_self hW_meas hW_le j),
      zero_mul]
  let diffK : ℕ → RioProd Ω s → ℝ := fun k p ↦
    |(if rioCumProb μ W m j (k + 1) p.1 < rioRank μ W m j p then (1 : ℝ) else 0) -
      (if μ.real {ω | W j ω ≤ k} < rioRank μ W m j p then (1 : ℝ) else 0)|
  have hm : pastBlockSigma W j ≤ ‹MeasurableSpace Ω› := pastBlockSigma_le hW_meas j
  have hV_meas : Measurable (rioRank μ W m j) := measurable_rioRank μ hW_meas hW_le j
  have hdiffK_int : ∀ k : ℕ, Integrable (diffK k) (rioProdMeasure μ s) := fun k ↦ by
    have hC_meas : Measurable (fun p : RioProd Ω s ↦ rioCumProb μ W m j (k + 1) p.1) :=
      ((measurable_rioCumProb μ W m j (k + 1)).mono hm le_rfl).comp measurable_fst
    have hmeas : Measurable (diffK k) :=
      continuous_abs.measurable.comp
        ((Measurable.ite (measurableSet_lt hC_meas hV_meas) measurable_const measurable_const).sub
          (Measurable.ite (measurableSet_lt measurable_const hV_meas)
            measurable_const measurable_const))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 (Eventually.of_forall fun p ↦ ?_)
    dsimp only [diffK]; rw [Real.norm_eq_abs, abs_abs]; split_ifs <;> norm_num
  have hae_le : ∀ᵐ p : RioProd Ω s ∂(rioProdMeasure μ s),
      |(W j p.1 : ℝ) - rioCoupled μ W m j p| ≤ ∑ k ∈ Finset.range (m j), diffK k p := by
    filter_upwards [hae_u, hae_p] with p hu hp_pos
    rw [nat_cast_eq_sum_lt_rioRank hW_le j hu hp_pos, rioCoupled, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∫ p, |(W j p.1 : ℝ) - rioCoupled μ W m j p| ∂(rioProdMeasure μ s)
      ≤ ∫ p, (∑ k ∈ Finset.range (m j), diffK k p) ∂(rioProdMeasure μ s) :=
          integral_mono_ae (integrable_abs_sub_rioCoupled hW_meas hW_le j)
            (integrable_finsetSum _ fun k _ ↦ hdiffK_int k) hae_le
    _ = ∑ k ∈ Finset.range (m j), ∫ p, diffK k p ∂(rioProdMeasure μ s) :=
          integral_finsetSum _ fun k _ ↦ hdiffK_int k
    _ ≤ ∑ _k ∈ Finset.range (m j),
          2 * alphaMixing (pastBlockSigma W j)
            (MeasurableSpace.comap (W j) inferInstance) μ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [integral_abs_sub_ind_rioRank_eq hW_meas hW_le j
            (measurable_rioCumProb μ W m j (k + 1))
            (fun ω ↦ Finset.sum_nonneg fun l _ ↦ rioCondProb_nonneg μ W m j l ω)
            (fun ω ↦ rioCumProb_le_one μ W m j (k + 1) ω)
            measureReal_nonneg measureReal_le_one]
          exact integral_abs_rioCumProb_sub_le_two_mul_alphaMixing hW_meas hW_le j
            (Finset.mem_range.mp hk)
    _ = 2 * (m j : ℝ) * alphaMixing (pastBlockSigma W j)
          (MeasurableSpace.comap (W j) inferInstance) μ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end FixedSequence

end DiscreteRioCoupling

end Papers.arxiv_2610_15974
