module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.BinarySeparator
public import Papers.arxiv_2609_31090.NWaySeparator
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder

/-!
# Threshold Ambiguity: Deterministic and Randomized Posted-Price Revenue Impossibility

This module formalizes Section 5 of `arXiv:2609.31090v3` under standard Lean axioms, establishing
revenue-maximization impossibility results across moment-equivalent nonnegative distributions.

## Main declarations

* `Papers.arxiv_2609_31090.revenue_deterministic_impossibility`: every deterministic posted
  price achieves worst-case relative revenue `< ε` on a moment-equivalent binary separator pair.
* `Papers.arxiv_2609_31090.nwayTargetIdx`, `Papers.arxiv_2609_31090.nwayPriceInterval`,
  `Papers.arxiv_2609_31090.nwayTailConst`: target index `n_h ∈ {N - 1, ..., 2N - 2}`, pairwise
  disjoint high-revenue price intervals `I_h = (B^{n_h - 1}, B^{n_h}]`, and tail constant `C_N`.
* `Papers.arxiv_2609_31090.nway_revenue_localization`: optimal revenue lower bound and
  off-interval revenue localization for the `N`-way separator family.
* `Papers.arxiv_2609_31090.randomized_pricing_all_moments`: for every `ε > 0`, there exists a
  finite all-moment-equivalent family `μ_0, ..., μ_{N-1}` defeating every randomized pricing
  strategy within ratio `< ε`.
* `Papers.arxiv_2609_31090.exists_nontrivial_isRandomizedPriceRule`: non-vacuity witness
  showing that `IsRandomizedPriceRule` admits a genuinely randomized distribution distinct from
  every deterministic Dirac price `Measure.dirac c`.

## Source correspondence

* `sections/revenue.tex` and
  `figures/pricing_localization.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

/-! ### Deterministic Posted-Price Impossibility -/

private lemma binaryMu_postedRevenue_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    postedRevenue (binaryMu n B) B = B := by
  have hprob : IsProbabilityMeasure (binaryMu n B) :=
    (isNonnegDist_binaryMu hn hB).isProbabilityMeasure
  have hcompl : (binaryMu n B) (Ici (B : ℝ))ᶜ = 0 := by
    rw [compl_Ici]
    exact binaryMu_Iio_B hn hB
  have hreal : (binaryMu n B).real (Ici (B : ℝ)) = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).mp hcompl, ENNReal.toReal_one]
  rw [postedRevenue_apply, hreal, mul_one]

private lemma binaryNu_postedRevenue_nB_ge {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B) :
    (B : ℝ) / 4 ≤ postedRevenue (binaryNu n B) ((n * B : ℕ) : ℝ) := by
  have hprob : IsProbabilityMeasure (binaryNu n B) :=
    (isNonnegDist_binaryNu hn hB).isProbabilityMeasure
  have hsing : (binaryNu n B).real {((n * B : ℕ) : ℝ)} = binaryNuProb n B 2 := by
    simpa only [binaryNode_two] using binaryNu_real_singleton hn hB 2
  have hp2 : 1 / (4 * (n : ℝ)) ≤ (binaryNu n B).real (Ici ((n * B : ℕ) : ℝ)) := by
    refine (binaryNuProb_two_ge hn hB).trans (hsing ▸ ?_)
    exact measureReal_mono (singleton_subset_iff.mpr le_rfl)
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  have hn_pos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := mod_cast hn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ ((n * B : ℕ) : ℝ))
  rw [← postedRevenue_apply] at hmul
  refine le_trans ?_ hmul
  rw [hnb]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  exact le_rfl

private lemma binaryNu_postedRevenue_le_of_Ioc_one_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    {v : ℝ} (hv1 : 1 < v) (hvB : v ≤ B) :
    postedRevenue (binaryNu n B) v ≤ 2 * (B : ℝ) / (n : ℝ) := by
  have hprob : IsProbabilityMeasure (binaryNu n B) :=
    (isNonnegDist_binaryNu hn hB).isProbabilityMeasure
  have hsub : Ici v ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := by
    intro x hx hmem
    rw [mem_singleton_iff] at hmem
    rw [mem_Ici] at hx
    linarith
  have hcompl : (binaryNu n B).real (Ici v) ≤ 1 - binaryNuProb n B 0 := by
    have h1 : (binaryNu n B).real (Ici v) ≤ (binaryNu n B).real ({(1 : ℝ)}ᶜ) :=
      measureReal_mono hsub
    have h2 : (binaryNu n B).real ({(1 : ℝ)}ᶜ) = 1 - (binaryNu n B).real {(1 : ℝ)} := by
      rw [measureReal_compl (measurableSet_singleton 1), probReal_univ]
    have h3 : (binaryNu n B).real {(1 : ℝ)} = binaryNuProb n B 0 := by
      simpa only [binaryNode_zero] using binaryNu_real_singleton hn hB 0
    linarith
  have htail : (binaryNu n B).real (Ici v) ≤ 2 / (n : ℝ) := by
    linarith [binaryNuProb_zero_ge hn hB]
  rw [postedRevenue_apply]
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hnn : 0 ≤ (binaryNu n B).real (Ici v) := measureReal_nonneg
  calc
    v * (binaryNu n B).real (Ici v) ≤ (B : ℝ) * (2 / (n : ℝ)) :=
      mul_le_mul hvB htail hnn hB0
    _ = 2 * (B : ℝ) / (n : ℝ) := by ring

private lemma binaryMu_postedRevenue_le_of_gt_B {n B : ℕ} (hn : 3 ≤ n) (hB : 3 ≤ B)
    {v : ℝ} (hv : (B : ℝ) < v) :
    postedRevenue (binaryMu n B) v ≤
      16 * (n : ℝ) * (B : ℝ) ^ 2 / binaryNode n B 3 := by
  have hW_pos : 0 < binaryNormalizer n B := by
    have : (3 : ℝ) ≤ n := mod_cast hn
    linarith [le_binaryNormalizer hn hB]
  have hW_ge : (n : ℝ) ≤ binaryNormalizer n B := le_binaryNormalizer hn hB
  have hsumm : Summable (fun j : ℕ ↦ (Ici v).indicator (fun _ ↦ binaryMuProb n B j)
      (binaryNode n B j)) := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
      (summable_binaryMuProb hn hB)
    · by_cases hmem : binaryNode n B j ∈ Ici v <;>
        simp [hmem, binaryMuProb_nonneg hn hB j]
    · by_cases hmem : binaryNode n B j ∈ Ici v <;>
        simp [hmem, binaryMuProb_nonneg hn hB j]
  have hrev_eq : postedRevenue (binaryMu n B) v =
      ∑' j : ℕ, v * (Ici v).indicator (fun _ ↦ binaryMuProb n B j) (binaryNode n B j) := by
    rw [postedRevenue_apply, binaryMu_def,
      discreteMeasure_real_apply (binaryMuProb_nonneg hn hB) (summable_binaryMuProb hn hB)
        measurableSet_Ici,
      tsum_mul_left]
  have hterm_summ : Summable (fun j : ℕ ↦
      v * (Ici v).indicator (fun _ ↦ binaryMuProb n B j) (binaryNode n B j)) :=
    hsumm.mul_left v
  have hterm_le (j : ℕ) :
      v * (Ici v).indicator (fun _ ↦ binaryMuProb n B j) (binaryNode n B j) ≤
        if j < 3 then 0
        else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹ := by
    have hxj_pos := binaryNode_pos hn hB j
    have hq_le : binaryMuProb n B j ≤ |binaryWeight n B j| / binaryNormalizer n B := by
      rw [binaryMuProb_def]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (abs_nonneg _) hW_pos.le
    have hbd : binaryNode n B j * binaryMuProb n B j ≤
        (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹ := by
      have h1 : binaryNode n B j * binaryMuProb n B j ≤
          binaryNode n B j * (|binaryWeight n B j| / binaryNormalizer n B) :=
        mul_le_mul_of_nonneg_left hq_le hxj_pos.le
      have h2 : |binaryWeight n B j| / binaryNormalizer n B ≤
          (8 * ((n * B : ℕ) : ℝ) ^ 2 / (binaryNode n B j) ^ 2) / binaryNormalizer n B :=
        div_le_div_of_nonneg_right (abs_binaryWeight_le_sq hn hB j) hW_pos.le
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hxj_pos.le)
      refine h3.trans_eq ?_
      have hx0 : binaryNode n B j ≠ 0 := hxj_pos.ne'
      have hW0 : binaryNormalizer n B ≠ 0 := hW_pos.ne'
      field_simp
    rcases lt_or_ge j 3 with hj3 | hj3
    · have hj0 : v * (Ici v).indicator (fun _ ↦ binaryMuProb n B j) (binaryNode n B j) = 0 := by
        interval_cases j
        · have hnot : binaryNode n B 0 ∉ Ici v := by
            rw [binaryNode_zero, mem_Ici]
            have : (3 : ℝ) ≤ B := mod_cast hB
            linarith
          rw [indicator_of_notMem hnot, mul_zero]
        · have hnot : binaryNode n B 1 ∉ Ici v := by
            rw [binaryNode_one, mem_Ici]
            linarith
          rw [indicator_of_notMem hnot, mul_zero]
        · rw [binaryMuProb_two]
          simp
      simp only [hj3, ↓reduceIte, hj0, le_rfl]
    · have hnot : ¬ j < 3 := by omega
      simp only [hnot, ↓reduceIte]
      by_cases hmem : binaryNode n B j ∈ Ici v
      · simp only [indicator_of_mem hmem]
        have hvx : v ≤ binaryNode n B j := mem_Ici.mp hmem
        exact (mul_le_mul_of_nonneg_right hvx (binaryMuProb_nonneg hn hB j)).trans hbd
      · simp only [indicator_of_notMem hmem, mul_zero]
        exact mul_nonneg (div_nonneg (by positivity) hW_pos.le) (inv_nonneg.mpr hxj_pos.le)
  have hinv_summ : Summable (fun j : ℕ ↦
      if j < 3 then (0 : ℝ)
      else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹) := by
    rw [← summable_nat_add_iff 3]
    have htail_summ : Summable (fun m : ℕ ↦
        (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B (m + 3))⁻¹) :=
      ((summable_nat_add_iff 3).mpr (summable_inv_binaryNode hn hB)).mul_left _
    refine htail_summ.congr fun m ↦ ?_
    have hm : ¬ m + 3 < 3 := by omega
    simp [hm]
  have hsplit : (∑' j : ℕ, if j < 3 then (0 : ℝ)
      else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (binaryNode n B j)⁻¹) =
      (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) *
        ∑' m : ℕ, (binaryNode n B (m + 3))⁻¹ := by
    rw [← hinv_summ.sum_add_tsum_nat_add 3]
    have hinit : (∑ j ∈ Finset.range 3, if j < 3 then (0 : ℝ)
        else (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) *
          (binaryNode n B j)⁻¹) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_range] at hj; simp [hj]
    rw [hinit, zero_add, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hm : ¬ m + 3 < 3 := by omega
    simp [hm]
  have hstep1 : postedRevenue (binaryMu n B) v ≤
      (8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B) * (2 / binaryNode n B 3) := by
    rw [hrev_eq]
    refine (hterm_summ.tsum_le_tsum hterm_le hinv_summ).trans ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (tsum_inv_binaryNode_add_le hn hB le_rfl)
      (div_nonneg (by positivity) hW_pos.le)
  refine hstep1.trans ?_
  have hn_pos : (0 : ℝ) < n := by
    have : (3 : ℝ) ≤ n := mod_cast hn
    linarith
  have h1 : 8 * ((n * B : ℕ) : ℝ) ^ 2 / binaryNormalizer n B ≤
      8 * ((n * B : ℕ) : ℝ) ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn_pos hW_ge
  have h2_nonneg : 0 ≤ 2 / binaryNode n B 3 :=
    div_nonneg zero_le_two (binaryNode_pos hn hB 3).le
  refine (mul_le_mul_of_nonneg_right h1 h2_nonneg).trans_eq ?_
  have hnb : ((n * B : ℕ) : ℝ) = (n : ℝ) * B := Nat.cast_mul n B
  rw [hnb]
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  ring

/-- Every deterministic posted price fails to achieve an `ε`-approximation simultaneously on a
moment-equivalent binary separator pair. -/
theorem revenue_deterministic_impossibility {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ ν : Measure ℝ, IsNonnegDist μ ∧ IsNonnegDist ν ∧ MomentEquivalent μ ν ∧
      0 < optPostedRevenue μ ∧ 0 < optPostedRevenue ν ∧
      ∀ v > 0, min (postedRevenue μ v / optPostedRevenue μ)
        (postedRevenue ν v / optPostedRevenue ν) < ε := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  let B : ℕ := Nat.ceil (4 / ε) + 1
  let n : ℕ := 2 * B
  have h4ε : 4 < 4 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hceil_gt : (4 : ℝ) < (Nat.ceil (4 / ε) : ℝ) := lt_of_lt_of_le h4ε (Nat.le_ceil _)
  have hceil_ge : 5 ≤ Nat.ceil (4 / ε) := by
    by_contra hle
    have h4 : (Nat.ceil (4 / ε) : ℝ) ≤ 4 := by exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ 4)
    linarith
  have hB5 : 5 ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  have hn10 : 10 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hB_pos : (0 : ℝ) < B := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have h4_div_B_lt : 4 / (B : ℝ) < ε := by
    have hlt : 4 / ε < (B : ℝ) := by
      have h1 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 / ε) : ℝ) < (B : ℝ) := by
        dsimp only [B]
        push_cast
        linarith
      exact lt_of_le_of_lt h1 h2
    exact (div_lt_iff₀ hB_pos).mpr (by linarith [(div_lt_iff₀ hε0).mp hlt])
  have h8_div_n_lt : 8 / (n : ℝ) < ε := by
    have hn_eq : (n : ℝ) = 2 * (B : ℝ) := by dsimp only [n]; push_cast; ring
    rw [hn_eq, show 8 / (2 * (B : ℝ)) = 4 / (B : ℝ) by ring]
    exact h4_div_B_lt
  let μ := binaryMu n B
  let ν := binaryNu n B
  have hμ_dist : IsNonnegDist μ := isNonnegDist_binaryMu hn3 hB3
  have hν_dist : IsNonnegDist ν := isNonnegDist_binaryNu hn3 hB3
  have hμ_int : Integrable id μ := (hasAllMoments_binaryMu hn3 hB3).integrable_id
  have hν_int : Integrable id ν := (hasAllMoments_binaryNu hn3 hB3).integrable_id
  have hoptμ : (B : ℝ) ≤ optPostedRevenue μ := by
    rw [← binaryMu_postedRevenue_B hn3 hB3]
    exact hμ_dist.postedRevenue_le_optPostedRevenue hμ_int hB_pos
  have hoptν : (B : ℝ) / 4 ≤ optPostedRevenue ν := by
    have hnb_pos : (0 : ℝ) < ((n * B : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_pos hn_pos hB_pos
    exact (binaryNu_postedRevenue_nB_ge hn3 hB3).trans
      (hν_dist.postedRevenue_le_optPostedRevenue hν_int hnb_pos)
  have hoptμ_pos : 0 < optPostedRevenue μ := lt_of_lt_of_le hB_pos hoptμ
  have hoptν_pos : 0 < optPostedRevenue ν := lt_of_lt_of_le (by positivity) hoptν
  refine ⟨μ, ν, hμ_dist, hν_dist, momentEquivalent_binaryMu_binaryNu hn3 hB3,
    hoptμ_pos, hoptν_pos, fun v hv ↦ ?_⟩
  rcases le_or_gt v 1 with hv1 | hv1
  · have hprob : IsProbabilityMeasure ν := hν_dist.isProbabilityMeasure
    have hrev_le : postedRevenue ν v ≤ 1 := by
      rw [postedRevenue_apply]
      have h1 : ν.real (Ici v) ≤ 1 :=
        (measureReal_mono (μ := ν) (subset_univ (Ici v))).trans_eq probReal_univ
      nlinarith [measureReal_nonneg (μ := ν) (s := Ici v)]
    have hratio : postedRevenue ν v / optPostedRevenue ν < ε := by
      have hdiv : postedRevenue ν v / optPostedRevenue ν ≤ 1 / ((B : ℝ) / 4) :=
        div_le_div₀ zero_le_one hrev_le (by positivity) hoptν
      rw [show 1 / ((B : ℝ) / 4) = 4 / (B : ℝ) by ring] at hdiv
      exact lt_of_le_of_lt hdiv h4_div_B_lt
    exact min_lt_iff.mpr (Or.inr hratio)
  · rcases le_or_gt v (B : ℝ) with hvB | hvB
    · have hrev_le : postedRevenue ν v ≤ 2 * (B : ℝ) / (n : ℝ) :=
        binaryNu_postedRevenue_le_of_Ioc_one_B hn3 hB3 hv1 hvB
      have hratio : postedRevenue ν v / optPostedRevenue ν < ε := by
        have hdiv : postedRevenue ν v / optPostedRevenue ν ≤
            (2 * (B : ℝ) / (n : ℝ)) / ((B : ℝ) / 4) :=
          div_le_div₀ (by positivity) hrev_le (by positivity) hoptν
        have hB0 : (B : ℝ) ≠ 0 := hB_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        rw [show (2 * (B : ℝ) / (n : ℝ)) / ((B : ℝ) / 4) = 8 / (n : ℝ) by
          field_simp; ring] at hdiv
        exact lt_of_le_of_lt hdiv h8_div_n_lt
      exact min_lt_iff.mpr (Or.inr hratio)
    · have hrev_le : postedRevenue μ v ≤ 16 * (n : ℝ) * (B : ℝ) ^ 2 / binaryNode n B 3 :=
        binaryMu_postedRevenue_le_of_gt_B hn3 hB3 hvB
      have hx3_ge : ((n * B : ℕ) : ℝ) ^ 3 ≤ binaryNode n B 3 := by
        change _ ≤ binaryNode n B (1 + 2)
        rw [binaryNode_add_two, pow_one]
        exact pow_le_pow_right₀ (by exact_mod_cast (by nlinarith : 1 ≤ n * B)) hB3
      have hx3_pos : 0 < binaryNode n B 3 := binaryNode_pos hn3 hB3 3
      have hratio_le_4B :
          16 * (n : ℝ) * (B : ℝ) ^ 2 / binaryNode n B 3 / (B : ℝ) ≤ 4 / (B : ℝ) := by
        have h1 : 16 * (n : ℝ) * (B : ℝ) ^ 2 / binaryNode n B 3 / (B : ℝ) =
            16 * (n : ℝ) * (B : ℝ) / binaryNode n B 3 := by
          have _ := hB_pos.ne'; field_simp
        rw [h1, div_le_div_iff₀ hx3_pos hB_pos]
        have hn2 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by
          nlinarith [show (10 : ℝ) ≤ n from mod_cast hn10]
        have hnb_mul : ((n * B : ℕ) : ℝ) ^ 3 = (n : ℝ) ^ 3 * (B : ℝ) ^ 3 := by
          rw [Nat.cast_mul, mul_pow]
        have hpow_le : 4 * (n : ℝ) * (B : ℝ) ^ 3 ≤ ((n * B : ℕ) : ℝ) ^ 3 := by
          rw [hnb_mul]
          calc 4 * (n : ℝ) * (B : ℝ) ^ 3 ≤ 100 * ((n : ℝ) * (B : ℝ) ^ 3) := by
                nlinarith [pow_pos hB_pos 3]
            _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * (B : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right hn2 (by positivity)
            _ = (n : ℝ) ^ 3 * (B : ℝ) ^ 3 := by ring
        have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
        calc 16 * (n : ℝ) * (B : ℝ) * (B : ℝ)
            ≤ 16 * (n : ℝ) * (B : ℝ) * (B : ℝ) * (B : ℝ) :=
              le_mul_of_one_le_right (by positivity) hB1
          _ = 4 * (4 * (n : ℝ) * (B : ℝ) ^ 3) := by ring
          _ ≤ 4 * binaryNode n B 3 := by linarith [hpow_le, hx3_ge]
      have hratio : postedRevenue μ v / optPostedRevenue μ < ε := by
        have hdiv : postedRevenue μ v / optPostedRevenue μ ≤
            16 * (n : ℝ) * (B : ℝ) ^ 2 / binaryNode n B 3 / (B : ℝ) :=
          div_le_div₀ (by positivity) hrev_le hB_pos hoptμ
        exact lt_of_le_of_lt (hdiv.trans hratio_le_4B) h4_div_B_lt
      exact min_lt_iff.mpr (Or.inl hratio)

/-! ### `N`-Way Pricing Intervals and Tail Convergence -/

/-- The unique target exponent index `n_h ∈ {N - 1, ..., 2N - 2}` congruent to `h` modulo `N`. -/
def nwayTargetIdx (N h : ℕ) : ℕ :=
  if h = N - 1 then N - 1 else h + N

theorem nwayTargetIdx_def (N : ℕ) :
    nwayTargetIdx N = fun h ↦ if h = N - 1 then N - 1 else h + N := by rfl

@[simp, grind =]
theorem nwayTargetIdx_apply (N h : ℕ) :
    nwayTargetIdx N h = if h = N - 1 then N - 1 else h + N := by rfl

/-- Target index membership `n_h ∈ {N - 1, ..., 2N - 2}` for `h < N`. -/
theorem nwayTargetIdx_mem_Icc {N h : ℕ} (hN : 2 ≤ N) (hh : h < N) :
    nwayTargetIdx N h ∈ Finset.Icc (N - 1) (2 * N - 2) := by
  rw [nwayTargetIdx_apply, Finset.mem_Icc]
  split_ifs with heq <;> omega

/-- Residue-class property `n_h % N = h` for `h < N`. -/
theorem nwayTargetIdx_mod {N h : ℕ} (hh : h < N) :
    nwayTargetIdx N h % N = h := by
  rw [nwayTargetIdx_apply]
  split_ifs with heq
  · rw [heq]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hh

/-- Unique characterization of `n_h` within `{N - 1, ..., 2N - 2}` by its residue modulo `N`. -/
theorem eq_nwayTargetIdx_of_mem_Icc {N h j : ℕ} (hN : 2 ≤ N) (hh : h < N)
    (hj : j ∈ Finset.Icc (N - 1) (2 * N - 2)) (hmod : j % N = h) :
    j = nwayTargetIdx N h := by
  rw [Finset.mem_Icc] at hj
  rw [nwayTargetIdx_apply]
  split_ifs with heq
  · have : j = N - 1 ∨ N ≤ j := by omega
    rcases this with rfl | hjN
    · rfl
    · have hj_mod : j % N = j - N := by
        have hlt : j - N < N := by omega
        calc
          j % N = ((j - N) + N) % N := by congr 1; omega
          _ = (j - N) % N := Nat.add_mod_right _ _
          _ = j - N := Nat.mod_eq_of_lt hlt
      omega
  · have hj_ne : j ≠ N - 1 := by
      intro hEq
      subst hEq
      rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact heq hmod.symm
    have hjN : N ≤ j := by omega
    have hj_mod : j % N = j - N := by
      have hlt : j - N < N := by omega
      calc
        j % N = ((j - N) + N) % N := by congr 1; omega
        _ = (j - N) % N := Nat.add_mod_right _ _
        _ = j - N := Nat.mod_eq_of_lt hlt
    omega

/-- Exact exponent gap `n_h - e(n_h) = N - 1` at the target index `n_h` (`h < N`, `2 ≤ N`). -/
theorem nwayTargetIdx_sub_nwayExp {N h : ℕ} (hN : 2 ≤ N) (hh : h < N) :
    (nwayTargetIdx N h : ℤ) - (nwayExp N (nwayTargetIdx N h) : ℤ) = (N : ℤ) - 1 :=
  (nwayExp_sub_eq_iff hN (nwayTargetIdx N h)).mpr (nwayTargetIdx_mem_Icc hN hh)

/-- The localized high-revenue price interval `I_h := (B^{n_h - 1}, B^{n_h}]`. -/
def nwayPriceInterval (B N h : ℕ) : Set ℝ :=
  Set.Ioc ((B : ℝ) ^ (nwayTargetIdx N h - 1)) ((B : ℝ) ^ (nwayTargetIdx N h))

theorem nwayPriceInterval_def (B N : ℕ) :
    nwayPriceInterval B N = fun h ↦
      Set.Ioc ((B : ℝ) ^ (nwayTargetIdx N h - 1)) ((B : ℝ) ^ (nwayTargetIdx N h)) := by rfl

@[simp, grind =]
theorem nwayPriceInterval_apply (B N h : ℕ) :
    nwayPriceInterval B N h =
      Set.Ioc ((B : ℝ) ^ (nwayTargetIdx N h - 1)) ((B : ℝ) ^ (nwayTargetIdx N h)) := by rfl

/-- Measurability of `nwayPriceInterval B N h`. -/
theorem measurableSet_nwayPriceInterval (B N h : ℕ) :
    MeasurableSet (nwayPriceInterval B N h) := by
  rw [nwayPriceInterval_apply]
  exact measurableSet_Ioc

/-- Every price in `nwayPriceInterval B N h` is strictly positive for `2 ≤ B`. -/
theorem nwayPriceInterval_subset_Ioi {B N h : ℕ} (hB : 2 ≤ B) :
    nwayPriceInterval B N h ⊆ Set.Ioi 0 := by
  intro v hv
  rw [nwayPriceInterval_apply, mem_Ioc] at hv
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  exact mem_Ioi.mpr (lt_of_le_of_lt (pow_nonneg hB0.le _) hv.1)

/-- Pairwise disjointness of the localized price intervals `{I_h : h ∈ Fin N}` (`B, N ≥ 2`). -/
theorem pairwise_disjoint_nwayPriceInterval {B N : ℕ} (hB : 2 ≤ B) (_hN : 2 ≤ N) :
    Pairwise (Function.onFun Disjoint fun h : Fin N ↦ nwayPriceInterval B N h.1) := by
  intro h₁ h₂ hne
  change Disjoint (nwayPriceInterval B N h₁.1) (nwayPriceInterval B N h₂.1)
  have hk_ne : nwayTargetIdx N h₁.1 ≠ nwayTargetIdx N h₂.1 := by
    intro hEq
    have hmod := congrArg (· % N) hEq
    rw [nwayTargetIdx_mod h₁.2, nwayTargetIdx_mod h₂.2] at hmod
    exact hne (Fin.ext hmod)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hdisj {a b : ℕ} (hab : nwayTargetIdx N a < nwayTargetIdx N b) :
      Disjoint (nwayPriceInterval B N a) (nwayPriceInterval B N b) := by
    rw [nwayPriceInterval_apply, nwayPriceInterval_apply]
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rw [mem_Ioc] at hv₁ hv₂
    have hpow : (B : ℝ) ^ nwayTargetIdx N a ≤ (B : ℝ) ^ (nwayTargetIdx N b - 1) :=
      pow_le_pow_right₀ hB1 (by omega)
    linarith
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact hdisj hlt
  · exact (hdisj hgt).symm

/-- The convergent series constant
`C_N := ∑_{j ∉ {N - 1, ..., 2N - 2}} 2^{2j - e(j) - (N - 2)}`. -/
noncomputable def nwayTailConst (N : ℕ) : ℝ :=
  ∑' j : ℕ, if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
    else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2))

theorem nwayTailConst_def :
    nwayTailConst = fun N ↦ ∑' j : ℕ,
      if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
      else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) := by rfl

@[simp, grind =]
theorem nwayTailConst_apply (N : ℕ) :
    nwayTailConst N = ∑' j : ℕ,
      if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
      else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) := by rfl

private lemma two_mul_nwayExp_int {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    2 * (nwayExp N j : ℤ) =
      ((N : ℤ) - 1) * ((j / (N - 1) : ℕ) : ℤ) * (((j / (N - 1) : ℕ) : ℤ) - 1) +
        2 * ((j / (N - 1) : ℕ) : ℤ) * ((j % (N - 1) : ℕ) : ℤ) := by
  set L := j / (N - 1)
  set b := j % (N - 1)
  have hr : (nwayExp N j : ℝ) = ((N : ℝ) - 1) * (L : ℝ) * ((L : ℝ) - 1) / 2 +
      (L : ℝ) * (b : ℝ) := nwayExp_cast_real (by omega : 1 ≤ N) j
  refine Int.cast_injective (α := ℝ) ?_
  push_cast
  linarith

private lemma nwayTail_exp_block_bound {N j : ℕ} (hN : 2 ≤ N) (hj : 3 * (N - 1) ≤ j) :
    (2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2) ≤
      (2 * (N : ℤ) + 2) - ((j / (N - 1) : ℕ) : ℤ) := by
  set d := N - 1
  have hd : 1 ≤ d := by omega
  set L := j / d
  set b := j % d
  have hL3 : 3 ≤ L := (Nat.le_div_iff_mul_le hd).mpr hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hL3
  have hjb : (j : ℤ) = (d : ℤ) * (L : ℤ) + (b : ℤ) := by
    exact_mod_cast (Nat.div_add_mod j d).symm
  have h2e := two_mul_nwayExp_int hN j
  have hL_cast : (L : ℤ) = (k : ℤ) + 3 := by exact_mod_cast hk
  have hd_cast : (d : ℤ) = (N : ℤ) - 1 := by omega
  have h2e' : 2 * (nwayExp N j : ℤ) =
      (d : ℤ) * (L : ℤ) * ((L : ℤ) - 1) + 2 * (L : ℤ) * (b : ℤ) := by
    change 2 * (nwayExp N j : ℤ) =
      ((N : ℤ) - 1) * (L : ℤ) * ((L : ℤ) - 1) + 2 * (L : ℤ) * (b : ℤ) at h2e
    rwa [← hd_cast] at h2e
  have hk_nn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hd_ge1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hb_nn : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hk_sq : (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  have hdk : 2 * (k : ℤ) ≤ (d : ℤ) * ((k : ℤ) + (k : ℤ) ^ 2) := by nlinarith
  have hbk : (0 : ℤ) ≤ (b : ℤ) * ((k : ℤ) + 1) := by nlinarith
  have hN_eq : (N : ℤ) = (d : ℤ) + 1 := by omega
  have hdiff : 2 * ((2 * (N : ℤ) + 2) - (L : ℤ)) -
      2 * ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) =
      ((d : ℤ) * ((k : ℤ) + (k : ℤ) ^ 2) - 2 * (k : ℤ)) + 2 * ((b : ℤ) * ((k : ℤ) + 1)) := by
    rw [hjb, hN_eq]
    rw [hL_cast] at h2e' ⊢
    linear_combination h2e'
  linarith

/-- Convergence of the defining series for `nwayTailConst N` when `2 ≤ N`. -/
theorem summable_nwayTailTerm {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun j : ℕ ↦
      if j ∈ Finset.Icc (N - 1) (2 * N - 2) then (0 : ℝ)
      else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2))) := by
  let f : ℕ → ℝ := fun j ↦
    if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
    else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2))
  change Summable f
  rw [← summable_nat_add_iff (3 * (N - 1))]
  let d := N - 1
  have hd : 1 ≤ d := by omega
  let C0 : ℝ := (2 : ℝ) ^ (2 * (N : ℤ) + 2)
  have hC0 : 0 ≤ C0 := by positivity
  have hbound : Summable (fun j : ℕ ↦ C0 * ((1 / 2 : ℝ) ^ (j / d))) := by
    refine summable_of_sum_le (c := (d : ℝ) * (C0 * 2)) (fun _ ↦ by positivity) fun s ↦ ?_
    let M : ℕ := s.sup (fun j ↦ j / d) + 1
    let φ : ℕ → ℕ × Fin d := fun j ↦ (j / d, ⟨j % d, Nat.mod_lt j hd⟩)
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ hEq
      have hdiv : j₁ / d = j₂ / d := congrArg Prod.fst hEq
      have hmod : j₁ % d = j₂ % d := congrArg (fun p ↦ (p.2 : ℕ)) hEq
      rw [← Nat.div_add_mod j₁ d, ← Nat.div_add_mod j₂ d, hdiv, hmod]
    have hmap : ∀ j ∈ s, φ j ∈ (Finset.range M) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro j hj
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ j / d) hj)),
        Finset.mem_univ _⟩
    have hsum1 : ∑ j ∈ s, C0 * (1 / 2 : ℝ) ^ (j / d) =
        ∑ p ∈ s.image φ, C0 * (1 / 2 : ℝ) ^ p.1 := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ hEq ↦ hφ_inj hEq)]
    have hsum2 : ∑ p ∈ s.image φ, C0 * (1 / 2 : ℝ) ^ p.1 ≤
        ∑ p ∈ (Finset.range M) ×ˢ (Finset.univ : Finset (Fin d)), C0 * (1 / 2 : ℝ) ^ p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
        (fun _ _ _ ↦ by positivity)
    have hsum3 :
        ∑ p ∈ (Finset.range M) ×ˢ (Finset.univ : Finset (Fin d)), C0 * (1 / 2 : ℝ) ^ p.1 =
          (d : ℝ) * (C0 * ∑ L ∈ Finset.range M, (1 / 2 : ℝ) ^ L) := by
      rw [Finset.sum_product]
      dsimp only
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hgeom : ∑ L ∈ Finset.range M, (1 / 2 : ℝ) ^ L ≤ 2 :=
      (summable_geometric_two.sum_le_tsum (Finset.range M)
        (fun _ _ ↦ by positivity)).trans_eq tsum_geometric_two
    refine (hsum1 ▸ hsum2).trans ?_
    rw [hsum3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom hC0) (Nat.cast_nonneg d)
  have hshift : Summable (fun m : ℕ ↦ C0 * (1 / 2 : ℝ) ^ ((m + 3 * d) / d)) :=
    (summable_nat_add_iff (3 * d)).mpr hbound
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hshift
  · dsimp only [f]
    split_ifs <;> positivity
  · dsimp only [f]
    split_ifs
    · positivity
    · have hexp := nwayTail_exp_block_bound hN (by omega : 3 * (N - 1) ≤ m + 3 * d)
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      refine hz.trans_eq ?_
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, ← inv_pow,
        one_div]

/-- Nonnegativity `0 ≤ nwayTailConst N`. -/
theorem nwayTailConst_nonneg (N : ℕ) : 0 ≤ nwayTailConst N := by
  rw [nwayTailConst_apply]
  refine tsum_nonneg fun j ↦ ?_
  split_ifs <;> positivity

/-! ### `N`-Way Revenue Localization and Randomized Pricing Impossibility -/

private lemma zpow_le_two_zpow_of_nonpos {B : ℕ} (hB : 2 ≤ B) {k : ℤ} (hk : k ≤ 0) :
    (B : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
  let m : ℕ := (-k).toNat
  have hkm : k = -(m : ℤ) := by
    have hm : (m : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk)
    omega
  rw [hkm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have h2m : (2 : ℝ) ^ m ≤ (B : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hB) m
  exact inv_anti₀ (by positivity) h2m

private lemma nway_revenue_tail_bound {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (_hh : h < N)
    {v : ℝ} (hv : 0 < v) :
    (∑' j : ℕ,
      if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
      else v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j)) ≤
      nwayTailConst N * (B : ℝ) ^ (N - 2) := by
  have hW_ge : 1 ≤ nwayNormalizer B N := (nwayNormalizer_bounds hB hN).1
  have hW_pos : 0 < nwayNormalizer B N := lt_of_lt_of_le zero_lt_one hW_ge
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hB_pos : (0 : ℝ) < B := by positivity
  let term : ℕ → ℝ := fun j ↦
    if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
    else v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j)
  let bound : ℕ → ℝ := fun j ↦
    (if j ∈ Finset.Icc (N - 1) (2 * N - 2) then (0 : ℝ)
      else (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2))) *
      (B : ℝ) ^ (N - 2)
  have hbound_summ : Summable bound := (summable_nwayTailTerm hN).mul_right ((B : ℝ) ^ (N - 2))
  have hle (j : ℕ) : term j ≤ bound j := by
    dsimp only [term, bound]
    by_cases hj : j ∈ Finset.Icc (N - 1) (2 * N - 2)
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      by_cases hmem : (B : ℝ) ^ j ∈ Ici v
      · simp only [indicator_of_mem hmem]
        have hvB : v ≤ (B : ℝ) ^ j := mem_Ici.mp hmem
        have hw_le : nwayWeight B N h j ≤ nwayCoeff B N j := by
          rw [nwayWeight_apply]
          split_ifs
          · exact div_le_self (nwayCoeff_nonneg B N j) hW_ge
          · exact nwayCoeff_nonneg B N j
        have hstep1 : v * nwayWeight B N h j ≤ (B : ℝ) ^ j * nwayCoeff B N j :=
          mul_le_mul hvB hw_le (nwayWeight_nonneg hB hN h j) (pow_nonneg hB_pos.le j)
        have hcoeff := (nwayCoeff_bounds hB hN j).2
        have hstep2 : (B : ℝ) ^ j * nwayCoeff B N j ≤
            (2 : ℝ) ^ j * (B : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ)) := by
          refine (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hB_pos.le j)).trans_eq ?_
          rw [zpow_sub₀ hB0, zpow_natCast, zpow_natCast]
          ring
        have hk : (j : ℤ) - (nwayExp N j : ℤ) - ((N : ℤ) - 2) ≤ 0 := by
          have := nwayExp_sub_le_of_notMem hN hj
          linarith
        have hz_split : (B : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ)) =
            (B : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) * (B : ℝ) ^ (N - 2) := by
          have hN2 : ((N : ℤ) - 2) = ((N - 2 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : (N : ℤ) - 2 = ((N - 2 : ℕ) : ℤ))
          rw [← zpow_natCast (B : ℝ) (N - 2), ← hN2, ← zpow_add₀ hB0]
          congr 1
          ring
        have hz_le := zpow_le_two_zpow_of_nonpos hB hk
        have hstep3 : (2 : ℝ) ^ j * (B : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ)) ≤
            (2 : ℝ) ^ ((2 * (j : ℤ)) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) *
              (B : ℝ) ^ (N - 2) := by
          rw [hz_split]
          have hmul : (2 : ℝ) ^ j * ((B : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) *
              (B : ℝ) ^ (N - 2)) ≤
              (2 : ℝ) ^ j * ((2 : ℝ) ^ ((j : ℤ) - (nwayExp N j : ℤ) - ((N : ℤ) - 2)) *
                (B : ℝ) ^ (N - 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hz_le (pow_nonneg hB_pos.le _)) (by positivity)
          refine hmul.trans_eq ?_
          rw [← zpow_natCast (2 : ℝ) j, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 2
          ring
        exact hstep1.trans (hstep2.trans hstep3)
      · simp only [indicator_of_notMem hmem, mul_zero]
        positivity
  have hterm_summ : Summable term := by
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) hle hbound_summ
    dsimp only [term]
    split_ifs
    · exact le_rfl
    · by_cases hmem : (B : ℝ) ^ j ∈ Ici v
      · rw [indicator_of_mem hmem]
        exact mul_nonneg hv.le (nwayWeight_nonneg hB hN h j)
      · rw [indicator_of_notMem hmem, mul_zero]
  have hsum := hterm_summ.tsum_le_tsum hle hbound_summ
  refine hsum.trans_eq ?_
  dsimp only [bound]
  rw [tsum_mul_right, nwayTailConst_apply]

/-- Revenue localization for `nwayMeasure B N h`:
for `B, N ≥ 2` and `h < N`, optimal revenue is at least `B^{N - 1} / 4`, while outside
`nwayPriceInterval B N h` revenue is bounded by `(2^{2N - 2} + C_N) B^{N - 2}`. -/
theorem nway_revenue_localization {B N h : ℕ} (hB : 2 ≤ B) (hN : 2 ≤ N) (hh : h < N) :
    (B : ℝ) ^ (N - 1) / 4 ≤ optPostedRevenue (nwayMeasure B N h) ∧
    ∀ v : ℝ, v ∉ nwayPriceInterval B N h →
      postedRevenue (nwayMeasure B N h) v ≤
        ((2 : ℝ) ^ (2 * N - 2) + nwayTailConst N) * (B : ℝ) ^ (N - 2) := by
  have hdist := isNonnegDist_nwayMeasure hB hN hh
  have hint : Integrable id (nwayMeasure B N h) :=
    (hasAllMoments_nwayMeasure hB hN h).integrable_id
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hB_pos : (0 : ℝ) < B := by positivity
  have hW_pos : 0 < nwayNormalizer B N := (nwayNormalizer_bounds hB hN).1.trans_lt' zero_lt_one
  have hW_lt4 : nwayNormalizer B N < 4 := (nwayNormalizer_bounds hB hN).2
  let nh := nwayTargetIdx N h
  have hnh_mem : nh ∈ Finset.Icc (N - 1) (2 * N - 2) := nwayTargetIdx_mem_Icc hN hh
  have hnh_mod : nh % N = h := nwayTargetIdx_mod hh
  have hnh_gap : (nh : ℤ) - (nwayExp N nh : ℤ) = (N : ℤ) - 1 := nwayTargetIdx_sub_nwayExp hN hh
  have hnh_ge : N - 1 ≤ nh := (Finset.mem_Icc.mp hnh_mem).1
  have hnh_le : nh ≤ 2 * N - 2 := (Finset.mem_Icc.mp hnh_mem).2
  have hnh_pos : 1 ≤ nh := by omega
  refine ⟨?_, ?_⟩
  · have hv_pos : (0 : ℝ) < (B : ℝ) ^ nh := pow_pos hB_pos nh
    have hopt := hdist.postedRevenue_le_optPostedRevenue hint hv_pos
    have hprob := hdist.isProbabilityMeasure
    have hmono : (nwayMeasure B N h).real {(B : ℝ) ^ nh} ≤
        (nwayMeasure B N h).real (Ici ((B : ℝ) ^ nh)) :=
      measureReal_mono (singleton_subset_iff.mpr le_rfl)
    have hsing : (nwayMeasure B N h).real {(B : ℝ) ^ nh} =
        nwayCoeff B N nh / nwayNormalizer B N := by
      rw [nwayMeasure_real_singleton hB hN hh nh, nwayWeight_apply]
      simp only [hnh_mod, ↓reduceIte]
    have hw_ge :
        ((B : ℝ) ^ nwayExp N nh)⁻¹ / 4 ≤ (nwayMeasure B N h).real (Ici ((B : ℝ) ^ nh)) := by
      rw [hsing] at hmono
      have h1 : ((B : ℝ) ^ nwayExp N nh)⁻¹ / nwayNormalizer B N ≤
          nwayCoeff B N nh / nwayNormalizer B N :=
        div_le_div_of_nonneg_right (nwayCoeff_bounds hB hN nh).1 hW_pos.le
      have h2 : ((B : ℝ) ^ nwayExp N nh)⁻¹ / 4 ≤
          ((B : ℝ) ^ nwayExp N nh)⁻¹ / nwayNormalizer B N :=
        div_le_div_of_nonneg_left (by positivity) hW_pos hW_lt4.le
      exact h2.trans (h1.trans hmono)
    have hexp_eq : nh = (N - 1) + nwayExp N nh := by omega
    have hnh_pow : (B : ℝ) ^ nh = (B : ℝ) ^ (N - 1) * (B : ℝ) ^ nwayExp N nh := by
      conv_lhs => rw [hexp_eq, pow_add]
    have hlow : (B : ℝ) ^ (N - 1) / 4 ≤ postedRevenue (nwayMeasure B N h) ((B : ℝ) ^ nh) := by
      rw [postedRevenue_apply]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw_ge hv_pos.le)
      rw [hnh_pow]
      have hpow0 : (B : ℝ) ^ nwayExp N nh ≠ 0 := pow_ne_zero _ hB0
      field_simp
      exact le_rfl
    exact hlow.trans hopt
  · intro v hvnot
    rcases le_or_gt v 0 with hv0 | hv
    · rw [postedRevenue_apply]
      exact (mul_nonpos_of_nonpos_of_nonneg hv0 measureReal_nonneg).trans
        (mul_nonneg (add_nonneg (by positivity) (nwayTailConst_nonneg N))
          (pow_nonneg hB_pos.le _))
    · have hfull_summ : Summable (fun j : ℕ ↦
          v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j)) := by
        refine Summable.mul_left v (Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
          (summable_nwayWeight hB hN hh))
        · by_cases hmem : (B : ℝ) ^ j ∈ Ici v
          · rw [indicator_of_mem hmem]; exact nwayWeight_nonneg hB hN h j
          · rw [indicator_of_notMem hmem]
        · by_cases hmem : (B : ℝ) ^ j ∈ Ici v
          · rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem hmem]; exact nwayWeight_nonneg hB hN h j
      have hrev_eq : postedRevenue (nwayMeasure B N h) v =
          ∑' j : ℕ, v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j) := by
        rw [postedRevenue_apply, nwayMeasure_real_apply hB hN hh measurableSet_Ici, tsum_mul_left]
      let headTerm : ℕ → ℝ := fun j ↦
        if j ∈ Finset.Icc (N - 1) (2 * N - 2) then
          v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j)
        else 0
      let tailTerm : ℕ → ℝ := fun j ↦
        if j ∈ Finset.Icc (N - 1) (2 * N - 2) then 0
        else v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j)
      have hhead_summ : Summable headTerm := by
        refine summable_of_ne_finset_zero (s := Finset.Icc (N - 1) (2 * N - 2)) fun j hj ↦ ?_
        dsimp only [headTerm]; simp only [hj, ↓reduceIte]
      have htail_summ : Summable tailTerm := by
        have hdiff : tailTerm = fun j ↦
            v * (Ici v).indicator (fun _ ↦ nwayWeight B N h j) ((B : ℝ) ^ j) - headTerm j := by
          ext j; dsimp only [headTerm, tailTerm]; split_ifs <;> ring
        rw [hdiff]; exact hfull_summ.sub hhead_summ
      have hsplit : postedRevenue (nwayMeasure B N h) v =
          (∑' j : ℕ, headTerm j) + ∑' j : ℕ, tailTerm j := by
        rw [hrev_eq, ← hhead_summ.tsum_add htail_summ]
        refine tsum_congr fun j ↦ ?_; dsimp only [headTerm, tailTerm]; split_ifs <;> ring
      have hhead_eq : ∑' j : ℕ, headTerm j = headTerm nh := by
        refine tsum_eq_single nh fun j hj ↦ ?_
        dsimp only [headTerm]
        split_ifs with hmem
        · have hmod_ne : j % N ≠ h := fun hmod ↦
            hj (eq_nwayTargetIdx_of_mem_Icc hN hh hmem hmod)
          by_cases hIci : (B : ℝ) ^ j ∈ Ici v
          · rw [indicator_of_mem hIci, nwayWeight_apply,
              ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hmod_ne, mul_zero]
          · rw [indicator_of_notMem hIci, mul_zero]
        · rfl
      have hhead_le : headTerm nh ≤ (2 : ℝ) ^ (2 * N - 2) * (B : ℝ) ^ (N - 2) := by
        dsimp only [headTerm]; simp only [hnh_mem, ↓reduceIte]
        by_cases hmem : (B : ℝ) ^ nh ∈ Ici v
        · simp only [indicator_of_mem hmem]
          rw [nwayPriceInterval_apply, mem_Ioc, not_and_or, not_lt, not_le] at hvnot
          have hv_le : v ≤ (B : ℝ) ^ (nh - 1) :=
            hvnot.elim id fun hgt ↦ absurd (mem_Ici.mp hmem) (not_le.mpr hgt)
          have hW_ge1 : 1 ≤ nwayNormalizer B N := (nwayNormalizer_bounds hB hN).1
          have hw_le : nwayWeight B N h nh ≤ nwayCoeff B N nh := by
            rw [nwayWeight_apply]; simp only [hnh_mod, ↓reduceIte]
            exact div_le_self (nwayCoeff_nonneg B N nh) hW_ge1
          have hcoeff := (nwayCoeff_bounds hB hN nh).2
          have h1 : v * nwayWeight B N h nh ≤ (B : ℝ) ^ (nh - 1) * nwayCoeff B N nh :=
            mul_le_mul hv_le hw_le (nwayWeight_nonneg hB hN h nh) (pow_nonneg hB_pos.le _)
          have hexp_sub : nh - 1 = (N - 2) + nwayExp N nh := by omega
          have h2 : (B : ℝ) ^ (nh - 1) * nwayCoeff B N nh ≤
              (2 : ℝ) ^ nh * (B : ℝ) ^ (N - 2) := by
            refine (mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hB_pos.le _)).trans_eq ?_
            rw [hexp_sub, pow_add]
            have hpow0 : (B : ℝ) ^ nwayExp N nh ≠ 0 := pow_ne_zero _ hB0
            field_simp
          have h3 : (2 : ℝ) ^ nh * (B : ℝ) ^ (N - 2) ≤
              (2 : ℝ) ^ (2 * N - 2) * (B : ℝ) ^ (N - 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hnh_le)
              (pow_nonneg hB_pos.le _)
          exact h1.trans (h2.trans h3)
        · simp only [indicator_of_notMem hmem, mul_zero]; positivity
      have htail_le : ∑' j : ℕ, tailTerm j ≤ nwayTailConst N * (B : ℝ) ^ (N - 2) :=
        nway_revenue_tail_bound hB hN hh hv
      rw [hsplit, hhead_eq]
      linarith

/-- Measurability of `v ↦ postedRevenue ψ v` for any probability measure `ψ` on `ℝ`. -/
theorem measurable_postedRevenue {ψ : Measure ℝ} [IsProbabilityMeasure ψ] :
    Measurable (postedRevenue ψ) := by
  have hanti : Antitone (fun v : ℝ ↦ ψ.real (Ici v)) := fun v₁ v₂ hv ↦
    measureReal_mono (Ici_subset_Ici.mpr hv)
  have hfun : postedRevenue ψ = fun v : ℝ ↦ v * ψ.real (Ici v) := postedRevenue_def ψ
  rw [hfun]
  exact measurable_id.mul hanti.measurable

/-- Integrability of `postedRevenue ψ` over `(0, ∞)` against any probability measure `lam`
whenever `ψ` is a nonnegative distribution with finite first moment. -/
theorem integrableOn_postedRevenue_Ioi {ψ : Measure ℝ} (hψ : IsNonnegDist ψ)
    (hint : Integrable id ψ) {lam : Measure ℝ} [IsProbabilityMeasure lam] :
    IntegrableOn (postedRevenue ψ) (Ioi 0) lam := by
  have _ : IsProbabilityMeasure ψ := hψ.isProbabilityMeasure
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ ∫ x, x ∂ψ) (Ioi 0) lam :=
    integrableOn_const (hs := measure_ne_top lam _)
  refine hbound_int.mono' (measurable_postedRevenue.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with v hv
  have hv0 : 0 ≤ v := (mem_Ioi.mp hv).le
  have hnn : 0 ≤ postedRevenue ψ v := by
    rw [postedRevenue_apply]; exact mul_nonneg hv0 measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hψ.postedRevenue_le_integral hint v

/-- For every `ε > 0`, there exist `N ≥ 2` and a finite family `μ_0, ..., μ_{N - 1}` of
all-moment-equivalent nonnegative distributions such that every randomized pricing strategy `λ`
suffers relative revenue `< ε` against some `μ_h`. -/
theorem randomized_pricing_all_moments {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (μ : Fin N → Measure ℝ),
      2 ≤ N ∧
      (∀ h : Fin N, IsNonnegDist (μ h) ∧ HasAllMoments (μ h) ∧ 0 < optPostedRevenue (μ h)) ∧
      (∀ h₁ h₂ : Fin N, MomentEquivalent (μ h₁) (μ h₂)) ∧
      ∀ lam : Measure ℝ, IsRandomizedPriceRule lam →
        ∃ h : Fin N, randomizedPostedRevenue (μ h) lam / optPostedRevenue (μ h) < ε := by
  let N : ℕ := max 2 (Nat.floor (2 / ε) + 1)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1N_lt : 1 / (N : ℝ) < ε / 2 := by
    have h2ε : 2 / ε < (N : ℝ) :=
      (Nat.lt_floor_add_one (2 / ε)).trans_le (by exact_mod_cast le_max_right 2 _)
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hε).mp h2ε
    linarith
  let C : ℝ := (2 : ℝ) ^ (2 * N - 2) + nwayTailConst N
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (2 * N - 2) := by positivity
    have h2 : 0 ≤ nwayTailConst N := nwayTailConst_nonneg N
    linarith
  let B : ℕ := max 2 (Nat.ceil (8 * C / ε))
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hB_pos : (0 : ℝ) < B := by positivity
  have h4CB_le : 4 * C / (B : ℝ) ≤ ε / 2 := by
    have h8C : 8 * C / ε ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    rw [div_le_iff₀ hB_pos]
    have hmul := (div_le_iff₀ hε).mp h8C
    linarith
  let μ : Fin N → Measure ℝ := fun h ↦ nwayMeasure B N h.1
  have hprop : ∀ h : Fin N,
      IsNonnegDist (μ h) ∧ HasAllMoments (μ h) ∧ 0 < optPostedRevenue (μ h) := by
    intro h
    have hloc := (nway_revenue_localization hB2 hN2 h.2).1
    have hlow_pos : (0 : ℝ) < (B : ℝ) ^ (N - 1) / 4 := by positivity
    exact ⟨isNonnegDist_nwayMeasure hB2 hN2 h.2, hasAllMoments_nwayMeasure hB2 hN2 h.1,
      lt_of_lt_of_le hlow_pos hloc⟩
  refine ⟨N, μ, hN2, hprop, fun h₁ h₂ ↦ momentEquivalent_nwayMeasure hB2 hN2 h₁.2 h₂.2, ?_⟩
  intro lam hlam
  have _ : IsProbabilityMeasure lam := (isRandomizedPriceRule_iff.mp hlam).1
  have hsum_le : ∑ h : Fin N, lam.real (nwayPriceInterval B N h.1) ≤ 1 := by
    have hunion : lam (⋃ h : Fin N, nwayPriceInterval B N h.1) =
        ∑ h : Fin N, lam (nwayPriceInterval B N h.1) :=
      (measure_iUnion (pairwise_disjoint_nwayPriceInterval hB2 hN2)
        (fun h ↦ measurableSet_nwayPriceInterval B N h.1)).trans (tsum_fintype _)
    have hfin : ∀ h ∈ (Finset.univ : Finset (Fin N)),
        lam (nwayPriceInterval B N h.1) ≠ ⊤ := fun _ _ ↦ measure_ne_top lam _
    rw [show ∑ h : Fin N, lam.real (nwayPriceInterval B N h.1) =
        (∑ h : Fin N, lam (nwayPriceInterval B N h.1)).toReal by
      simp_rw [measureReal_def]; exact (ENNReal.toReal_sum hfin).symm, ← hunion]
    exact (ENNReal.toReal_mono (by simp)
      ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one
  have hex_h : ∃ hStar : Fin N, lam.real (nwayPriceInterval B N hStar.1) ≤ 1 / (N : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt_sum : (∑ _h : Fin N, (1 / (N : ℝ))) <
        ∑ h : Fin N, lam.real (nwayPriceInterval B N h.1) := by
      refine Finset.sum_lt_sum (fun h _ ↦ (hnot h).le) ?_
      have h0 : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      exact ⟨⟨0, by omega⟩, h0, hnot ⟨0, by omega⟩⟩
    have hconst : ∑ _h : Fin N, (1 / (N : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hN_pos.ne'
    linarith
  obtain ⟨hStar, hhStar⟩ := hex_h
  refine ⟨hStar, ?_⟩
  let I : Set ℝ := nwayPriceInterval B N hStar.1
  let ψ : Measure ℝ := μ hStar
  have hψ_dist : IsNonnegDist ψ := (hprop hStar).1
  have hψ_int : Integrable id ψ := (hprop hStar).2.1.integrable_id
  have hψ_opt_pos : 0 < optPostedRevenue ψ := (hprop hStar).2.2
  have hI_sub : I ⊆ Ioi 0 := nwayPriceInterval_subset_Ioi hB2
  have hI_meas : MeasurableSet I := measurableSet_nwayPriceInterval B N hStar.1
  have hI_int : IntegrableOn (postedRevenue ψ) I lam :=
    (integrableOn_postedRevenue_Ioi hψ_dist hψ_int).mono_set hI_sub
  have hdiff_int : IntegrableOn (postedRevenue ψ) (Ioi 0 \ I) lam :=
    (integrableOn_postedRevenue_Ioi hψ_dist hψ_int).mono_set sdiff_subset
  have hsplit : randomizedPostedRevenue ψ lam =
      (∫ v in I, postedRevenue ψ v ∂lam) + ∫ v in Ioi 0 \ I, postedRevenue ψ v ∂lam := by
    rw [randomizedPostedRevenue_apply]
    have hEq : Ioi 0 = I ∪ (Ioi 0 \ I) := (union_sdiff_cancel hI_sub).symm
    conv_lhs => rw [hEq]
    exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff hI_meas)
      hI_int hdiff_int
  have h_in : ∫ v in I, postedRevenue ψ v ∂lam ≤ lam.real I * optPostedRevenue ψ := by
    have hmono : ∫ v in I, postedRevenue ψ v ∂lam ≤ ∫ _ in I, optPostedRevenue ψ ∂lam := by
      refine setIntegral_mono_on hI_int (integrableOn_const (hs := measure_ne_top lam _))
        hI_meas fun v hv ↦
          hψ_dist.postedRevenue_le_optPostedRevenue hψ_int (mem_Ioi.mp (hI_sub hv))
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
  have h_out : ∫ v in Ioi 0 \ I, postedRevenue ψ v ∂lam ≤ C * (B : ℝ) ^ (N - 2) := by
    have hmono : ∫ v in Ioi 0 \ I, postedRevenue ψ v ∂lam ≤
        ∫ _ in Ioi 0 \ I, C * (B : ℝ) ^ (N - 2) ∂lam := by
      refine setIntegral_mono_on hdiff_int (integrableOn_const (hs := measure_ne_top lam _))
        (measurableSet_Ioi.diff hI_meas) fun v hv ↦
          (nway_revenue_localization hB2 hN2 hStar.2).2 v hv.2
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hmeas_le : lam.real (Ioi 0 \ I) ≤ 1 :=
      (measureReal_mono (μ := lam) (subset_univ (Ioi 0 \ I))).trans_eq probReal_univ
    have hCB_nn : 0 ≤ C * (B : ℝ) ^ (N - 2) := mul_nonneg hC_pos.le (pow_nonneg hB_pos.le _)
    exact hmono.trans (mul_le_of_le_one_left hCB_nn hmeas_le)
  have hrev_bound : randomizedPostedRevenue ψ lam ≤
      lam.real I * optPostedRevenue ψ + C * (B : ℝ) ^ (N - 2) := by linarith
  have hopt_low : (B : ℝ) ^ (N - 1) / 4 ≤ optPostedRevenue ψ :=
    (nway_revenue_localization hB2 hN2 hStar.2).1
  have hlow_pos : (0 : ℝ) < (B : ℝ) ^ (N - 1) / 4 := by positivity
  have hdiv1 : randomizedPostedRevenue ψ lam / optPostedRevenue ψ ≤
      lam.real I + C * (B : ℝ) ^ (N - 2) / optPostedRevenue ψ := by
    have h1 := div_le_div_of_nonneg_right hrev_bound hψ_opt_pos.le
    refine h1.trans_eq ?_
    have _ := hψ_opt_pos.ne'; field_simp
  have hdiv2 : C * (B : ℝ) ^ (N - 2) / optPostedRevenue ψ ≤ 4 * C / (B : ℝ) := by
    have h1 : C * (B : ℝ) ^ (N - 2) / optPostedRevenue ψ ≤
        C * (B : ℝ) ^ (N - 2) / ((B : ℝ) ^ (N - 1) / 4) :=
      div_le_div_of_nonneg_left (mul_nonneg hC_pos.le (pow_nonneg hB_pos.le _)) hlow_pos hopt_low
    refine h1.trans_eq ?_
    have hpow_eq : (B : ℝ) ^ (N - 1) = (B : ℝ) ^ (N - 2) * (B : ℝ) := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ]
    rw [hpow_eq]
    have _ := hB_pos.ne'; have _ := pow_ne_zero (N - 2) hB_pos.ne'; field_simp
  linarith

/-- Non-vacuity witness: there exists a genuinely randomized pricing rule that is not a Dirac mass
at any single deterministic price `c`. -/
theorem exists_nontrivial_isRandomizedPriceRule :
    ∃ lam : Measure ℝ, IsRandomizedPriceRule lam ∧ ∀ c : ℝ, lam ≠ Measure.dirac c := by
  let lam : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have hprob : IsProbabilityMeasure lam := by
    refine ⟨?_⟩
    simp only [lam, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    simpa only [one_div] using ENNReal.inv_two_add_inv_two
  have hIic : lam (Set.Iic 0) = 0 := by
    simp only [lam, add_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    norm_num
  refine ⟨lam, isRandomizedPriceRule_iff.mpr ⟨hprob, hIic⟩, fun c hc ↦ ?_⟩
  have h1 : lam {1} = (1 / 2 : ℝ≥0∞) := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
      Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (1 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (2 : ℝ) ∉ ({1} : Set ℝ))]
    norm_num
  have h2 : lam {2} = (1 / 2 : ℝ≥0∞) := by
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (2 : ℝ)),
      Measure.dirac_apply' _ (measurableSet_singleton (2 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({2} : Set ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (2 : ℝ))]
    norm_num
  have hhalf0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  rcases eq_or_ne c 1 with rfl | hc1
  · have hdir : (Measure.dirac (1 : ℝ)) {2} = 0 := by simp
    rw [hc, hdir] at h2
    exact hhalf0 h2.symm
  · have hdir : (Measure.dirac c) {1} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 1),
        Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hc1)]
    rw [hc, hdir] at h1
    exact hhalf0 h1.symm

end Papers.arxiv_2609_31090
