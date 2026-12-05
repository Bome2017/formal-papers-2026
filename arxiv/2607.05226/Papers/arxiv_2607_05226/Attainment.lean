module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05226.Defs

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Attainment, Cantelli Rigidity, and Minimum-Kurtosis Uniqueness

Formalization of the measure-theoretic foundations, attainment lemma, Cantelli rigidity lemma,
and the minimum-kurtosis equality case (`κ = 1`) from
*The Exact Worst-Case Tail Probability under Bounded Kurtosis* (`arXiv:2607.05226`), inside
`Papers.arxiv_2607_05226`:

1. **Moment ordering**: pointwise domination `|x| ^ k ≤ 1 + x ^ 4` (`k ≤ 4`) and integrability
   of `x ↦ |x| ^ k` under every measure in `boundedKurtosisClass κ`.
2. **Attainment**: for every `t : ℝ` and `1 ≤ κ`, the supremum `tailSupOne t κ` is attained by
   some `μ ∈ boundedKurtosisClass κ`, proved via tightness, Prokhorov's subsequential weak-limit
   theorem (`TauCeti.finite_measure_subseq_limit`), uniform integrability under the
   second-moment bound (`TauCeti.tendsto_lintegral_of_sq_bound`), monotone truncation of the
   fourth moment (`lintegral_iSup`), and the closed-set portmanteau upper bound.
3. **Cantelli rigidity**: for `0 < t`, any centered unit-variance `L²` (or `L⁴`) probability
   measure with `(μ : Measure ℝ).real (Set.Ici t) = 1 / (1 + t ^ 2)` equals
   `(cantelliExtremalMeasure 1 t).toProbabilityMeasure` (and has fourth moment
   `cantelliKurtosis t`).
4. **Minimum kurtosis uniqueness**: every law in `boundedKurtosisClass 1` equals
   `symmRademacherProb`, so `boundedKurtosisClass 1 = {symmRademacherProb}`.

## Main declarations

- `Papers.arxiv_2607_05226.abs_pow_le_one_add_pow_four`,
  `integrable_abs_pow_le_four_of_mem_boundedKurtosisClass`: moment ordering for `k ≤ 4`.
- `Papers.arxiv_2607_05226.exists_mem_boundedKurtosisClass_tailSupOne_eq`:
  attainment of `tailSupOne t κ` on `boundedKurtosisClass κ` for all `t : ℝ` and `1 ≤ κ`.
- `Papers.arxiv_2607_05226.eq_cantelliExtremalMeasure_of_memLp_two_of_measureReal_Ici_eq`,
  `eq_cantelliExtremalMeasure_and_fourthMoment_of_measureReal_Ici_eq`:
  rigidity of Cantelli's upper-tail bound.
- `Papers.arxiv_2607_05226.eq_symmRademacherProb_of_mem_boundedKurtosisClass_one`,
  `boundedKurtosisClass_one_eq_singleton`: uniqueness of the symmetric Rademacher law at `κ = 1`.

## Source correspondence

- `sections/9j_register.tex`: `\label{fact:momord}` (lines 68–75),
  `\label{fact:jensen}` (lines 81–90).
- `sections/2_prelim.tex`: `\label{sec:prelim}` (lines 15–18).
- `sections/9_appendix.tex`: `\label{lem:attain}` (lines 43–58),
  `\label{lem:rigidity}` (lines 60–73).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05226

/-! ### Moment ordering -/

section MomentOrdering

/-- Pointwise moment-ordering domination: `|x| ^ k ≤ 1 + x ^ 4` for all `x : ℝ` and `k ≤ 4`. -/
theorem abs_pow_le_one_add_pow_four (x : ℝ) {k : ℕ} (hk : k ≤ 4) : |x| ^ k ≤ 1 + x ^ 4 := by
  by_cases hx : |x| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ |x| := (not_le.mp hx).le
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    exact (pow_le_pow_right₀ h1 hk).trans (h4 ▸ le_add_of_nonneg_left zero_le_one)

/-- Every law in `boundedKurtosisClass κ` has finite absolute `k`-th moment (`x ↦ |x| ^ k` is
integrable) for every `k ≤ 4`. -/
theorem integrable_abs_pow_le_four_of_mem_boundedKurtosisClass {κ : ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass κ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ |x| ^ k) (μ : Measure ℝ) := by
  have hLp : MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) := (mem_boundedKurtosisClass_iff.mp hμ).1
  have h4 : Integrable (fun x : ℝ ↦ 1 + x ^ 4) (μ : Measure ℝ) :=
    (integrable_const 1).add (integrable_pow_four_of_memLp_four hLp)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ k) (μ : Measure ℝ) :=
    (continuous_abs.pow k).aestronglyMeasurable
  exact h4.mono' hmeas (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact abs_pow_le_one_add_pow_four x hk)

end MomentOrdering

/-! ### Attainment -/

section Attainment

private lemma isTightMeasureSet_of_integral_sq_le_one {σ : ℕ → ProbabilityMeasure ℝ}
    (hLp : ∀ n, MemLp (id : ℝ → ℝ) 2 (σ n : Measure ℝ))
    (h2 : ∀ n, ∫ x, x ^ 2 ∂(σ n : Measure ℝ) ≤ 1) :
    IsTightMeasureSet (Set.range fun n ↦ (σ n : Measure ℝ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | htop
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro - ⟨n, rfl⟩
    exact le_top
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
    let M : ℝ := (N : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨Set.Icc (-M) M, isCompact_Icc, ?_⟩
    rintro - ⟨n, rfl⟩
    let ν : Measure ℝ := (σ n : Measure ℝ)
    have hE_m : MeasurableSet (Set.Icc (-M) M)ᶜ := isClosed_Icc.measurableSet.compl
    have hpt : ∀ x : ℝ, (Set.Icc (-M) M)ᶜ.indicator (fun _ ↦ M ^ 2) x ≤ x ^ 2 := by
      intro x
      by_cases hx : x ∈ (Set.Icc (-M) M)ᶜ
      · rw [Set.indicator_of_mem hx]
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx <;> nlinarith
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg x
    have hint : M ^ 2 * ν.real (Set.Icc (-M) M)ᶜ ≤ 1 := by
      have hm := integral_mono ((integrable_const (M ^ 2)).indicator hE_m)
        ((hLp n).integrable_sq) hpt
      rw [integral_indicator_const _ hE_m, smul_eq_mul, mul_comm] at hm
      exact hm.trans (h2 n)
    have hreal : ν.real (Set.Icc (-M) M)ᶜ ≤ 1 / M := by
      have hdiv : ν.real (Set.Icc (-M) M)ᶜ ≤ 1 / M ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hM_pos)).mpr (by simpa [mul_comm] using hint)
      have hM_le_sq : M ≤ M ^ 2 := by
        have hM1 : 1 ≤ M := by simp [M]
        nlinarith
      exact hdiv.trans (one_div_le_one_div_of_le hM_pos hM_le_sq)
    calc
      ν (Set.Icc (-M) M)ᶜ = ENNReal.ofReal (ν.real (Set.Icc (-M) M)ᶜ) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      _ ≤ ENNReal.ofReal (1 / M) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hN.le
      _ = ε := ENNReal.ofReal_toReal htop

private lemma lintegral_nnreal_eq_ofReal_integral {ρ : Measure ℝ} (g : ℝ → ℝ≥0)
    (hg : Integrable (fun x ↦ (g x : ℝ)) ρ) :
    ∫⁻ x, (g x : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ x, (g x : ℝ) ∂ρ) := by
  have h := ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun x ↦ (g x).coe_nonneg)
  simpa only [ENNReal.ofReal_coe_nnreal] using h.symm

private lemma tendsto_sq_and_id_of_tendsto {νs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hνs : Tendsto νs atTop (𝓝 μ)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hmem : ∀ k, νs k ∈ boundedKurtosisClass κ) :
    MemLp (id : ℝ → ℝ) 2 (μ : Measure ℝ) ∧
      ∫ x, x ∂(μ : Measure ℝ) = 0 ∧ ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 := by
  have hνs_fin : Tendsto (fun k ↦ (νs k).toFiniteMeasure) atTop (𝓝 μ.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hνs
  let g₂ : ℝ → ℝ≥0 := fun x ↦ ⟨x ^ 2, sq_nonneg x⟩
  have hg₂ : Continuous g₂ := (continuous_pow 2).subtype_mk _
  have hg₂_sq (x : ℝ) : (g₂ x : ℝ≥0∞) ^ 2 = ENNReal.ofReal (x ^ 4) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    change (x ^ 2) ^ 2 = x ^ 4
    ring
  have hg₂_lim : Tendsto (fun k ↦ ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(νs k : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, (g₂ x : ℝ≥0∞) ∂(μ : Measure ℝ))) := by
    refine TauCeti.tendsto_lintegral_of_sq_bound hg₂ hνs_fin (C := κ.toNNReal)
      (Eventually.of_forall fun k ↦ ?_)
    have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (νs k : Measure ℝ) :=
      integrable_pow_four_of_memLp_four (mem_boundedKurtosisClass_iff.mp (hmem k)).1
    have h4_le : ∫ x, x ^ 4 ∂(νs k : Measure ℝ) ≤ κ :=
      (mem_boundedKurtosisClass_iff.mp (hmem k)).2.2.2
    simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hg₂_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal h4_int (Eventually.of_forall fun x ↦ by positivity)]
    calc
      ENNReal.ofReal (∫ x, x ^ 4 ∂(νs k : Measure ℝ)) ≤ ENNReal.ofReal κ :=
        ENNReal.ofReal_le_ofReal h4_le
      _ = (κ.toNNReal : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal κ (by linarith)]
  have hg₂_k (k : ℕ) : ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(νs k : Measure ℝ) = 1 := by
    have h2_int : Integrable (fun x : ℝ ↦ (g₂ x : ℝ)) (νs k : Measure ℝ) :=
      integrable_sq_of_memLp_four (mem_boundedKurtosisClass_iff.mp (hmem k)).1
    rw [lintegral_nnreal_eq_ofReal_integral g₂ h2_int]
    change ENNReal.ofReal (∫ x, x ^ 2 ∂(νs k : Measure ℝ)) = 1
    rw [(mem_boundedKurtosisClass_iff.mp (hmem k)).2.2.1, ENNReal.ofReal_one]
  have hg₂_μ : ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(μ : Measure ℝ) = 1 :=
    tendsto_nhds_unique hg₂_lim (by simp [hg₂_k])
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    have heq : (fun x : ℝ ↦ ‖x ^ 2‖ₑ) = fun x : ℝ ↦ (g₂ x : ℝ≥0∞) := by
      ext x
      rw [Real.eNorm_of_nonneg (sq_nonneg x), ← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [HasFiniteIntegral, heq, hg₂_μ]
    exact ENNReal.one_lt_top
  have hLp2 : MemLp (id : ℝ → ℝ) 2 (μ : Measure ℝ) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq_int
  have h2_μ : ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1 := by
    have heq : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ : Measure ℝ) = 1 := by
      have hfun : (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) = fun x ↦ (g₂ x : ℝ≥0∞) := by
        ext x
        rw [← ENNReal.ofReal_coe_nnreal]
        rfl
      rwa [hfun]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg x)
      (continuous_pow 2).aestronglyMeasurable, heq]
    simp
  let gpos : ℝ → ℝ≥0 := fun x ↦ ⟨max x 0, le_max_right _ _⟩
  let gneg : ℝ → ℝ≥0 := fun x ↦ ⟨max (-x) 0, le_max_right _ _⟩
  have hgpos : Continuous gpos := (continuous_id.max continuous_const).subtype_mk _
  have hgneg : Continuous gneg := (continuous_neg.max continuous_const).subtype_mk _
  have hpos_lim : Tendsto (fun k ↦ ∫⁻ x, (gpos x : ℝ≥0∞) ∂(νs k : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, (gpos x : ℝ≥0∞) ∂(μ : Measure ℝ))) := by
    refine TauCeti.tendsto_lintegral_of_sq_bound hgpos hνs_fin (C := 1)
      (Eventually.of_forall fun k ↦ ?_)
    have hle : ∀ x : ℝ, (gpos x : ℝ≥0∞) ^ 2 ≤ (g₂ x : ℝ≥0∞) := fun x ↦ by
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      change (max x 0) ^ 2 ≤ x ^ 2
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx]
      · simp [max_eq_right hx, sq_nonneg x]
    calc
      ∫⁻ x, (gpos x : ℝ≥0∞) ^ 2 ∂(νs k : Measure ℝ)
          ≤ ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(νs k : Measure ℝ) := lintegral_mono hle
      _ = 1 := hg₂_k k
  have hneg_lim : Tendsto (fun k ↦ ∫⁻ x, (gneg x : ℝ≥0∞) ∂(νs k : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, (gneg x : ℝ≥0∞) ∂(μ : Measure ℝ))) := by
    refine TauCeti.tendsto_lintegral_of_sq_bound hgneg hνs_fin (C := 1)
      (Eventually.of_forall fun k ↦ ?_)
    have hle : ∀ x : ℝ, (gneg x : ℝ≥0∞) ^ 2 ≤ (g₂ x : ℝ≥0∞) := fun x ↦ by
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      change (max (-x) 0) ^ 2 ≤ x ^ 2
      rcases le_total 0 x with hx | hx
      · simp [max_eq_right (neg_nonpos.mpr hx), sq_nonneg x]
      · simp [max_eq_left (neg_nonneg.mpr hx)]
    calc
      ∫⁻ x, (gneg x : ℝ≥0∞) ^ 2 ∂(νs k : Measure ℝ)
          ≤ ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(νs k : Measure ℝ) := lintegral_mono hle
      _ = 1 := hg₂_k k
  have hpos_int_μ : Integrable (fun x : ℝ ↦ (gpos x : ℝ)) (μ : Measure ℝ) :=
    (hLp2.integrable one_le_two).pos_part
  have hneg_int_μ : Integrable (fun x : ℝ ↦ (gneg x : ℝ)) (μ : Measure ℝ) :=
    (hLp2.integrable one_le_two).neg.pos_part
  have hpos_ne : ∫⁻ x, (gpos x : ℝ≥0∞) ∂(μ : Measure ℝ) ≠ ⊤ := by
    rw [lintegral_nnreal_eq_ofReal_integral gpos hpos_int_μ]
    exact ENNReal.ofReal_ne_top
  have hneg_ne : ∫⁻ x, (gneg x : ℝ≥0∞) ∂(μ : Measure ℝ) ≠ ⊤ := by
    rw [lintegral_nnreal_eq_ofReal_integral gneg hneg_int_μ]
    exact ENNReal.ofReal_ne_top
  have hpos_real := (ENNReal.continuousAt_toReal hpos_ne).tendsto.comp hpos_lim
  have hneg_real := (ENNReal.continuousAt_toReal hneg_ne).tendsto.comp hneg_lim
  have hdiff_id (x : ℝ) : (gpos x : ℝ) - (gneg x : ℝ) = x := by
    change max x 0 - max (-x) 0 = x
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]
  have hid_lim :
      Tendsto (fun k ↦ ∫ x, x ∂(νs k : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(μ : Measure ℝ))) := by
    have hsub := hpos_real.sub hneg_real
    have hlhs : (fun k ↦ (∫⁻ x, (gpos x : ℝ≥0∞) ∂(νs k : Measure ℝ)).toReal -
        (∫⁻ x, (gneg x : ℝ≥0∞) ∂(νs k : Measure ℝ)).toReal) =
        fun k ↦ ∫ x, x ∂(νs k : Measure ℝ) := by
      ext k
      have hk1 : Integrable (id : ℝ → ℝ) (νs k : Measure ℝ) :=
        integrable_of_memLp_four (mem_boundedKurtosisClass_iff.mp (hmem k)).1
      have hkp : Integrable (fun x : ℝ ↦ (gpos x : ℝ)) (νs k : Measure ℝ) := hk1.pos_part
      have hkn : Integrable (fun x : ℝ ↦ (gneg x : ℝ)) (νs k : Measure ℝ) := hk1.neg.pos_part
      rw [lintegral_nnreal_eq_ofReal_integral gpos hkp,
        lintegral_nnreal_eq_ofReal_integral gneg hkn,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (gpos x).coe_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (gneg x).coe_nonneg),
        ← integral_sub hkp hkn]
      simp_rw [hdiff_id]
    have hrhs : (∫⁻ x, (gpos x : ℝ≥0∞) ∂(μ : Measure ℝ)).toReal -
        (∫⁻ x, (gneg x : ℝ≥0∞) ∂(μ : Measure ℝ)).toReal =
        ∫ x, x ∂(μ : Measure ℝ) := by
      rw [lintegral_nnreal_eq_ofReal_integral gpos hpos_int_μ,
        lintegral_nnreal_eq_ofReal_integral gneg hneg_int_μ,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (gpos x).coe_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (gneg x).coe_nonneg),
        ← integral_sub hpos_int_μ hneg_int_μ]
      simp_rw [hdiff_id]
    simpa only [Function.comp_apply, hlhs, hrhs] using hsub
  have h1_μ : ∫ x, x ∂(μ : Measure ℝ) = 0 :=
    tendsto_nhds_unique hid_lim (by simp [fun k ↦ (mem_boundedKurtosisClass_iff.mp (hmem k)).2.1])
  exact ⟨hLp2, h1_μ, h2_μ⟩

private lemma memLp_four_and_integral_le_of_tendsto {νs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hνs : Tendsto νs atTop (𝓝 μ)) {κ : ℝ} (hκ : 1 ≤ κ)
    (hmem : ∀ k, νs k ∈ boundedKurtosisClass κ) :
    MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) ∧ ∫ x, x ^ 4 ∂(μ : Measure ℝ) ≤ κ := by
  let g₄ : ℝ → ℝ≥0 := fun x ↦ ⟨x ^ 4, by positivity⟩
  have hg₄ : Continuous g₄ := (continuous_pow 4).subtype_mk _
  let f : ℕ → BoundedContinuousFunction ℝ ℝ≥0 := fun M ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ min (g₄ x) (M : ℝ≥0), hg₄.min continuous_const⟩ (M : ℝ≥0) fun x y ↦ by
        rw [NNReal.dist_eq]
        exact abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast min_le_right _ _)
          (by positivity) (by exact_mod_cast min_le_right _ _)
  have hbound : ∀ M : ℕ, ∫⁻ x, (f M x : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal κ := by
    intro M
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hνs) (f M)
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (νs k : Measure ℝ) :=
      integrable_pow_four_of_memLp_four (mem_boundedKurtosisClass_iff.mp (hmem k)).1
    have h4_le : ∫ x, x ^ 4 ∂(νs k : Measure ℝ) ≤ κ :=
      (mem_boundedKurtosisClass_iff.mp (hmem k)).2.2.2
    have hle_g : ∀ x : ℝ, (f M x : ℝ≥0∞) ≤ ENNReal.ofReal (x ^ 4) := fun x ↦ by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast min_le_left (g₄ x) (M : ℝ≥0))
    calc
      ∫⁻ x, (f M x : ℝ≥0∞) ∂(νs k : Measure ℝ)
          ≤ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(νs k : Measure ℝ) := lintegral_mono hle_g
      _ = ENNReal.ofReal (∫ x, x ^ 4 ∂(νs k : Measure ℝ)) :=
          (ofReal_integral_eq_lintegral_ofReal h4_int
            (Eventually.of_forall fun x ↦ by positivity)).symm
      _ ≤ ENNReal.ofReal κ := ENNReal.ofReal_le_ofReal h4_le
  have hsup_eq : ∀ x : ℝ, (⨆ M : ℕ, (f M x : ℝ≥0∞)) = ENNReal.ofReal (x ^ 4) := fun x ↦ by
    apply le_antisymm
    · refine iSup_le fun M ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast min_le_left (g₄ x) (M : ℝ≥0))
    · obtain ⟨M, hM⟩ := exists_nat_ge (x ^ 4)
      have hM_nn : g₄ x ≤ (M : ℝ≥0) := by exact_mod_cast hM
      have heq : (f M x : ℝ≥0∞) = ENNReal.ofReal (x ^ 4) := by
        have hmin : f M x = g₄ x := min_eq_left hM_nn
        rw [hmin, ← ENNReal.ofReal_coe_nnreal]
        rfl
      exact heq ▸ le_iSup (fun N : ℕ ↦ (f N x : ℝ≥0∞)) M
  have hmeas : ∀ M : ℕ, Measurable (fun x : ℝ ↦ (f M x : ℝ≥0∞)) := fun M ↦
    (ENNReal.continuous_coe.comp (f M).continuous).measurable
  have hmono : Monotone (fun M : ℕ ↦ fun x : ℝ ↦ (f M x : ℝ≥0∞)) := fun M N hMN x ↦
    ENNReal.coe_le_coe.mpr (min_le_min_left _ (by exact_mod_cast hMN))
  have h_lint4 : ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal κ := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup hmeas hmono]
    exact iSup_le hbound
  have hLp4 : MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      aestronglyMeasurable_id]
    simp only [ENNReal.toReal_ofNat, id_eq]
    have heq_pow : (fun x : ℝ ↦ ‖x‖ₑ ^ (4 : ℝ)) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 4) := by
      ext x
      rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x),
        show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [heq_pow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt h_lint4 ENNReal.ofReal_lt_top).ne
  have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ) :=
    integrable_pow_four_of_memLp_four hLp4
  have h4_le : ∫ x, x ^ 4 ∂(μ : Measure ℝ) ≤ κ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity)
      (continuous_pow 4).aestronglyMeasurable]
    calc
      (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(μ : Measure ℝ)).toReal
          ≤ (ENNReal.ofReal κ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint4
      _ = κ := ENNReal.toReal_ofReal (by linarith)
  exact ⟨hLp4, h4_le⟩

/-- **Attainment of the worst-case upper tail**: for every `t : ℝ` and `1 ≤ κ`, the supremum
`tailSupOne t κ` is attained by some probability measure in `boundedKurtosisClass κ`. -/
theorem exists_mem_boundedKurtosisClass_tailSupOne_eq {t κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ μ ∈ boundedKurtosisClass κ, (μ : Measure ℝ).real (Set.Ici t) = tailSupOne t κ := by
  have hseq : ∀ n : ℕ, ∃ μ ∈ boundedKurtosisClass κ,
      tailSupOne t κ - 1 / ((n : ℝ) + 1) < (μ : Measure ℝ).real (Set.Ici t) := by
    intro n
    have hlt : tailSupOne t κ - 1 / ((n : ℝ) + 1) < tailSupOne t κ := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [tailSupOne_def] at hlt
    obtain ⟨p, ⟨μ, hμ, rfl⟩, hp_lt⟩ := exists_lt_of_lt_csSup (nonempty_tailSupOne t hκ) hlt
    exact ⟨μ, hμ, hp_lt⟩
  choose μs hμs_mem hμs_lt using hseq
  have hμs_tendsto :
      Tendsto (fun n ↦ (μs n : Measure ℝ).real (Set.Ici t)) atTop (𝓝 (tailSupOne t κ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hμs_lt n).le) (fun n ↦ measureReal_Ici_le_tailSupOne (hμs_mem n))
    simpa using (tendsto_const_nhds (x := tailSupOne t κ)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure ℝ)) :=
    isTightMeasureSet_of_integral_sq_le_one
      (fun n ↦ (mem_boundedKurtosisClass_iff.mp (hμs_mem n)).1.mono_exponent (by norm_num))
      (fun n ↦ (mem_boundedKurtosisClass_iff.mp (hμs_mem n)).2.2.1.le)
  obtain ⟨μ₀, φ, hμ₀_fin, hφ, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit (fun n ↦ (μs n : Measure ℝ)) 1
      (fun n ↦ by simp) hTight
  have hprob : IsProbabilityMeasure μ₀ := by
    have hconst := hweak (BoundedContinuousFunction.const ℝ (1 : ℝ))
    have hlhs : (fun k ↦ ∫ x, (BoundedContinuousFunction.const ℝ (1 : ℝ)) x
        ∂(μs (φ k) : Measure ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext k
      simp
    have hrhs : ∫ x, (BoundedContinuousFunction.const ℝ (1 : ℝ)) x ∂μ₀ = μ₀.real univ := by
      simp
    rw [hlhs, hrhs] at hconst
    have hreal : μ₀.real univ = 1 := tendsto_nhds_unique hconst tendsto_const_nhds
    exact isProbabilityMeasure_iff_real.mpr hreal
  let μ : ProbabilityMeasure ℝ := ⟨μ₀, hprob⟩
  let νs : ℕ → ProbabilityMeasure ℝ := fun k ↦ μs (φ k)
  have hνs_tendsto : Tendsto νs atTop (𝓝 μ) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  obtain ⟨_, h1_μ, h2_μ⟩ :=
    tendsto_sq_and_id_of_tendsto hνs_tendsto hκ (fun k ↦ hμs_mem (φ k))
  obtain ⟨hLp4, h4_μ⟩ :=
    memLp_four_and_integral_le_of_tendsto hνs_tendsto hκ (fun k ↦ hμs_mem (φ k))
  have hμ_mem : μ ∈ boundedKurtosisClass κ :=
    mem_boundedKurtosisClass_iff.mpr ⟨hLp4, h1_μ, h2_μ, h4_μ⟩
  refine ⟨μ, hμ_mem, le_antisymm (measureReal_Ici_le_tailSupOne hμ_mem) ?_⟩
  have hlim_sub : Tendsto (fun k ↦ (νs k : Measure ℝ) (Set.Ici t)) atTop
      (𝓝 (ENNReal.ofReal (tailSupOne t κ))) := by
    have hsub := hμs_tendsto.comp hφ.tendsto_atTop
    have hof := (ENNReal.continuous_ofReal.tendsto _).comp hsub
    refine hof.congr fun k ↦ ?_
    simp [νs, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlimsup :
      atTop.limsup (fun k ↦ (νs k : Measure ℝ) (Set.Ici t)) ≤ (μ : Measure ℝ) (Set.Ici t) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hνs_tendsto isClosed_Ici
  rw [hlim_sub.limsup_eq] at hlimsup
  calc
    tailSupOne t κ = (ENNReal.ofReal (tailSupOne t κ)).toReal :=
      (ENNReal.toReal_ofReal (tailSupOne_nonneg t κ)).symm
    _ ≤ (μ : Measure ℝ).real (Set.Ici t) := ENNReal.toReal_mono (measure_ne_top _ _) hlimsup

end Attainment

/-! ### Two-point identification helper, Cantelli rigidity, and minimum-kurtosis uniqueness -/

section RigidityAndJensen

private lemma eq_bernoulliMeasure_of_ae_mem_pair {ν : ProbabilityMeasure ℝ}
    {a b : ℝ} (hab : a ≠ b) (hae : ∀ᵐ x ∂(ν : Measure ℝ), x = a ∨ x = b)
    {p : unitInterval} (hp : (ν : Measure ℝ) {a} = (unitInterval.toNNReal p : ℝ≥0∞)) :
    (ν : Measure ℝ) = bernoulliMeasure a b p := by
  let S : Set ℝ := {a, b}
  have hSc : (ν : Measure ℝ) Sᶜ = 0 := by
    have h := ae_iff.mp hae
    convert h using 2
    ext x
    simp [S, not_or]
  have hS_eq : S = {a} ∪ {b} := by
    ext x
    simp [S, or_comm]
  have hS_meas : MeasurableSet S := (measurableSet_singleton b).insert a
  have hS_one : (ν : Measure ℝ) S = 1 := by
    simpa [hSc] using measure_compl hS_meas.compl (measure_ne_top (ν : Measure ℝ) Sᶜ)
  have hadd : (ν : Measure ℝ) {a} + (ν : Measure ℝ) {b} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b), ← hS_eq,
      hS_one]
  have hp_add : (unitInterval.toNNReal p : ℝ≥0∞) +
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    exact_mod_cast (by
      apply NNReal.eq
      simp)
  have hb : (ν : Measure ℝ) {b} = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    have hEq : (unitInterval.toNNReal p : ℝ≥0∞) + (ν : Measure ℝ) {b} =
        (unitInterval.toNNReal p : ℝ≥0∞) +
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
      rw [hp_add, ← hp, hadd]
    exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp hEq
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s hs ha_s hb_s
    have hsc : sᶜ ⊆ Sᶜ := fun x hx ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl) <;> contradiction
    have hsc0 : (ν : Measure ℝ) sᶜ = 0 := le_antisymm ((measure_mono hsc).trans hSc.le) bot_le
    simpa [hsc0] using measure_compl hs.compl (measure_ne_top (ν : Measure ℝ) sᶜ)
  · intro s _ ha_s hb_s
    have hsub : s ⊆ {a} ∪ Sᶜ := fun x hx ↦ by
      by_cases hxa : x = a
      · exact Or.inl hxa
      · right
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact hxa rfl
        · exact hb_s hx
    refine le_antisymm ?_ (by rw [← hp]; exact measure_mono (Set.singleton_subset_iff.mpr ha_s))
    calc
      (ν : Measure ℝ) s ≤ (ν : Measure ℝ) ({a} ∪ Sᶜ) := measure_mono hsub
      _ ≤ (ν : Measure ℝ) {a} + (ν : Measure ℝ) Sᶜ := measure_union_le _ _
      _ = (unitInterval.toNNReal p : ℝ≥0∞) := by rw [hp, hSc, add_zero]
  · intro s _ ha_s hb_s
    have hsub : s ⊆ {b} ∪ Sᶜ := fun x hx ↦ by
      by_cases hxb : x = b
      · exact Or.inl hxb
      · right
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ha_s hx
        · exact hxb rfl
    refine le_antisymm ?_ (by rw [← hb]; exact measure_mono (Set.singleton_subset_iff.mpr hb_s))
    calc
      (ν : Measure ℝ) s ≤ (ν : Measure ℝ) ({b} ∪ Sᶜ) := measure_mono hsub
      _ ≤ (ν : Measure ℝ) {b} + (ν : Measure ℝ) Sᶜ := measure_union_le _ _
      _ = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by rw [hb, hSc, add_zero]
  · intro s _ ha_s hb_s
    have hsub : s ⊆ Sᶜ := fun x hx ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ha_s hx
      · exact hb_s hx
    exact le_antisymm ((measure_mono hsub).trans hSc.le) bot_le

/-- **Cantelli rigidity ($L^2$ form)**: for `0 < t`, any Borel probability measure `μ` in `L^2`
with mean `0`, second moment `1`, and `(μ : Measure ℝ).real (Set.Ici t) = 1 / (1 + t ^ 2)`
equals `(cantelliExtremalMeasure 1 t).toProbabilityMeasure`. -/
theorem eq_cantelliExtremalMeasure_of_memLp_two_of_measureReal_Ici_eq {t : ℝ} (ht : 0 < t)
    {μ : ProbabilityMeasure ℝ} (hLp : MemLp (id : ℝ → ℝ) 2 (μ : Measure ℝ))
    (h1 : ∫ x, x ∂(μ : Measure ℝ) = 0) (h2 : ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1)
    (htail : (μ : Measure ℝ).real (Set.Ici t) = 1 / (1 + t ^ 2)) :
    μ = (cantelliExtremalMeasure 1 t).toProbabilityMeasure := by
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  let qC : ℝ → ℝ := fun x ↦ (t * x + 1) ^ 2 / (1 + t ^ 2) ^ 2
  have hqC_pt : ∀ x : ℝ, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x ≤ qC x := fun x ↦ by
    by_cases hx : x ∈ Set.Ici t
    · rw [Set.indicator_of_mem hx]
      have hle : 1 + t ^ 2 ≤ t * x + 1 := by nlinarith [Set.mem_Ici.mp hx]
      rw [one_le_div (sq_pos_of_pos hden)]
      exact pow_le_pow_left₀ hden.le hle 2
    · rw [Set.indicator_of_notMem hx]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hqC_eq : qC = fun x ↦ (t ^ 2 / (1 + t ^ 2) ^ 2) * x ^ 2 +
      (2 * t / (1 + t ^ 2) ^ 2) * x + (1 / (1 + t ^ 2) ^ 2) := by
    ext x
    dsimp [qC]
    ring
  have hint_x : Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) := hLp.integrable one_le_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) := hLp.integrable_sq
  have hterm2 : Integrable (fun x : ℝ ↦ (t ^ 2 / (1 + t ^ 2) ^ 2) * x ^ 2) (μ : Measure ℝ) :=
    hint_sq.const_mul _
  have hterm1 : Integrable (fun x : ℝ ↦ (2 * t / (1 + t ^ 2) ^ 2) * x) (μ : Measure ℝ) :=
    hint_x.const_mul _
  have hterm0 : Integrable (fun _ : ℝ ↦ (1 / (1 + t ^ 2) ^ 2)) (μ : Measure ℝ) :=
    integrable_const _
  have hqC_int : Integrable qC (μ : Measure ℝ) := by
    rw [hqC_eq]
    exact (hterm2.add hterm1).add hterm0
  have hind_int : Integrable ((Set.Ici t).indicator (fun _ ↦ (1 : ℝ))) (μ : Measure ℝ) :=
    (integrable_const 1).indicator measurableSet_Ici
  have hqC_integral : ∫ x, qC x ∂(μ : Measure ℝ) = 1 / (1 + t ^ 2) := by
    rw [hqC_eq,
      integral_add (f := fun x ↦ (t ^ 2 / (1 + t ^ 2) ^ 2) * x ^ 2 +
        (2 * t / (1 + t ^ 2) ^ 2) * x) (g := fun _ ↦ 1 / (1 + t ^ 2) ^ 2)
        (hterm2.add hterm1) hterm0,
      integral_add (f := fun x ↦ (t ^ 2 / (1 + t ^ 2) ^ 2) * x ^ 2)
        (g := fun x ↦ (2 * t / (1 + t ^ 2) ^ 2) * x) hterm2 hterm1,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      h1, h2]
    field_simp [hden.ne']
    ring
  have hind_integral : ∫ x, (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure ℝ) =
      1 / (1 + t ^ 2) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one, htail]
  have hdiff_zero :
      ∫ x, (qC x - (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x) ∂(μ : Measure ℝ) = 0 := by
    rw [integral_sub hqC_int hind_int, hqC_integral, hind_integral, sub_self]
  have hae_diff : ∀ᵐ x ∂(μ : Measure ℝ),
      qC x - (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hqC_pt x))
      (hqC_int.sub hind_int)).mp hdiff_zero
  have hae_pair : ∀ᵐ x ∂(μ : Measure ℝ), x = t ∨ x = -1 / t := by
    filter_upwards [hae_diff] with x hx
    have hqx : qC x = (Set.Ici t).indicator (fun _ ↦ (1 : ℝ)) x := sub_eq_zero.mp hx
    by_cases hxt : t ≤ x
    · rw [Set.indicator_of_mem hxt] at hqx
      have hsq : (t * x + 1) ^ 2 = (1 + t ^ 2) ^ 2 := by
        dsimp [qC] at hqx
        exact (div_eq_one_iff_eq (pow_ne_zero 2 hden.ne')).mp hqx
      have hpos : 0 ≤ t * x + 1 := by nlinarith
      have hlin : t * x + 1 = 1 + t ^ 2 := by nlinarith
      left
      exact mul_left_cancel₀ ht.ne' (by linarith)
    · rw [Set.indicator_of_notMem hxt] at hqx
      have hsq : (t * x + 1) ^ 2 = 0 := by
        dsimp [qC] at hqx
        exact (div_eq_zero_iff.mp hqx).resolve_right (pow_ne_zero 2 hden.ne')
      have hlin : t * x + 1 = 0 := sq_eq_zero_iff.mp hsq
      right
      field_simp [ht.ne']
      linarith
  have hne : t ≠ -1 / t := by
    have hneg : -1 / t < 0 := div_neg_of_neg_of_pos (by norm_num) ht
    linarith
  have hsingle_eq : (μ : Measure ℝ) {t} = (μ : Measure ℝ) (Set.Ici t) := by
    have hsub1 : ({t} : Set ℝ) ⊆ Set.Ici t := Set.singleton_subset_iff.mpr le_rfl
    have hsub2 : Set.Ici t \ {t} ⊆ ({t, -1 / t} : Set ℝ)ᶜ := by
      rintro x ⟨hxt, hxne⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hxne rfl
      · have hneg : -1 / t < t := by
          have : -1 / t < 0 := div_neg_of_neg_of_pos (by norm_num) ht
          linarith
        linarith [Set.mem_Ici.mp hxt]
    have hnull : (μ : Measure ℝ) ({t, -1 / t} : Set ℝ)ᶜ = 0 := by
      have h := ae_iff.mp hae_pair
      convert h using 2
      ext x
      simp [not_or]
    refine le_antisymm (measure_mono hsub1) ?_
    have hsplit : Set.Ici t ⊆ {t} ∪ (Set.Ici t \ {t}) := fun x hx ↦ by
      by_cases h : x = t
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    calc
      (μ : Measure ℝ) (Set.Ici t) ≤ (μ : Measure ℝ) ({t} ∪ (Set.Ici t \ {t})) :=
        measure_mono hsplit
      _ ≤ (μ : Measure ℝ) {t} + (μ : Measure ℝ) (Set.Ici t \ {t}) := measure_union_le _ _
      _ ≤ (μ : Measure ℝ) {t} + (μ : Measure ℝ) ({t, -1 / t} : Set ℝ)ᶜ :=
        add_le_add le_rfl (measure_mono hsub2)
      _ = (μ : Measure ℝ) {t} := by rw [hnull, add_zero]
  have hp : (μ : Measure ℝ) {t} = (unitInterval.toNNReal (cantelliExtremalWeight 1 t) : ℝ≥0∞) := by
    rw [hsingle_eq, ← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) (Set.Ici t)),
      ← measureReal_def, htail, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [unitInterval.coe_toNNReal, coe_cantelliExtremalWeight zero_le_one t]
  have hmeas_eq : (μ : Measure ℝ) = cantelliExtremalMeasure 1 t := by
    rw [cantelliExtremalMeasure_def]
    exact eq_bernoulliMeasure_of_ae_mem_pair hne hae_pair hp
  exact ProbabilityMeasure.toMeasure_injective hmeas_eq

/-- **Cantelli rigidity ($L^4$ and fourth-moment form)**: for `0 < t`, any Borel probability
measure `μ` in `L^4` with mean `0`, second moment `1`, and
`(μ : Measure ℝ).real (Set.Ici t) = 1 / (1 + t ^ 2)` equals
`(cantelliExtremalMeasure 1 t).toProbabilityMeasure` and has fourth moment `cantelliKurtosis t`. -/
theorem eq_cantelliExtremalMeasure_and_fourthMoment_of_measureReal_Ici_eq {t : ℝ} (ht : 0 < t)
    {μ : ProbabilityMeasure ℝ} (hLp : MemLp (id : ℝ → ℝ) 4 (μ : Measure ℝ))
    (h1 : ∫ x, x ∂(μ : Measure ℝ) = 0) (h2 : ∫ x, x ^ 2 ∂(μ : Measure ℝ) = 1)
    (htail : (μ : Measure ℝ).real (Set.Ici t) = 1 / (1 + t ^ 2)) :
    μ = (cantelliExtremalMeasure 1 t).toProbabilityMeasure ∧
      ∫ x, x ^ 4 ∂(μ : Measure ℝ) = cantelliKurtosis t := by
  have heq := eq_cantelliExtremalMeasure_of_memLp_two_of_measureReal_Ici_eq ht
    (hLp.mono_exponent (by norm_num)) h1 h2 htail
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (mem_boundedKurtosisEqClass_iff.mp
    (cantelliExtremalMeasure_mem_boundedKurtosisEqClass ht)).2.2.2

/-- **Minimum kurtosis uniqueness**: every probability measure in `boundedKurtosisClass 1` equals
`symmRademacherProb`. -/
theorem eq_symmRademacherProb_of_mem_boundedKurtosisClass_one {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ boundedKurtosisClass 1) : μ = symmRademacherProb := by
  rcases mem_boundedKurtosisClass_iff.mp hμ with ⟨hLp, h1, h2, h4_le⟩
  have h4_eq : ∫ x, x ^ 4 ∂(μ : Measure ℝ) = 1 :=
    le_antisymm h4_le (one_le_fourthMoment_of_mem_boundedKurtosisClass hμ)
  have hX2 : MemLp (fun x : ℝ ↦ x ^ 2) 2 (μ : Measure ℝ) := by
    refine (memLp_two_iff_integrable_sq (continuous_pow 2).aestronglyMeasurable).mpr ?_
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4) (μ : Measure ℝ) :=
      integrable_pow_four_of_memLp_four hLp
    simpa only [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 by ext x; ring] using h4
  have hsq_var : Var[fun x : ℝ ↦ x ^ 2; (μ : Measure ℝ)] = 0 := by
    rw [variance_eq_sub hX2]
    change (∫ x, (x ^ 2) ^ 2 ∂(μ : Measure ℝ)) - (∫ x, x ^ 2 ∂(μ : Measure ℝ)) ^ 2 = 0
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 by ext x; ring, h4_eq, h2]
    norm_num
  have hae_sq : ∀ᵐ x ∂(μ : Measure ℝ), x ^ 2 = 1 := by
    simpa [h2] using ae_eq_integral_of_variance_eq_zero hX2 hsq_var
  have hae_pair : ∀ᵐ x ∂(μ : Measure ℝ), x = 1 ∨ x = -1 := by
    filter_upwards [hae_sq] with x hx
    exact sq_eq_one_iff.mp hx
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have hind_ae : (id : ℝ → ℝ) =ᵐ[(μ : Measure ℝ)]
      fun x ↦ ({1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x +
        ({-1} : Set ℝ).indicator (fun _ ↦ (-1 : ℝ)) x := by
    filter_upwards [hae_pair] with x hx
    rcases hx with rfl | rfl <;> simp [hne, hne.symm]
  have hint_pos : Integrable (({1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))) (μ : Measure ℝ) :=
    (integrable_const 1).indicator (measurableSet_singleton 1)
  have hint_neg : Integrable (({-1} : Set ℝ).indicator (fun _ ↦ (-1 : ℝ))) (μ : Measure ℝ) :=
    (integrable_const (-1)).indicator (measurableSet_singleton (-1))
  have hm_eq : (μ : Measure ℝ).real {1} = (μ : Measure ℝ).real {-1} := by
    have h0 : ∫ x, x ∂(μ : Measure ℝ) = (μ : Measure ℝ).real {1} - (μ : Measure ℝ).real {-1} := by
      rw [show (fun x : ℝ ↦ x) = (id : ℝ → ℝ) from rfl, integral_congr_ae hind_ae,
        integral_add hint_pos hint_neg,
        integral_indicator (measurableSet_singleton 1),
        integral_indicator (measurableSet_singleton (-1)),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      ring
    linarith [h1, h0]
  have hm_sum : (μ : Measure ℝ).real {1} + (μ : Measure ℝ).real {-1} = 1 := by
    have hSc : (μ : Measure ℝ) ({1, -1} : Set ℝ)ᶜ = 0 := by
      have h := ae_iff.mp hae_pair
      convert h using 2
      ext x
      simp [not_or]
    have hS_one : (μ : Measure ℝ).real {1, -1} = 1 := by
      have hmeas : MeasurableSet ({1, -1} : Set ℝ) := (measurableSet_singleton (-1)).insert 1
      rw [← compl_compl ({1, -1} : Set ℝ), probReal_compl_eq_one_sub hmeas.compl,
        measureReal_def, hSc, ENNReal.toReal_zero, sub_zero]
    have hunion : ({1, -1} : Set ℝ) = {1} ∪ {-1} := by
      ext x
      simp [or_comm]
    rw [hunion, measureReal_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton (-1))]
      at hS_one
    exact hS_one
  have hp_real : (μ : Measure ℝ).real {1} = 1 / 2 := by linarith
  have hp : (μ : Measure ℝ) {1} =
      (unitInterval.toNNReal (cantelliExtremalWeight 1 1) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) {1}), ← measureReal_def, hp_real,
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [unitInterval.coe_toNNReal, coe_cantelliExtremalWeight zero_le_one 1]
    norm_num
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_symmRademacherProb, cantelliExtremalMeasure_def, div_one]
  exact eq_bernoulliMeasure_of_ae_mem_pair hne hae_pair hp

/-- **Minimum kurtosis class characterization**:
`boundedKurtosisClass 1 = {symmRademacherProb}`. -/
theorem boundedKurtosisClass_one_eq_singleton :
    boundedKurtosisClass 1 = {symmRademacherProb} :=
  Set.Subset.antisymm (fun _ hμ ↦ eq_symmRademacherProb_of_mem_boundedKurtosisClass_one hμ)
    (Set.singleton_subset_iff.mpr (symmRademacherProb_mem_boundedKurtosisClass le_rfl))

end RigidityAndJensen

end Papers.arxiv_2607_05226
