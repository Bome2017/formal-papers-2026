module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitris Bertsimas, Danique de Moor, Dick den Hertog, Federica Donnini, "Decision-Weighted Limit
Theorems: Less Conservative Robust Optimization", arXiv:2611.21944 (v2),
https://arxiv.org/abs/2611.21944v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2611_21944/README.md. -/

public import Papers.arxiv_2611_21944.WeightedCLT

import Mathlib.Topology.UniformSpace.Compact
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Weighted CLT and Finite-Sample Violation Guarantee

This module completes the formalization of Section 2 of Bertsimas,
de Moor, den Hertog, and Donnini, *Decision-Weighted Limit Theorems: Less Conservative Robust
Optimization* (`arXiv:2611.21944v2`), proving asymptotic chance-constraint coverage, the uniform
weighted central limit theorem, and the finite-sample violation bound.

## Main declarations

* `Papers.arxiv_2611_21944.chanceConstraint_eventually_of_weightedCLT`: asymptotic
  chance-constraint coverage from convergence in distribution to `N(0, 1)`.
* `Papers.arxiv_2611_21944.tendsto_uniformNormalApproxError`: uniform weighted CLT (`ψ(r) → 0`
  as `r → 0⁺`) under uniform integrability of squared standardized coefficients.
* `Papers.arxiv_2611_21944.chanceConstraint_violation_le`: finite-sample violation bound in
  terms of `ψ`.
* `Papers.arxiv_2611_21944.uniformNormalApproxError_rademacher_witness`: intended-domain
  non-Gaussian Rademacher product instantiation of the uniform weighted CLT and violation bound.

## Source correspondence

Corresponds to `sn-article-12pages.tex` (`arXiv:2611.21944v2`,
Section 2, lines 267–368):
* Asymptotic coverage (`\eqref{eq:asymptotic deterministic constraint equiv}`):
  `chanceConstraint_eventually_of_weightedCLT`.
* Proposition (`\label{prop:uniform-clt}`, `\eqref{eq:lyapunov}`):
  `tendsto_uniformNormalApproxError`.
* Corollary: `chanceConstraint_violation_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2611_21944

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Pólya Uniform Convergence and Asymptotic Coverage -/

section WeightedCLT

private lemma tendsto_sSup_abs_cdf_gaussianReal_sub
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (k : ℕ) → Ω k → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ k, AEMeasurable (X k) (P k))
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hconv : TendstoInDistribution X atTop Z P P') :
    Tendsto (fun k ↦ sSup (Set.range fun t : ℝ ↦
      |(P k).real {ω | X k ω ≤ t} - cdf (gaussianReal 0 1) t|)) atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ cdf ((P k).map (X k)) t
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hrew : ∀ k t, (P k).real {ω | X k ω ≤ t} = F k t := fun k t ↦
    (Measure.cdf_map (P k) (X k) (hX k) t).symm
  simp_rw [hrew]
  have hns_gauss : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hns_Z : NullSingletonClass (P'.map Z) := hZ.map_eq ▸ hns_gauss
  have hΦ_cont : Continuous Φ := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hpt : ∀ x : ℝ, Tendsto (fun k ↦ F k x) atTop (𝓝 (Φ x)) := fun x ↦ by
    simpa only [hZ.map_eq] using hconv.tendsto_cdf x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp
    ((tendsto_order.mp (tendsto_cdf_atBot (μ := gaussianReal 0 1))).2 (ε / 3) (by positivity))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_cdf_atTop (μ := gaussianReal 0 1))).1 (1 - ε / 3) (by linarith))
  let a : ℝ := min a₀ b₀ - 1
  let b : ℝ := max a₀ b₀ + 1
  have hab : a < b := by linarith [min_le_left a₀ b₀, le_max_left a₀ b₀]
  have ha_lt : Φ a < ε / 3 := ha₀ a (by linarith [min_le_left a₀ b₀])
  have hb_gt : 1 - ε / 3 < Φ b := hb₀ b (by linarith [le_max_right a₀ b₀])
  have huc : UniformContinuousOn Φ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 3) (by positivity)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / δ)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM₀_lt : (b - a) / δ < M := hM₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self M₀))
  have hstep_pos : 0 < (b - a) / M := div_pos (sub_pos.mpr hab) hM_pos
  have hstep_lt : (b - a) / M < δ :=
    (div_lt_iff₀ hM_pos).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hM₀_lt])
  let g : Fin (M + 1) → ℝ := fun i ↦ a + (i : ℝ) * ((b - a) / M)
  have hg0 : g 0 = a := by simp [g]
  have hgM : g ⟨M, Nat.lt_succ_self M⟩ = b := by
    simp only [g]
    rw [mul_div_cancel₀ _ hM_pos.ne', add_sub_cancel]
  have hg_mem : ∀ i : Fin (M + 1), g i ∈ Icc a b := fun i ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [g]
      linarith [mul_nonneg (Nat.cast_nonneg i.1) hstep_pos.le]
    · have hi_le : (i : ℝ) ≤ M := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
      have hmul : (i : ℝ) * ((b - a) / M) ≤ M * ((b - a) / M) :=
        mul_le_mul_of_nonneg_right hi_le hstep_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
      dsimp only [g]
      linarith
  have hev : ∀ᶠ k in atTop, ∀ i : Fin (M + 1), |F k (g i) - Φ (g i)| < ε / 3 := by
    rw [eventually_all]
    intro i
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (hpt (g i)) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hkN ↦ ?_⟩
  have hk := hN k hkN
  have hbound : ∀ t : ℝ, |F k t - Φ t| ≤ 2 * ε / 3 := fun t ↦ by
    by_cases hta : t ≤ a
    · have hF0 : 0 ≤ F k t := cdf_nonneg _ t
      have hFa : F k t ≤ F k a := monotone_cdf _ hta
      have hΦ0 : 0 ≤ Φ t := cdf_nonneg _ t
      have hΦa : Φ t ≤ Φ a := monotone_cdf _ hta
      have hFa_lt : F k a < 2 * ε / 3 := by
        have hk0 := hk 0
        rw [hg0] at hk0
        linarith [(abs_sub_lt_iff.mp hk0).1]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · by_cases hbt : b ≤ t
      · have hFb : F k b ≤ F k t := monotone_cdf _ hbt
        have hF1 : F k t ≤ 1 := cdf_le_one _ t
        have hΦb : Φ b ≤ Φ t := monotone_cdf _ hbt
        have hΦ1 : Φ t ≤ 1 := cdf_le_one _ t
        have hFb_gt : 1 - 2 * ε / 3 < F k b := by
          have hkM := hk ⟨M, Nat.lt_succ_self M⟩
          rw [hgM] at hkM
          linarith [(abs_sub_lt_iff.mp hkM).2]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      · have hat : a < t := lt_of_not_ge hta
        have htb : t < b := lt_of_not_ge hbt
        let u : ℝ := (t - a) * M / (b - a)
        have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (sub_pos.mpr hat).le hM_pos.le)
          (sub_pos.mpr hab).le
        have hu_lt : u < M := by
          dsimp only [u]
          rw [div_lt_iff₀ (sub_pos.mpr hab)]
          nlinarith [hM_pos]
        let i : ℕ := ⌊u⌋₊
        have hi_le_u : (i : ℝ) ≤ u := Nat.floor_le hu_nn
        have hu_lt_i1 : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
        have hi_lt : i < M := Nat.cast_lt.mp (hi_le_u.trans_lt hu_lt)
        let i₀ : Fin (M + 1) := ⟨i, Nat.lt_succ_of_lt hi_lt⟩
        let i₁ : Fin (M + 1) := ⟨i + 1, Nat.succ_lt_succ hi_lt⟩
        have hgi₀_le : g i₀ ≤ t := by
          have h1 : (i : ℝ) * ((b - a) / M) ≤ u * ((b - a) / M) :=
            mul_le_mul_of_nonneg_right hi_le_u hstep_pos.le
          have h2 : u * ((b - a) / M) = t - a := by
            dsimp only [u]; field_simp [(sub_pos.mpr hab).ne', hM_pos.ne']
          dsimp only [g, i₀]; linarith
        have ht_le_gi₁ : t ≤ g i₁ := by
          have h1 : u * ((b - a) / M) < ((i : ℝ) + 1) * ((b - a) / M) :=
            mul_lt_mul_of_pos_right hu_lt_i1 hstep_pos
          have h2 : u * ((b - a) / M) = t - a := by
            dsimp only [u]; field_simp [(sub_pos.mpr hab).ne', hM_pos.ne']
          have h3 : g i₁ = a + ((i : ℝ) + 1) * ((b - a) / M) := by
            dsimp only [g, i₁]; push_cast; rfl
          linarith
        have hdist_g : dist (g i₁) (g i₀) < δ := by
          have hdiff : g i₁ - g i₀ = (b - a) / M := by
            dsimp only [g, i₀, i₁]; push_cast; ring
          rw [Real.dist_eq, hdiff, abs_of_pos hstep_pos]
          exact hstep_lt
        have hΦ_diff : Φ (g i₁) - Φ (g i₀) < ε / 3 := by
          have hball := hδ (g i₁) (hg_mem i₁) (g i₀) (hg_mem i₀) hdist_g
          rwa [Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (monotone_cdf _ (hgi₀_le.trans ht_le_gi₁)))] at hball
        have hF_le : F k t ≤ F k (g i₁) := monotone_cdf _ ht_le_gi₁
        have hF_ge : F k (g i₀) ≤ F k t := monotone_cdf _ hgi₀_le
        have hΦ_le : Φ t ≤ Φ (g i₁) := monotone_cdf _ ht_le_gi₁
        have hΦ_ge : Φ (g i₀) ≤ Φ t := monotone_cdf _ hgi₀_le
        have hk0 := abs_sub_lt_iff.mp (hk i₀)
        have hk1 := abs_sub_lt_iff.mp (hk i₁)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsup_nn : 0 ≤ sSup (Set.range fun t : ℝ ↦ |F k t - Φ t|) :=
    Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; exact abs_nonneg _)
  have hsup_le : sSup (Set.range fun t : ℝ ↦ |F k t - Φ t|) ≤ 2 * ε / 3 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hbound t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

/-- **Asymptotic chance-constraint coverage**: if the standardized weighted sums converge in
distribution to `N(0, 1)` and each decision `x k` satisfies the deterministic second-order cone
constraint `μ_kᵀ x_k + z_{1 - ε} ‖D_k x_k‖₂ ≤ b_k`, then for every `δ > 0`, eventually
`P_k(a_kᵀ x_k ≤ b_k) ≥ 1 - ε - δ`, and
`liminf_{k → ∞} P_k(a_kᵀ x_k ≤ b_k) ≥ 1 - ε`. -/
theorem chanceConstraint_eventually_of_weightedCLT {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ → ℕ} {a : (k : ℕ) → Fin (n k) → Ω k → ℝ}
    {μ σ x : (k : ℕ) → Fin (n k) → ℝ} {b : ℕ → ℝ} {Z : Ω' → ℝ} {ε : ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hx : ∀ k, x k ≠ 0) (hε : ε ∈ Set.Ioo 0 (1 / 2))
    (hconv : TendstoInDistribution
      (fun k ω ↦ (∑ j, x k j * (a k j ω - μ k j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖)
      atTop Z P P')
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hb : ∀ k, ∑ j, μ k j * x k j + (gaussianReal 0 1).quantile (1 - ε) *
      ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖ ≤ b k) :
    (∀ δ > 0, ∀ᶠ k in atTop,
        1 - ε - δ ≤ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k}) ∧
      1 - ε ≤
        Filter.liminf (fun k ↦ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k}) atTop := by
  have h1 : 0 < 1 - ε := by linarith [hε.2]
  have h2 : 1 - ε < 1 := by linarith [hε.1]
  have hpolya := tendsto_sSup_abs_cdf_gaussianReal_sub hconv.forall_aemeasurable hZ hconv
  have hev : ∀ δ > 0, ∀ᶠ k in atTop,
      1 - ε - δ ≤ (P k).real {ω | ∑ j, a k j ω * x k j ≤ b k} := fun δ hδ ↦ by
    filter_upwards [(tendsto_order.mp hpolya).2 δ hδ] with k hk
    have hD_pos : 0 < ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖ := by
      rw [← diagEuclideanNorm_apply]
      exact diagEuclideanNorm_pos (hσ k) (hx k)
    let t : ℝ := (b k - ∑ j, μ k j * x k j) / ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖
    have hset : {ω | ∑ j, a k j ω * x k j ≤ b k} =
        {ω | (∑ j, x k j * (a k j ω - μ k j)) /
          ‖WithLp.toLp 2 (fun j ↦ σ k j * x k j)‖ ≤ t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, t]
      rw [div_le_div_iff_of_pos_right hD_pos]
      have hid : ∑ j, x k j * (a k j ω - μ k j) =
          ∑ j, a k j ω * x k j - ∑ j, μ k j * x k j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (x k _)]
      rw [hid]
      constructor <;> intro h <;> linarith
    have ht_ge : (gaussianReal 0 1).quantile (1 - ε) ≤ t := by
      dsimp only [t]; rw [le_div_iff₀ hD_pos]
      linarith [hb k]
    have hcdf_ge : 1 - ε ≤ cdf (gaussianReal 0 1) t :=
      (Measure.le_cdf_quantile _ h2).trans (monotone_cdf _ ht_ge)
    have hbdd := bddAbove_range_weightedNormalApproxError (P k) (a k) (μ k) (σ k) (x k)
    have hdiff : |((P k).real {ω | ∑ j, a k j ω * x k j ≤ b k}) -
        cdf (gaussianReal 0 1) t| < δ := by
      rw [hset]
      exact (le_csSup hbdd ⟨t, rfl⟩).trans_lt hk
    linarith [(neg_le_abs _).trans_lt hdiff |>.le]
  refine ⟨hev, ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [← sub_le_iff_le_add]
  refine Filter.le_liminf_of_le
    (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp [measureReal_le_one]⟩) (hev δ hδ)

end WeightedCLT

/-! ### Uniform Weighted CLT and Finite-Sample Violation Bound -/

section UniformCLT

private lemma bddAbove_ui_set {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {a : (n : ℕ) → Fin n → Ω n → ℝ} {μ σ : (n : ℕ) → Fin n → ℝ}
    (hmem : ∀ n (j : Fin n), 1 ≤ n → MemLp (a n j) 2 (P n))
    (hvar : ∀ n (j : Fin n), 1 ≤ n →
      ∫ ω, ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n = 1) (K : ℝ) :
    BddAbove {v : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ j : Fin n,
      v = ∫ ω in {ω | K < |(a n j ω - μ n j) / σ n j|},
        ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, hn, j, rfl⟩
  have hY2 : Integrable (fun ω ↦ ((a n j ω - μ n j) / σ n j) ^ 2) (P n) := by
    have hmem' : MemLp (fun ω ↦ (a n j ω - μ n j) / σ n j) 2 (P n) := by
      simp_rw [div_eq_mul_inv, mul_comm _ (σ n j)⁻¹]
      exact ((hmem n j hn).sub (memLp_const _)).const_mul _
    exact hmem'.integrable_sq
  exact (setIntegral_le_integral hY2 (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (hvar n j hn)

/-- **Uniform weighted central limit theorem**: if the standardized
coefficients `Y_{n,j} = (a_{n,j} - μ_{n,j}) / σ_{n,j}` are row-wise independent with mean `0`,
unit variance, and uniformly integrable squares, then `ψ(r) → 0` as `r → 0⁺`. -/
theorem tendsto_uniformNormalApproxError {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {a : (n : ℕ) → Fin n → Ω n → ℝ} {μ σ : (n : ℕ) → Fin n → ℝ}
    (hindep : ∀ n, 1 ≤ n → iIndepFun (a n) (P n))
    (hσ : ∀ n (j : Fin n), 1 ≤ n → 0 < σ n j)
    (hmem : ∀ n (j : Fin n), 1 ≤ n → MemLp (a n j) 2 (P n))
    (hmean : ∀ n (j : Fin n), 1 ≤ n → ∫ ω, (a n j ω - μ n j) / σ n j ∂P n = 0)
    (hvar : ∀ n (j : Fin n), 1 ≤ n → ∫ ω, ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n = 1)
    (hui : Tendsto (fun K : ℝ ↦ sSup {v : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ j : Fin n,
      v = ∫ ω in {ω | K < |(a n j ω - μ n j) / σ n j|},
        ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n}) atTop (𝓝 0)) :
    Tendsto (uniformNormalApproxError P a μ σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hε⟩ := hnot
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := half_pos hε_pos
  have hη_lt : η < ε := half_lt_self hε_pos
  have hψ_gt : ∀ r : ℝ, 0 < r → η < uniformNormalApproxError P a μ σ r := fun r hr ↦ by
    obtain ⟨r', hr'_pos, hr'_lt, hr'_ge⟩ := hε r hr
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (uniformNormalApproxError_nonneg P a μ σ r')] at hr'_ge
    rw [Real.dist_eq, sub_zero, abs_of_pos hr'_pos] at hr'_lt
    exact hη_lt.trans_le
      (hr'_ge.trans (uniformNormalApproxError_mono P a μ σ hr'_pos hr hr'_lt.le))
  have hpick : ∀ k : ℕ, ∃ (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ),
      x ≠ 0 ∧ maxWeightRatio (σ n) x ≤ 1 / ((k : ℝ) + 1) ∧
        η < weightedNormalApproxError (P n) (a n) (μ n) (σ n) x := fun k ↦ by
    have hr_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt := hψ_gt (1 / ((k : ℝ) + 1)) hr_pos
    rw [uniformNormalApproxError_apply] at hlt
    obtain ⟨d, ⟨n, hn, x, hx, hrx, rfl⟩, hd⟩ := exists_lt_of_lt_csSup
      (nonempty_uniformNormalApproxError_set P a μ (fun m hm j ↦ hσ m j hm) hr_pos) hlt
    exact ⟨n, hn, x, hx, hrx, hd⟩
  choose n hn x hx hrx hδ using hpick
  let D : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (fun j ↦ σ (n k) j * x k j)‖
  have hD_pos : ∀ k, 0 < D k := fun k ↦ by
    dsimp only [D]
    rw [← diagEuclideanNorm_apply]
    exact diagEuclideanNorm_pos (fun j ↦ hσ (n k) j (hn k)) (hx k)
  let w : (k : ℕ) → Fin (n k) → ℝ := fun k j ↦ σ (n k) j * x k j / D k
  let Y : (k : ℕ) → Fin (n k) → Ω (n k) → ℝ :=
    fun k j ω ↦ (a (n k) j ω - μ (n k) j) / σ (n k) j
  let X : (k : ℕ) → ℕ → Ω (n k) → ℝ := fun k j ω ↦
    if hj : j < n k then w k ⟨j, hj⟩ * Y k ⟨j, hj⟩ ω else 0
  have hw_sq : ∀ k, ∑ j : Fin (n k), w k j ^ 2 = 1 := fun k ↦ by
    have hD_sq : D k ^ 2 = ∑ j : Fin (n k), (σ (n k) j * x k j) ^ 2 := by
      dsimp only [D]
      rw [← diagEuclideanNorm_apply]
      exact diagEuclideanNorm_sq (σ (n k)) (x k)
    dsimp only [w]
    simp_rw [div_pow, ← Finset.sum_div, ← hD_sq]
    exact div_self (sq_pos_of_pos (hD_pos k)).ne'
  have hw_le : ∀ k (j : Fin (n k)), |w k j| ≤ 1 / ((k : ℝ) + 1) := fun k j ↦ by
    have hj_le : |σ (n k) j * x k j| ≤ ‖WithLp.toLp ⊤ (fun i ↦ σ (n k) i * x k i)‖ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp ⊤ (fun i ↦ σ (n k) i * x k i)) j
      change |σ (n k) j * x k j| ≤ ‖WithLp.toLp ⊤ (fun i ↦ σ (n k) i * x k i)‖ at hle
      exact hle
    have hw_eq : |w k j| = |σ (n k) j * x k j| / D k := by
      dsimp only [w]; rw [abs_div, abs_of_pos (hD_pos k)]
    rw [hw_eq]
    exact (div_le_div_of_nonneg_right hj_le (hD_pos k).le).trans
      (by simpa only [maxWeightRatio_apply] using hrx k)
  let g : ℝ → ℝ := fun K ↦ sSup {v : ℝ | ∃ (m : ℕ), 1 ≤ m ∧ ∃ j : Fin m,
    v = ∫ ω in {ω | K < |(a m j ω - μ m j) / σ m j|},
      ((a m j ω - μ m j) / σ m j) ^ 2 ∂P m}
  have hlind : IsLindebergArray X n (fun k ↦ P (n k)) := by
    rw [isLindebergArray_iff]
    refine ⟨fun k j hj ↦ ?_, fun τ hτ ↦ ?_⟩
    · simp only [X, hj, ↓reduceDIte]
      have hY_mem : MemLp (Y k ⟨j, hj⟩) 2 (P (n k)) := by
        simp only [Y, div_eq_mul_inv]
        simp_rw [mul_comm _ (σ (n k) ⟨j, hj⟩)⁻¹]
        exact ((hmem (n k) ⟨j, hj⟩ (hn k)).sub (memLp_const _)).const_mul _
      exact hY_mem.const_mul _
    · have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * τ) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hτ
      have hgt : Tendsto (fun k : ℕ ↦ g (((k : ℝ) + 1) * τ)) atTop (𝓝 0) := hui.comp htop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgt
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        fun k ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : ∀ (j : ℕ) (hj : j ∈ Finset.range (n k)),
          ∫ ω in {ω | τ < |X k j ω|}, X k j ω ^ 2 ∂P (n k) ≤
            w k ⟨j, Finset.mem_range.mp hj⟩ ^ 2 * g (((k : ℝ) + 1) * τ) := fun j hj ↦ by
        have hjk : j < n k := Finset.mem_range.mp hj
        simp only [X, hjk, ↓reduceDIte]
        have hrew : (fun ω ↦ (w k ⟨j, hjk⟩ * Y k ⟨j, hjk⟩ ω) ^ 2) =
            fun ω ↦ w k ⟨j, hjk⟩ ^ 2 * Y k ⟨j, hjk⟩ ω ^ 2 :=
          funext fun _ ↦ mul_pow _ _ _
        rw [hrew, integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hY_sq : Integrable (fun ω ↦ Y k ⟨j, hjk⟩ ω ^ 2) (P (n k)) := by
          have hY_mem : MemLp (Y k ⟨j, hjk⟩) 2 (P (n k)) := by
            simp only [Y, div_eq_mul_inv]
            simp_rw [mul_comm _ (σ (n k) ⟨j, hjk⟩)⁻¹]
            exact ((hmem (n k) ⟨j, hjk⟩ (hn k)).sub (memLp_const _)).const_mul _
          exact hY_mem.integrable_sq
        have hsub : {ω | τ < |w k ⟨j, hjk⟩ * Y k ⟨j, hjk⟩ ω|} ⊆
            {ω | ((k : ℝ) + 1) * τ < |Y k ⟨j, hjk⟩ ω|} := fun ω (hω : τ < _) ↦ by
          change ((k : ℝ) + 1) * τ < |Y k ⟨j, hjk⟩ ω|
          rw [abs_mul] at hω
          have hle1 : |w k ⟨j, hjk⟩| * |Y k ⟨j, hjk⟩ ω| ≤
              (1 / ((k : ℝ) + 1)) * |Y k ⟨j, hjk⟩ ω| :=
            mul_le_mul_of_nonneg_right (hw_le k ⟨j, hjk⟩) (abs_nonneg _)
          have hlt1 : τ < (1 / ((k : ℝ) + 1)) * |Y k ⟨j, hjk⟩ ω| := hω.trans_le hle1
          rw [one_div, inv_mul_eq_div, lt_div_iff₀' hk_pos] at hlt1
          exact hlt1
        refine (setIntegral_mono_set hY_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub)).trans ?_
        exact le_csSup (bddAbove_ui_set hmem hvar (((k : ℝ) + 1) * τ))
          ⟨n k, hn k, ⟨j, hjk⟩, rfl⟩
      have hsum_le : ∑ j ∈ Finset.range (n k),
          ∫ ω in {ω | τ < |X k j ω|}, X k j ω ^ 2 ∂P (n k) ≤
            ∑ j : Fin (n k), w k j ^ 2 * g (((k : ℝ) + 1) * τ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω in {ω | τ < |X k j ω|}, X k j ω ^ 2 ∂P (n k))]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [j.2, ↓reduceDIte] using hterm j.1 (Finset.mem_range.mpr j.2)
      refine hsum_le.trans_eq ?_
      rw [← Finset.sum_mul, hw_sq k, one_mul]
  have hindep_X : ∀ k, iIndepFun ((Finset.range (n k)).restrict (X k)) (P (n k)) := fun k ↦ by
    let g' : Finset.range (n k) → Fin (n k) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg' : Function.Injective g' := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    let φ : Finset.range (n k) → ℝ → ℝ := fun j y ↦
      w k (g' j) * ((y - μ (n k) (g' j)) / σ (n k) (g' j))
    refine ((iIndepFun.precomp hg' (hindep (n k) (hn k))).comp φ fun _ ↦ by fun_prop).congr
      fun j ↦ ae_of_all _ fun ω ↦ ?_
    have hj : (j : ℕ) < n k := Finset.mem_range.mp j.2
    simp [X, Y, φ, g', hj]
  have hmean_X : ∀ k, ∀ j < n k, ∫ ω, X k j ω ∂P (n k) = 0 := fun k j hj ↦ by
    simp only [X, Y, hj, ↓reduceDIte]
    rw [integral_const_mul, hmean (n k) ⟨j, hj⟩ (hn k), mul_zero]
  have hvar_X :
      Tendsto (fun k ↦ ∑ j ∈ Finset.range (n k), ∫ ω, X k j ω ^ 2 ∂P (n k))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    symm
    have hterm : ∑ j ∈ Finset.range (n k), ∫ ω, X k j ω ^ 2 ∂P (n k) =
        ∑ j : Fin (n k), w k j ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, X k j ω ^ 2 ∂P (n k))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [X, Y, j.2, ↓reduceDIte]
      have hrew : (fun ω ↦ (w k j * ((a (n k) j ω - μ (n k) j) / σ (n k) j)) ^ 2) =
          fun ω ↦ w k j ^ 2 * ((a (n k) j ω - μ (n k) j) / σ (n k) j) ^ 2 :=
        funext fun _ ↦ mul_pow _ _ _
      rw [hrew, integral_const_mul, hvar (n k) j (hn k), mul_one]
    rw [hterm, hw_sq k, NNReal.coe_one]
  have hclt := hlind.tendstoInDistribution_sum hindep_X hmean_X hvar_X
    (HasLaw.id (μ := gaussianReal 0 1))
  have hpolya := tendsto_sSup_abs_cdf_gaussianReal_sub
    hclt.forall_aemeasurable (HasLaw.id (μ := gaussianReal 0 1)) hclt
  have hsum_rew : ∀ k ω, ∑ j ∈ Finset.range (n k), X k j ω =
      (∑ j, x k j * (a (n k) j ω - μ (n k) j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ (n k) j * x k j)‖ := fun k ω ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X k j ω), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [X, Y, w, D, j.2, ↓reduceDIte]
    have hσj : σ (n k) j ≠ 0 := (hσ (n k) j (hn k)).ne'
    field_simp [hσj]
  have hδ_tendsto : Tendsto
      (fun k ↦ weightedNormalApproxError (P (n k)) (a (n k)) (μ (n k)) (σ (n k)) (x k))
      atTop (𝓝 0) := by
    refine hpolya.congr fun k ↦ ?_
    rw [weightedNormalApproxError_apply]
    simp_rw [hsum_rew k]
  have hle0 : η ≤ 0 := ge_of_tendsto hδ_tendsto (Eventually.of_forall fun k ↦ (hδ k).le)
  linarith

/-- **Finite-sample violation bound**: for any `n ≥ 1`, `x ≠ 0`,
and `ε ∈ (0, 1 / 2)` satisfying `μₙᵀ x + z_{1 - ε} ‖Dₙ x‖₂ ≤ b`, the chance-constraint
violation probability satisfies `Pₙ(aₙᵀ x > b) ≤ ε + ψ(R(x))`. -/
theorem chanceConstraint_violation_le {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {a : (m : ℕ) → Fin m → Ω m → ℝ} {μ σ : (m : ℕ) → Fin m → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hσ : ∀ j : Fin n, 0 < σ n j)
    (ha : ∀ j : Fin n, AEMeasurable (a n j) (P n)) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2))
    {x : Fin n → ℝ} (hx : x ≠ 0) {b : ℝ}
    (hb : ∑ j, μ n j * x j + (gaussianReal 0 1).quantile (1 - ε) *
      ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ ≤ b) :
    (P n).real {ω | b < ∑ j, a n j ω * x j} ≤
      ε + uniformNormalApproxError P a μ σ (maxWeightRatio (σ n) x) := by
  have hD_pos : 0 < ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ := by
    rw [← diagEuclideanNorm_apply]
    exact diagEuclideanNorm_pos hσ hx
  let t : ℝ := (b - ∑ j, μ n j * x j) / ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖
  have ht_ge : (gaussianReal 0 1).quantile (1 - ε) ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ hD_pos]; linarith
  have hcdf_ge : 1 - ε ≤ cdf (gaussianReal 0 1) t :=
    (Measure.le_cdf_quantile _ (by linarith [hε.1])).trans (monotone_cdf _ ht_ge)
  have hmeas : NullMeasurableSet {ω | ∑ j, a n j ω * x j ≤ b} (P n) :=
    (Finset.aemeasurable_fun_sum _ fun j _ ↦ (ha j).mul_const _).nullMeasurable
      measurableSet_Iic
  have hcompl : {ω | b < ∑ j, a n j ω * x j} = {ω | ∑ j, a n j ω * x j ≤ b}ᶜ := by
    ext ω; simp [not_le]
  have hprob_compl : (P n).real {ω | b < ∑ j, a n j ω * x j} =
      1 - (P n).real {ω | ∑ j, a n j ω * x j ≤ b} := by
    rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  have hset : {ω | ∑ j, a n j ω * x j ≤ b} =
      {ω | (∑ j, x j * (a n j ω - μ n j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, t]
    rw [div_le_div_iff_of_pos_right hD_pos]
    have hid : ∑ j, x j * (a n j ω - μ n j) = ∑ j, a n j ω * x j - ∑ j, μ n j * x j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (x _)]
    rw [hid]
    constructor <;> intro h <;> linarith
  have hbdd := bddAbove_range_weightedNormalApproxError (P n) (a n) (μ n) (σ n) x
  have hneg := neg_le_abs ((P n).real {ω | (∑ j, x j * (a n j ω - μ n j)) /
    ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ ≤ t} - cdf (gaussianReal 0 1) t)
  have hδ_ge : cdf (gaussianReal 0 1) t - (P n).real {ω | ∑ j, a n j ω * x j ≤ b} ≤
      weightedNormalApproxError (P n) (a n) (μ n) (σ n) x := by
    rw [hset]
    have hsup : |(P n).real {ω | (∑ j, x j * (a n j ω - μ n j)) /
        ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ ≤ t} - cdf (gaussianReal 0 1) t| ≤
        weightedNormalApproxError (P n) (a n) (μ n) (σ n) x := by
      rw [weightedNormalApproxError_apply]
      exact le_csSup hbdd ⟨t, rfl⟩
    linarith
  have hψ := weightedNormalApproxError_le_uniformNormalApproxError P a μ σ hn hx
  linarith

end UniformCLT

/-! ### Non-Vacuity Intended-Domain Witness (Non-Gaussian Rademacher Product) -/

section Witness

/-- Non-vacuity witness on the product of Rademacher probability spaces
`P n = Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)` with
`a n j ω = μ n j + σ n j * ω j` (`σ n j > 0`): every hypothesis of
`Papers.arxiv_2611_21944.tendsto_uniformNormalApproxError` and
`Papers.arxiv_2611_21944.chanceConstraint_violation_le` holds, and every coordinate law is
genuinely non-Gaussian. -/
theorem uniformNormalApproxError_rademacher_witness (μ σ : (n : ℕ) → Fin n → ℝ)
    (hσ : ∀ n (j : Fin n), 1 ≤ n → 0 < σ n j) :
    let P : (n : ℕ) → Measure (Fin n → ℝ) :=
      fun _ ↦ Measure.pi fun _ ↦ TauCeti.Probability.rademacherMeasure
    let a : (n : ℕ) → Fin n → (Fin n → ℝ) → ℝ :=
      fun n j ω ↦ μ n j + σ n j * ω j
    Tendsto (uniformNormalApproxError P a μ σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 (1 / 2) →
        ∀ {x : Fin n → ℝ}, x ≠ 0 →
        ∀ {b : ℝ}, ∑ j, μ n j * x j + (gaussianReal 0 1).quantile (1 - ε) *
          ‖WithLp.toLp 2 (fun j ↦ σ n j * x j)‖ ≤ b →
        (P n).real {ω | b < ∑ j, a n j ω * x j} ≤
          ε + uniformNormalApproxError P a μ σ (maxWeightRatio (σ n) x)) ∧
      (∀ n (j : Fin n), 1 ≤ n → ∀ (m : ℝ) (v : ℝ≥0),
        (P n).map (a n j) ≠ gaussianReal m v) := by
  intro P a
  have hindep : ∀ n, 1 ≤ n → iIndepFun (a n) (P n) := fun n _ ↦ by
    simpa only [a] using
      iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun j y ↦ μ n j + σ n j * y) (fun j ↦ by fun_prop)
  have hmap_eval : ∀ (n : ℕ) (j : Fin n),
      (P n).map (fun ω : Fin n → ℝ ↦ ω j) = TauCeti.Probability.rademacherMeasure :=
    fun n j ↦
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) j).map_eq
  have hmem : ∀ n (j : Fin n), 1 ≤ n → MemLp (a n j) 2 (P n) := fun n j _ ↦ by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have hint : Integrable (fun y : ℝ ↦ (μ n j + σ n j * y) ^ 2)
        ((P n).map (fun ω : Fin n → ℝ ↦ ω j)) := by
      rw [hmap_eval]; exact TauCeti.Probability.integrable_rademacherMeasure _
    exact (integrable_map_measure (g := fun y : ℝ ↦ (μ n j + σ n j * y) ^ 2)
      (f := fun ω : Fin n → ℝ ↦ ω j) (by fun_prop) (measurable_pi_apply j).aemeasurable).mp hint
  have hstd_eq : ∀ n (j : Fin n), 1 ≤ n →
      ∀ ω : Fin n → ℝ, (a n j ω - μ n j) / σ n j = ω j :=
    fun n j hn ω ↦ by
      dsimp only [a]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hσ n j hn).ne']
  have hmean : ∀ n (j : Fin n), 1 ≤ n → ∫ ω, (a n j ω - μ n j) / σ n j ∂P n = 0 :=
    fun n j hn ↦ by
      simp_rw [hstd_eq n j hn]
      calc ∫ ω : Fin n → ℝ, ω j ∂P n
          = ∫ y : ℝ, y ∂((P n).map (fun ω : Fin n → ℝ ↦ ω j)) :=
            (integral_map (φ := fun ω : Fin n → ℝ ↦ ω j) (f := id)
              (measurable_pi_apply j).aemeasurable measurable_id.aestronglyMeasurable).symm
        _ = ∫ y : ℝ, y ∂TauCeti.Probability.rademacherMeasure := by rw [hmap_eval]
        _ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : ∀ n (j : Fin n), 1 ≤ n → ∫ ω, ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n = 1 :=
    fun n j hn ↦ by
      simp_rw [hstd_eq n j hn]
      calc ∫ ω : Fin n → ℝ, ω j ^ 2 ∂P n
          = ∫ y : ℝ, y ^ 2 ∂((P n).map (fun ω : Fin n → ℝ ↦ ω j)) :=
            (integral_map (φ := fun ω : Fin n → ℝ ↦ ω j) (f := fun y : ℝ ↦ y ^ 2)
              (measurable_pi_apply j).aemeasurable (by fun_prop)).symm
        _ = ∫ y : ℝ, y ^ 2 ∂TauCeti.Probability.rademacherMeasure := by rw [hmap_eval]
        _ = 1 := by simp [TauCeti.Probability.integral_pow_rademacherMeasure]
  have hui : Tendsto (fun K : ℝ ↦ sSup {v : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ j : Fin n,
      v = ∫ ω in {ω | K < |(a n j ω - μ n j) / σ n j|},
        ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK
    symm
    have heq_zero : ∀ n (hn : 1 ≤ n) (j : Fin n),
        ∫ ω in {ω | K < |(a n j ω - μ n j) / σ n j|},
          ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n = 0 := fun n hn j ↦ by
      simp_rw [hstd_eq n j hn]
      have hs : MeasurableSet {x : ℝ | K < |x|} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet
      have hpre : {ω : Fin n → ℝ | K < |ω j|} =
          (fun ω : Fin n → ℝ ↦ ω j) ⁻¹' {x : ℝ | K < |x|} := rfl
      have hset_int : ∫ ω in {ω : Fin n → ℝ | K < |ω j|}, ω j ^ 2 ∂P n =
          ∫ x in {x : ℝ | K < |x|}, x ^ 2 ∂((P n).map (fun ω : Fin n → ℝ ↦ ω j)) := by
        rw [hpre]
        exact (setIntegral_map (g := fun ω : Fin n → ℝ ↦ ω j) (f := fun x : ℝ ↦ x ^ 2)
          hs (by fun_prop) (measurable_pi_apply j).aemeasurable).symm
      rw [hset_int, hmap_eval, ← integral_indicator hs,
        TauCeti.Probability.integral_rademacherMeasure]
      have hout : ∀ x : ℝ, |x| = 1 → x ∉ {y : ℝ | K < |y|} := fun x hx hmem_y ↦ by
        change K < |x| at hmem_y; linarith
      rw [Set.indicator_of_notMem (hout (-1) (by norm_num)),
        Set.indicator_of_notMem (hout 1 (by norm_num))]
      norm_num
    have hset_eq : {v : ℝ | ∃ (n : ℕ), 1 ≤ n ∧ ∃ j : Fin n,
        v = ∫ ω in {ω | K < |(a n j ω - μ n j) / σ n j|},
          ((a n j ω - μ n j) / σ n j) ^ 2 ∂P n} = {0} := by
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨n, hn, j, rfl⟩; exact heq_zero n hn j
      · rintro rfl
        exact ⟨1, le_rfl, ⟨0, Nat.zero_lt_one⟩, (heq_zero 1 le_rfl ⟨0, Nat.zero_lt_one⟩).symm⟩
    rw [hset_eq, csSup_singleton]
  refine ⟨tendsto_uniformNormalApproxError hindep hσ hmem hmean hvar hui, ?_, ?_⟩
  · intro n hn ε hε x hx b hb
    exact chanceConstraint_violation_le hn (fun j ↦ hσ n j hn) (fun j ↦ by fun_prop) hε hx hb
  · intro n j hn m v hgauss
    have hmap_a : (P n).map (a n j) =
        TauCeti.Probability.rademacherMeasure.map (fun y : ℝ ↦ μ n j + σ n j * y) := by
      have hcomp : a n j = (fun y : ℝ ↦ μ n j + σ n j * y) ∘ (fun ω : Fin n → ℝ ↦ ω j) := rfl
      calc (P n).map (a n j)
          = ((P n).map (fun ω : Fin n → ℝ ↦ ω j)).map (fun y : ℝ ↦ μ n j + σ n j * y) := by
            rw [hcomp]
            exact (Measure.map_map (g := fun y : ℝ ↦ μ n j + σ n j * y)
              (f := fun ω : Fin n → ℝ ↦ ω j) (by fun_prop) (measurable_pi_apply j)).symm
        _ = TauCeti.Probability.rademacherMeasure.map (fun y : ℝ ↦ μ n j + σ n j * y) := by
            rw [hmap_eval]
    have hpt : (P n).map (a n j) {μ n j + σ n j} = 1 / 2 := by
      rw [hmap_a, Measure.map_apply (by fun_prop) (MeasurableSet.singleton _)]
      have hpre : (fun y : ℝ ↦ μ n j + σ n j * y) ⁻¹' {μ n j + σ n j} = {1} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor <;> intro hy
        · have hy' : σ n j * y = σ n j * 1 := by linarith
          exact mul_left_cancel₀ (hσ n j hn).ne' hy'
        · subst hy; ring
      rw [hpre, TauCeti.Probability.rademacherMeasure_singleton]
      simp
    rw [hgauss] at hpt
    by_cases hv : v = 0
    · subst hv
      rw [gaussianReal_zero_var, Measure.dirac_apply' _ (MeasurableSet.singleton _)] at hpt
      simp only [Set.indicator_apply, Set.mem_singleton_iff] at hpt
      have hpt' := congrArg ENNReal.toReal hpt
      split_ifs at hpt' <;> norm_num at hpt'
    · have := nullSingletonClass_gaussianReal (μ := m) hv
      rw [measure_singleton] at hpt
      have hpt' := congrArg ENNReal.toReal hpt
      norm_num at hpt'

end Witness

end Papers.arxiv_2611_21944
