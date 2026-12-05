module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JungHo Lee, Edward H. Kennedy, "Minimax
   Rates for Learning Smooth Populations of Parameters", arXiv:2610.04135,
   https://arxiv.org/abs/2610.04135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04135.HomogeneousCombinedLowerBound
public import Papers.arxiv_2610_04135.HomogeneousEstimator

/-!
# Homogeneous Minimax Rate and Fundamental Lower Bound

Formalizes Corollary 2, the two-sided asymptotics for the
inverse-eigenvalue sum $S_m(u)$, Corollary 3, and
Theorem 1 from Lee and Kennedy (`arXiv:2610.04135`):

1. **Overall homogeneous minimax rate** (`minimaxRisk_le_of_mem_admissibleDegreesHomo`,
   `minimax_rate`): combines the Legendre–Hahn estimator risk upper bound at degree
   $\lfloor m / 2 \rfloor$ with the combined bias–variance lower bound to establish
   $\mathcal{R}_{n,t} \asymp \min_{m \in \mathcal{M}_t} \{m^{-s} + \sqrt{S_m(u)/n}\}$.
2. **Two-sided bounds on $S_m(u)$** (`invEigenSum_two_sided_bounds`): proves
   $c_S m \exp\left(\frac{1-\rho}{4(1+\rho)} \frac{m^2}{t}\right) \le S_m(u) \le
   C_S m \exp\left(\frac{2}{1-\rho} \frac{m^2}{t}\right)$ uniformly over $t \ge t_0$,
   $m \in \mathcal{M}_t$, and $u \in [\delta, 1 - \delta]$.
3. **Three-regime rate and fundamental lower bound** (`logRegimeTerm`, `simplifiedMinimaxRate`,
   `simplified_minimax_rate`, `fundamental_lower_bound`): derives the explicit three-regime
   minimax rate across $t \le \log n$, $\log n < t < n^{2/(2s+1)}$, and $t \ge n^{2/(2s+1)}$,
   and extends the lower bound to all $t \ge 0$ using the small-$t$ lower bound.

## Main declarations

* `minimaxRisk_le_of_mem_admissibleDegreesHomo`, `minimax_rate`
* `invEigenSum_two_sided_bounds`
* `logRegimeTerm`, `logRegimeTerm_def`, `simplifiedMinimaxRate`, `simplifiedMinimaxRate_def`,
  `simplifiedMinimaxRate_nonneg`, `simplifiedMinimaxRate_of_small`,
  `simplifiedMinimaxRate_of_intermediate`, `simplifiedMinimaxRate_of_large`
* `simplified_minimax_rate`
* `fundamental_lower_bound`

## Source correspondence

* `main.tex` (`arXiv:2610.04135`):
  - `\label{cor:minimax_rate}`, `\label{sec:overall_minimax_rate}`:
    `minimaxRisk_le_of_mem_admissibleDegreesHomo`, `minimax_rate`.
  - `\label{eq:lnt}`, `\label{cor:simplified_minimax_rate}`:
    `invEigenSum_two_sided_bounds`, `logRegimeTerm`, `simplifiedMinimaxRate`,
    `simplified_minimax_rate`.
  - `\label{thm:fundamental_lower_bound}`, `\label{sec:fundamental_limits}`:
    `fundamental_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Real Set
open scoped BigOperators Nat ENNReal

namespace Papers.arxiv_2610_04135

/-! ### Section 1: Overall Homogeneous Minimax Rate (Corollary 2) -/

section OverallMinimaxRate

/-- Upper-bound half of Corollary 2: evaluating the Legendre–Hahn
series estimator at degree $j = \lfloor m / 2 \rfloor$ yields
$\mathcal{R}_{n,t} \le C_{\mathrm{ub}} (m^{-s} + \sqrt{S_m(u)/n})$ for every $m \in \mathcal{M}_t$,
$n \ge 1$, $t \ge t_0$, and $u \in [\delta, 1 - \delta]$. -/
theorem minimaxRisk_le_of_mem_admissibleDegreesHomo
    {η : ℝ → ℝ} (hη : IsSmoothCutoff η) {s L pMax : ℝ} (hs : 0 < s)
    (hne : (holderDensityClass s L pMax).Nonempty)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ)) :
    ∃ C_ub > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, t₀ ≤ t →
      ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
        minimaxRisk n t s L pMax u ≤
          C_ub * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))) := by
  obtain ⟨C, hC, hWC⟩ := worstCaseRisk_legendreHahnEstimator_le hη (L := L) (pMax := pMax) hs hne
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨_, _, _, _, _, hp₀_sup⟩ := (mem_holderDensityClass_iff s L pMax p₀).mp hp₀
  have hpMax_nn : 0 ≤ pMax := (Real.supNormIcc_nonneg p₀).trans hp₀_sup
  have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans h.hδ.1.le hu.1, hu.2.trans (by linarith [h.hδ.1])⟩
  let K : ℝ := max ((3 : ℝ) ^ s) (max (Real.sqrt pMax) 1)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C * K, mul_pos hC hK_pos, fun n hn t ht m hm ↦ ?_⟩
  have hm_ge_m₀ : m₀ ≤ m := le_of_mem_admissibleDegreesHomo hm
  have hm_ge4 : 4 ≤ m := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hmt : m ≤ t := (Nat.le_add_right m (2 * R)).trans
    (add_two_mul_le_of_mem_admissibleDegreesHomo h ht hm)
  let j : ℕ := m / 2
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have h2jt : 2 * j ≤ t := by dsimp only [j]; omega
  have hm_le_3j : m ≤ 3 * j := by dsimp only [j]; omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hj1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbias_j : (j : ℝ) ^ (-s) ≤ (3 : ℝ) ^ s * (m : ℝ) ^ (-s) := by
    have hm_le : (m : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hm_le_3j
    have hpow := Real.rpow_le_rpow_of_nonpos hm_pos hm_le (neg_nonpos.mpr hs.le)
    rw [Real.mul_rpow zero_le_three hj_pos.le] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos zero_lt_three s).le
    rw [← mul_assoc, ← Real.rpow_add zero_lt_three, add_neg_cancel, Real.rpow_zero, one_mul] at h1
    exact h1
  have hvar_j :
      Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * j + 1),
        (bernsteinDurrmeyerEigenval t k)⁻¹ *
          (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ)) ≤
        max (Real.sqrt pMax) 1 * Real.sqrt (invEigenSum t m u / (n : ℝ)) := by
    rw [← invEigenSum_def, mul_div_assoc, Real.sqrt_mul hpMax_nn]
    exact mul_le_mul (le_max_left _ _)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (invEigenSum_mono t u (by dsimp only [j]; omega)) (Nat.cast_nonneg n)))
      (Real.sqrt_nonneg _) (le_trans zero_le_one (le_max_right _ _))
  calc minimaxRisk n t s L pMax u
      ≤ worstCaseRisk (fun _ ↦ t) s L pMax u (fun X ↦ legendreHahnEstimator η t j X u) :=
        minimaxRisk_le_worstCaseRisk n t s L pMax u (measurable_legendreHahnEstimator η t j u)
    _ ≤ C * ((j : ℝ) ^ (-s) +
          Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * j + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ))) :=
        hWC n t j u hn hj1 h2jt hu_Icc
    _ ≤ C * (K * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        have h1 : (j : ℝ) ^ (-s) ≤ K * (m : ℝ) ^ (-s) :=
          hbias_j.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hm_pos.le _))
        have h2 :
            Real.sqrt (pMax * (∑ k ∈ Finset.range (2 * j + 1),
              (bernsteinDurrmeyerEigenval t k)⁻¹ *
                (Polynomial.shiftedLegendreOrthonormal k u) ^ 2) / (n : ℝ)) ≤
              K * Real.sqrt (invEigenSum t m u / (n : ℝ)) :=
          hvar_j.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
        linarith
    _ = C * K * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))) := by ring

/-- **Corollary 2**: under Assumption 1 and $L, p_{\max} > 1$, the
homogeneous-trial minimax risk satisfies
$\mathcal{R}_{n,t} \asymp \min_{m \in \mathcal{M}_t} \{m^{-s} + \sqrt{S_m(u)/n}\}$ uniformly over
$n \ge 1$, $t \ge t_0$, and $u \in [\delta, 1 - \delta]$. -/
theorem minimax_rate {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ (c_lb C_ub : ℝ), 0 < c_lb ∧ 0 < C_ub ∧
      ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, t₀ ≤ t →
        (∀ m ∈ admissibleDegreesHomo ρ m₀ t,
          minimaxRisk n t s L pMax u ≤
            C_ub * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)))) ∧
        (∃ m ∈ admissibleDegreesHomo ρ m₀ t,
          c_lb * ((m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))) ≤
            minimaxRisk n t s L pMax u) := by
  obtain ⟨η, hη⟩ := exists_isSmoothCutoff
  have hne : (holderDensityClass s L pMax).Nonempty :=
    ⟨fun _ ↦ 1, one_mem_holderDensityClass hL.le hpMax.le⟩
  obtain ⟨C_ub, hC_ub, hub⟩ := minimaxRisk_le_of_mem_admissibleDegreesHomo hη hs hne h hu
  obtain ⟨c_lb, hc_lb, hlb⟩ := lower_bound_bias_variance hs h hu hL hpMax
  exact ⟨c_lb, C_ub, hc_lb, hC_ub, fun n hn t ht ↦ ⟨hub n hn t ht, hlb n hn t ht⟩⟩

end OverallMinimaxRate

/-! ### Section 2: Two-Sided Bounds on $S_m(u)$ -/

section InverseEigenSumBounds

/-- Uniform two-sided bounds on $S_m(u) = \sum_{k=0}^m \lambda_{t,k}^{-1} \phi_k(u)^2$ under
Assumption 1: for all $t \ge t_0$, $m \in \mathcal{M}_t$, and $u \in [\delta, 1 - \delta]$,
$c_S m \exp\left(\frac{1-\rho}{4(1+\rho)} \frac{m^2}{t}\right) \le S_m(u) \le
C_S m \exp\left(\frac{2}{1-\rho} \frac{m^2}{t}\right)$. -/
theorem invEigenSum_two_sided_bounds
    {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) :
    ∃ (c_S C_S : ℝ), 0 < c_S ∧ 0 < C_S ∧
      ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t, ∀ u ∈ Set.Icc δ (1 - δ),
        c_S * (m : ℝ) * Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) ≤
          invEigenSum t m u ∧
        invEigenSum t m u ≤
          C_S * (m : ℝ) * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) := by
  obtain ⟨C_φ, hC_φ_pos, hC_φ⟩ := exists_shiftedLegendreOrthonormal_bound h.hδ
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  have h1ρ_add : 0 < 1 + ρ := by linarith [h.hρ.1]
  refine ⟨c_blk / 2, 2 * C_φ ^ 2, half_pos h.hc_blk, by positivity, fun t ht m hm u hu ↦ ?_⟩
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  have hm_ge_m₀ : m₀ ≤ m := le_of_mem_admissibleDegreesHomo hm
  have hm_ge4 : 4 ≤ m := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_ρt : (m : ℝ) ≤ ρ * (t : ℝ) := cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm
  constructor
  · let a : ℕ := (m - 1) / 2
    let w : ℕ := m / 2 + 1
    have haw : a + w = m := by dsimp only [a, w]; omega
    have hw_ge_W₀ : W₀ ≤ w := by
      have := (le_max_left _ _).trans (h.hm₀.trans hm_ge_m₀)
      dsimp only [w]; omega
    have hsub : indexBlock a w ⊆ Finset.range (m + 1) := by
      intro k hk
      rw [mem_indexBlock_iff] at hk
      exact Finset.mem_range.mpr (by omega)
    have hblk := (h.hblock u hu a w hw_ge_W₀).1
    have hw_ge_half : (m : ℝ) / 2 ≤ (w : ℝ) := by
      have hnat : m ≤ 2 * w := by dsimp only [w]; omega
      have hcast : (m : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hnat
      linarith
    have hterm_ge :
        ∀ k ∈ indexBlock a w,
          Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
      intro k hk
      rw [mem_indexBlock_iff] at hk
      have hk_le_ρt : (k : ℝ) ≤ ρ * (t : ℝ) :=
        (Nat.cast_le.mpr (hk.2.trans haw.le)).trans hm_le_ρt
      have hm_le_2k : (m : ℝ) ≤ 2 * (k : ℝ) := by
        have hnat : m ≤ 2 * k := by dsimp only [a] at hk; omega
        exact_mod_cast hnat
      have hsq_le : (m : ℝ) ^ 2 / 4 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hexp_le :
          (1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ)) ≤
            ((1 - ρ) / (1 + ρ)) * ((k : ℝ) ^ 2 / (t : ℝ)) := by
        have hdiv : ((m : ℝ) ^ 2 / 4) / (t : ℝ) ≤ (k : ℝ) ^ 2 / (t : ℝ) :=
          div_le_div_of_nonneg_right hsq_le ht_pos.le
        calc (1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))
            = ((1 - ρ) / (1 + ρ)) * (((m : ℝ) ^ 2 / 4) / (t : ℝ)) := by field_simp
          _ ≤ ((1 - ρ) / (1 + ρ)) * ((k : ℝ) ^ 2 / (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
      exact mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr hexp_le).trans
          (exp_le_inv_bernsteinDurrmeyerEigenval h.hρ.1 h.hρ.2 hk_le_ρt))
        (sq_nonneg _)
    rw [invEigenSum_def]
    calc c_blk / 2 * (m : ℝ) *
          Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ)))
        = Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) *
            (c_blk * ((m : ℝ) / 2)) := by ring
      _ ≤ Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) *
            ∑ k ∈ indexBlock a w, (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hw_ge_half h.hc_blk.le).trans hblk)
            (Real.exp_pos _).le
      _ = ∑ k ∈ indexBlock a w,
            Real.exp ((1 - ρ) / (4 * (1 + ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ indexBlock a w,
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            (bernsteinDurrmeyerEigenval t k)⁻¹ *
              (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg (inv_nonneg.mpr (bernsteinDurrmeyerEigenval_nonneg t k))
              (sq_nonneg _)
  · rw [invEigenSum_def]
    have hterm_le :
        ∀ k ∈ Finset.range (m + 1),
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤
          C_φ ^ 2 * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_le_ρt : (k : ℝ) ≤ ρ * (t : ℝ) := (Nat.cast_le.mpr hkm).trans hm_le_ρt
      have hsq_le : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkm) 2
      have hexp_le :
          (2 / (1 - ρ)) * ((k : ℝ) ^ 2 / (t : ℝ)) ≤
            (2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_le ht_pos.le) (by positivity)
      have hphi_sq : (Polynomial.shiftedLegendreOrthonormal k u) ^ 2 ≤ C_φ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC_φ k u hu) 2
      exact (mul_le_mul
        ((inv_bernsteinDurrmeyerEigenval_le_exp h.hρ.1 h.hρ.2 hk_le_ρt).trans
          (Real.exp_le_exp.mpr hexp_le))
        hphi_sq (sq_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      linarith
    calc ∑ k ∈ Finset.range (m + 1),
          (bernsteinDurrmeyerEigenval t k)⁻¹ *
            (Polynomial.shiftedLegendreOrthonormal k u) ^ 2
        ≤ ∑ _k ∈ Finset.range (m + 1),
            C_φ ^ 2 * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = ((m : ℝ) + 1) * (C_φ ^ 2 * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ)))) := by
          simp
      _ ≤ (2 * (m : ℝ)) * (C_φ ^ 2 * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ)))) :=
          mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 2 * C_φ ^ 2 * (m : ℝ) * Real.exp ((2 / (1 - ρ)) * ((m : ℝ) ^ 2 / (t : ℝ))) := by ring

end InverseEigenSumBounds

/-! ### Section 3: Logarithmic Regime Factor and Three-Regime Rate -/

section ThreeRegimeRate

/-- Logarithmic regime factor $\ell_{n,t} = 1 + \log(n / t^{s + 1/2})$ from Eq. `\eqref{eq:lnt}`. -/
@[expose] def logRegimeTerm (s : ℝ) (n t : ℕ) : ℝ :=
  1 + Real.log ((n : ℝ) / (t : ℝ) ^ (s + 1 / 2))

/-- Definitional unfolding of `logRegimeTerm`. -/
lemma logRegimeTerm_def (s : ℝ) (n t : ℕ) :
    logRegimeTerm s n t = 1 + Real.log ((n : ℝ) / (t : ℝ) ^ (s + 1 / 2)) := rfl

/-- Explicit three-regime minimax rate from Theorem 1
and Corollary 3. -/
@[expose] def simplifiedMinimaxRate (s : ℝ) (n t : ℕ) : ℝ :=
  if (t : ℝ) ≤ Real.log (n : ℝ) then
    (t : ℝ) ^ (-s)
  else if (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) then
    ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2)
  else
    (n : ℝ) ^ (-s / (2 * s + 1))

/-- Definitional unfolding of `simplifiedMinimaxRate`. -/
lemma simplifiedMinimaxRate_def (s : ℝ) (n t : ℕ) :
    simplifiedMinimaxRate s n t =
      if (t : ℝ) ≤ Real.log (n : ℝ) then
        (t : ℝ) ^ (-s)
      else if (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) then
        ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2)
      else
        (n : ℝ) ^ (-s / (2 * s + 1)) := rfl

/-- Nonnegativity of `simplifiedMinimaxRate s n t` for all `s : ℝ` and `n t : ℕ`. -/
theorem simplifiedMinimaxRate_nonneg (s : ℝ) (n t : ℕ) :
    0 ≤ simplifiedMinimaxRate s n t := by
  rw [simplifiedMinimaxRate_def]
  split_ifs with h1 h2
  · exact Real.rpow_nonneg (Nat.cast_nonneg t) _
  · have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
      cases n with
      | zero => simp
      | succ k => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos k)
    have ht_pos : 0 < (t : ℝ) := lt_of_le_of_lt hlog_nn (not_le.mp h1)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
      cases t with
      | zero => simp at ht_pos
      | succ k => exact_mod_cast Nat.succ_pos k
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      cases n with
      | zero =>
        exfalso
        rcases eq_or_ne ((2 : ℝ) / (2 * s + 1)) 0 with he | he
        · rw [Nat.cast_zero, he, Real.rpow_zero] at h2; linarith
        · rw [Nat.cast_zero, Real.zero_rpow he] at h2; linarith
      | succ k => exact_mod_cast Nat.succ_pos k
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hexp_pos : 0 < (2 : ℝ) / (2 * s + 1) := by
      by_contra hle; push Not at hle
      have : (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn1 hle
      linarith
    have h2s1_pos : 0 < 2 * s + 1 := by
      by_contra hle; push Not at hle
      have : (2 : ℝ) / (2 * s + 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_two hle
      linarith
    have hts_pos : 0 < (t : ℝ) ^ (s + 1 / 2) := Real.rpow_pos_of_pos ht_pos _
    have hlt : (t : ℝ) ^ (s + 1 / 2) < (n : ℝ) := by
      have hpow := Real.rpow_lt_rpow ht_pos.le h2 (by linarith : 0 < s + 1 / 2)
      have hexp : ((2 : ℝ) / (2 * s + 1)) * (s + 1 / 2) = 1 := by
        field_simp [h2s1_pos.ne']
      rw [← Real.rpow_mul hn_pos.le, hexp, Real.rpow_one] at hpow
      exact hpow
    have hlog_pos : 0 < logRegimeTerm s n t := by
      rw [logRegimeTerm_def]
      have : 0 < Real.log ((n : ℝ) / (t : ℝ) ^ (s + 1 / 2)) :=
        Real.log_pos ((one_lt_div hts_pos).mpr hlt)
      linarith
    exact Real.rpow_nonneg (mul_nonneg ht_pos.le hlog_pos.le) _
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Small-$t$ evaluation of `simplifiedMinimaxRate` when $t \le \log n$. -/
lemma simplifiedMinimaxRate_of_small {s : ℝ} {n t : ℕ} (ht : (t : ℝ) ≤ Real.log (n : ℝ)) :
    simplifiedMinimaxRate s n t = (t : ℝ) ^ (-s) := by
  rw [simplifiedMinimaxRate_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Intermediate-$t$ evaluation of `simplifiedMinimaxRate` when $\log n < t < n^{2/(2s+1)}$. -/
lemma simplifiedMinimaxRate_of_intermediate {s : ℝ} {n t : ℕ}
    (ht_lo : Real.log (n : ℝ) < (t : ℝ)) (ht_hi : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1))) :
    simplifiedMinimaxRate s n t = ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) := by
  rw [simplifiedMinimaxRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lo),
    ite_eq_left_iff.mpr fun h ↦ absurd ht_hi h]

/-- Large-$t$ evaluation of `simplifiedMinimaxRate` when $\log n < t$ and
$t \ge n^{2/(2s+1)}$. -/
lemma simplifiedMinimaxRate_of_large {s : ℝ} {n t : ℕ}
    (ht_lo : Real.log (n : ℝ) < (t : ℝ)) (ht_hi : (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) ≤ (t : ℝ)) :
    simplifiedMinimaxRate s n t = (n : ℝ) ^ (-s / (2 * s + 1)) := by
  rw [simplifiedMinimaxRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lo),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht_hi)]

end ThreeRegimeRate

/-! ### Section 4: Simplified Three-Regime Minimax Rate (Corollary 3) -/

section SimplifiedMinimaxRate

private lemma rpow_neg_ge_of_le_mul {x c y s : ℝ} (hx : 0 < x) (hc : 0 < c) (hy : 0 < y)
    (hs : 0 ≤ s) (hxy : x ≤ c * y) : c ^ (-s) * y ^ (-s) ≤ x ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hs)
  rwa [Real.mul_rpow hc.le hy.le] at h1

private lemma rpow_neg_le_of_mul_le {x c y s : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hs : 0 ≤ s) (hxy : c * y ≤ x) : x ^ (-s) ≤ c ^ (-s) * y ^ (-s) := by
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc hy) hxy (neg_nonpos.mpr hs)
  rwa [Real.mul_rpow hc.le hy.le] at h1

private lemma exists_rpow_le_mul_exp_half (p : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → x ^ p ≤ C * Real.exp (x / 2) := by
  let k : ℕ := Nat.ceil p
  refine ⟨(k.factorial : ℝ) * (2 : ℝ) ^ k, by positivity, fun x hx1 ↦ ?_⟩
  have h1 : x ^ p ≤ x ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil p)
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith) (k + 1)
  have hterm : (x / 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (x / 2) :=
    (Finset.single_le_sum (f := fun i ↦ (x / 2) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hxk : x ^ k ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (x / 2) := by
    have hmul := (div_le_iff₀ hfac_pos).mp hterm
    rw [div_pow] at hmul
    calc x ^ k = x ^ k / (2 : ℝ) ^ k * (2 : ℝ) ^ k := by field_simp
      _ ≤ Real.exp (x / 2) * (k.factorial : ℝ) * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (k.factorial : ℝ) * (2 : ℝ) ^ k * Real.exp (x / 2) := by ring
  exact h1.trans hxk

private lemma logRegimeTerm_properties {s : ℝ} (hs : 0 < s) {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (ht_lo : Real.log (n : ℝ) < (t : ℝ)) (ht_hi : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1))) :
    1 < logRegimeTerm s n t ∧
    logRegimeTerm s n t ≤ 2 * (t : ℝ) ∧
    (t : ℝ) ^ (s + 1 / 2) / (n : ℝ) = Real.exp (1 - logRegimeTerm s n t) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have h2s1 : 0 < 2 * s + 1 := by linarith
  have hts_pos : 0 < (t : ℝ) ^ (s + 1 / 2) := Real.rpow_pos_of_pos ht_pos _
  have hts_lt_n : (t : ℝ) ^ (s + 1 / 2) < (n : ℝ) := by
    have hpow := Real.rpow_lt_rpow ht_pos.le ht_hi (by positivity : 0 < s + 1 / 2)
    have hexp : ((2 : ℝ) / (2 * s + 1)) * (s + 1 / 2) = 1 := by
      field_simp [h2s1.ne']
    rw [← Real.rpow_mul hn_pos.le, hexp, Real.rpow_one] at hpow
    exact hpow
  have hratio_gt1 : 1 < (n : ℝ) / (t : ℝ) ^ (s + 1 / 2) := (one_lt_div hts_pos).mpr hts_lt_n
  have hratio_pos : 0 < (n : ℝ) / (t : ℝ) ^ (s + 1 / 2) := zero_lt_one.trans hratio_gt1
  refine ⟨?_, ?_, ?_⟩
  · rw [logRegimeTerm_def]
    linarith [Real.log_pos hratio_gt1]
  · rw [logRegimeTerm_def]
    have hts_ge1 : 1 ≤ (t : ℝ) ^ (s + 1 / 2) := Real.one_le_rpow ht1 (by positivity)
    have hratio_le_n : (n : ℝ) / (t : ℝ) ^ (s + 1 / 2) ≤ (n : ℝ) :=
      div_le_self hn_pos.le hts_ge1
    have hlog_le : Real.log ((n : ℝ) / (t : ℝ) ^ (s + 1 / 2)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hratio_pos hratio_le_n
    linarith
  · have hexp_sub : 1 - logRegimeTerm s n t = -Real.log ((n : ℝ) / (t : ℝ) ^ (s + 1 / 2)) := by
      rw [logRegimeTerm_def]; ring
    rw [hexp_sub, Real.exp_neg, Real.exp_log hratio_pos, inv_div]

private lemma minimax_term_universal_lower_bound {s ρ c_S u : ℝ} (hs : 0 < s)
    (hρ0 : 0 < ρ) (hc_S : 0 < c_S) {n t m : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hm1 : 1 ≤ m)
    (hm_le_ρt : (m : ℝ) ≤ ρ * (t : ℝ)) (hS_lo : c_S * (m : ℝ) ≤ invEigenSum t m u) :
    ρ ^ (-s) * (t : ℝ) ^ (-s) ≤
      (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) ∧
    min 1 (Real.sqrt c_S) * (n : ℝ) ^ (-s / (2 * s + 1)) ≤
      (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
  have h2s1 : 0 < 2 * s + 1 := by linarith
  constructor
  · have h1 := rpow_neg_ge_of_le_mul hm_pos hρ0 ht_pos hs.le hm_le_ρt
    linarith [Real.sqrt_nonneg (invEigenSum t m u / (n : ℝ))]
  · let x₀ : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * s + 1))
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hn_pos _
    have hx₀_neg_s : x₀ ^ (-s) = (n : ℝ) ^ (-s / (2 * s + 1)) := by
      dsimp only [x₀]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1; ring
    have hr_nn : 0 ≤ (n : ℝ) ^ (-s / (2 * s + 1)) := Real.rpow_nonneg hn_pos.le _
    rcases le_or_gt (m : ℝ) x₀ with hmx | hxm
    · have h1 : (n : ℝ) ^ (-s / (2 * s + 1)) ≤ (m : ℝ) ^ (-s) := by
        rw [← hx₀_neg_s]
        exact Real.rpow_le_rpow_of_nonpos hm_pos hmx (neg_nonpos.mpr hs.le)
      have h2 : min 1 (Real.sqrt c_S) * (n : ℝ) ^ (-s / (2 * s + 1)) ≤ (m : ℝ) ^ (-s) :=
        (mul_le_of_le_one_left hr_nn (min_le_left _ _)).trans h1
      linarith [Real.sqrt_nonneg (invEigenSum t m u / (n : ℝ))]
    · have hdiv_le : c_S * (x₀ / (n : ℝ)) ≤ invEigenSum t m u / (n : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hxm.le hc_S.le).trans hS_lo) hn_pos.le
      have hx₀_div : x₀ / (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / (2 * s + 1) - 1) :=
        (Real.rpow_sub_one hn_pos.ne' _).symm
      have hsqrt_x₀ :
          Real.sqrt (c_S * (x₀ / (n : ℝ))) = Real.sqrt c_S * (n : ℝ) ^ (-s / (2 * s + 1)) := by
        rw [hx₀_div, Real.sqrt_mul hc_S.le,
          Real.sqrt_eq_rpow ((n : ℝ) ^ ((1 : ℝ) / (2 * s + 1) - 1)), ← Real.rpow_mul hn_pos.le]
        congr 2; field_simp [h2s1.ne']; ring
      have h1 : Real.sqrt c_S * (n : ℝ) ^ (-s / (2 * s + 1)) ≤
          Real.sqrt (invEigenSum t m u / (n : ℝ)) := by
        rw [← hsqrt_x₀]; exact Real.sqrt_le_sqrt hdiv_le
      have h2 : min 1 (Real.sqrt c_S) * (n : ℝ) ^ (-s / (2 * s + 1)) ≤
          Real.sqrt (invEigenSum t m u / (n : ℝ)) :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_nn).trans h1
      linarith [Real.rpow_nonneg hm_pos.le (-s)]

private lemma minimax_term_intermediate_lower_bound {s a' c_S u : ℝ} (hs : 0 < s)
    (ha' : 0 < a') (hc_S : 0 < c_S) {n t m : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hm1 : 1 ≤ m)
    (ht_lo : Real.log (n : ℝ) < (t : ℝ)) (ht_hi : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)))
    (hS_lo :
      c_S * (m : ℝ) * Real.exp (a' * ((m : ℝ) ^ 2 / (t : ℝ))) ≤ invEigenSum t m u) :
    min (Real.sqrt (1 / a') ^ (-s)) (Real.sqrt (c_S * Real.sqrt (1 / a'))) *
      ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) ≤
        (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) := by
  let C : ℝ := Real.sqrt (1 / a')
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have ha'C2 : a' * C ^ 2 = 1 := by
    dsimp only [C]; rw [Real.sq_sqrt (by positivity), mul_one_div_cancel ha'.ne']
  change min (C ^ (-s)) (Real.sqrt (c_S * C)) * _ ≤ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm1)
  obtain ⟨hℓ1, _, hts_eq⟩ := logRegimeTerm_properties hs hn ht ht_lo ht_hi
  let ℓ : ℝ := logRegimeTerm s n t
  let L_term : ℝ := (t : ℝ) * ℓ
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ1
  have hL_pos : 0 < L_term := mul_pos ht_pos hℓ_pos
  have hr_nn : 0 ≤ L_term ^ (-s / 2) := Real.rpow_nonneg hL_pos.le _
  rcases le_or_gt (m : ℝ) (C * Real.sqrt L_term) with hm_le | hm_gt
  · have hm_le' : (m : ℝ) ≤ C * L_term ^ ((1 : ℝ) / 2) := by
      rwa [← Real.sqrt_eq_rpow]
    have h1 := rpow_neg_ge_of_le_mul hm_pos hC_pos (Real.rpow_pos_of_pos hL_pos _) hs.le hm_le'
    rw [← Real.rpow_mul hL_pos.le, show ((1 : ℝ) / 2) * (-s) = -s / 2 by ring] at h1
    have h2 : min (C ^ (-s)) (Real.sqrt (c_S * C)) * L_term ^ (-s / 2) ≤ (m : ℝ) ^ (-s) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_nn).trans h1
    linarith [Real.sqrt_nonneg (invEigenSum t m u / (n : ℝ))]
  · have hm_ge_rpow : C * L_term ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact hm_gt.le
    have hsq : C ^ 2 * L_term ≤ (m : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hm_gt.le 2
      rw [mul_pow, Real.sq_sqrt hL_pos.le] at h1
      exact h1
    have hexp_ge : ℓ ≤ a' * ((m : ℝ) ^ 2 / (t : ℝ)) := by
      have hdiv : C ^ 2 * ℓ ≤ (m : ℝ) ^ 2 / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        calc C ^ 2 * ℓ * (t : ℝ) = C ^ 2 * L_term := by dsimp only [L_term]; ring
          _ ≤ (m : ℝ) ^ 2 := hsq
      calc ℓ = a' * C ^ 2 * ℓ := by rw [ha'C2, one_mul]
        _ = a' * (C ^ 2 * ℓ) := by ring
        _ ≤ a' * ((m : ℝ) ^ 2 / (t : ℝ)) := mul_le_mul_of_nonneg_left hdiv ha'.le
    have hS_ge : c_S * C * L_term ^ ((1 : ℝ) / 2) * Real.exp ℓ ≤ invEigenSum t m u := by
      calc c_S * C * L_term ^ ((1 : ℝ) / 2) * Real.exp ℓ
          = c_S * (C * L_term ^ ((1 : ℝ) / 2)) * Real.exp ℓ := by ring
        _ ≤ c_S * (m : ℝ) * Real.exp (a' * ((m : ℝ) ^ 2 / (t : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_ge_rpow hc_S.le)
              (Real.exp_le_exp.mpr hexp_ge) (Real.exp_pos _).le (by positivity)
        _ ≤ invEigenSum t m u := hS_lo
    have hprod_ge : c_S * C ≤ L_term ^ s * (invEigenSum t m u / (n : ℝ)) := by
      have hL_split : L_term ^ s * L_term ^ ((1 : ℝ) / 2) =
          (t : ℝ) ^ (s + 1 / 2) * ℓ ^ (s + 1 / 2) := by
        rw [← Real.rpow_add hL_pos, ← Real.mul_rpow ht_pos.le hℓ_pos.le]
      have hℓ_pow_ge1 : 1 ≤ ℓ ^ (s + 1 / 2) := Real.one_le_rpow hℓ1.le (by positivity)
      have hexp1_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      calc c_S * C = c_S * C * 1 * 1 := by ring
        _ ≤ c_S * C * Real.exp 1 * ℓ ^ (s + 1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1_ge1 (by positivity))
              hℓ_pow_ge1 zero_le_one (by positivity)
        _ = c_S * C * (Real.exp (1 - ℓ) * Real.exp ℓ) * ℓ ^ (s + 1 / 2) := by
            rw [← Real.exp_add, sub_add_cancel]
        _ = c_S * C * ((t : ℝ) ^ (s + 1 / 2) * ℓ ^ (s + 1 / 2)) * Real.exp ℓ / (n : ℝ) := by
            rw [← hts_eq]; dsimp only [ℓ]; ring
        _ = L_term ^ s * (c_S * C * L_term ^ ((1 : ℝ) / 2) * Real.exp ℓ / (n : ℝ)) := by
            rw [← hL_split]; ring
        _ ≤ L_term ^ s * (invEigenSum t m u / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS_ge hn_pos.le)
              (Real.rpow_nonneg hL_pos.le _)
    have hdiv_ge : c_S * C * L_term ^ (-s) ≤ invEigenSum t m u / (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hprod_ge (Real.rpow_nonneg hL_pos.le (-s))
      rw [← mul_assoc (L_term ^ (-s)) (L_term ^ s), ← Real.rpow_add hL_pos, neg_add_cancel,
        Real.rpow_zero, one_mul] at h1
      linarith [show L_term ^ (-s) * (c_S * C) = c_S * C * L_term ^ (-s) by ring]
    have hsqrt_ge : Real.sqrt (c_S * C) * L_term ^ (-s / 2) ≤
        Real.sqrt (invEigenSum t m u / (n : ℝ)) := by
      have h1 := Real.sqrt_le_sqrt hdiv_ge
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L_term ^ (-s)),
        ← Real.rpow_mul hL_pos.le, show (-s) * ((1 : ℝ) / 2) = -s / 2 by ring] at h1
      exact h1
    have h2 : min (C ^ (-s)) (Real.sqrt (c_S * C)) * L_term ^ (-s / 2) ≤
        Real.sqrt (invEigenSum t m u / (n : ℝ)) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_nn).trans hsqrt_ge
    linarith [Real.rpow_nonneg hm_pos.le (-s)]

private lemma admissible_degree_choice_bounds
    {δ : ℝ} {r R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ t : ℕ}
    (h : IsAdmissibleHomoConstants δ r R W₀ c_blk C_blk ρ m₀ t₀) (ht : t₀ ≤ t)
    {γ xTarget : ℝ} (hγ : 0 < γ) (hx : 0 < xTarget) (hγx : γ * xTarget ≤ ρ * (t : ℝ)) :
    let m : ℕ := max m₀ (Nat.floor (γ * xTarget))
    m ∈ admissibleDegreesHomo ρ m₀ t ∧
    (m : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) + γ ^ 2 * (xTarget ^ 2 / (t : ℝ)) := by
  intro m
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  obtain ⟨m', hm'⟩ := nonempty_admissibleDegreesHomo h ht
  have hm₀_mem : m₀ ∈ admissibleDegreesHomo ρ m₀ t :=
    (mem_admissibleDegreesHomo_iff ρ m₀ t m₀).mpr
      ⟨le_rfl, (le_of_mem_admissibleDegreesHomo hm').trans
        ((mem_admissibleDegreesHomo_iff ρ m₀ t m').mp hm').2⟩
  have hm_mem : m ∈ admissibleDegreesHomo ρ m₀ t :=
    (mem_admissibleDegreesHomo_iff ρ m₀ t m).mpr
      ⟨le_max_left _ _, max_le ((mem_admissibleDegreesHomo_iff ρ m₀ t m₀).mp hm₀_mem).2
        (Nat.floor_mono hγx)⟩
  refine ⟨hm_mem, ?_⟩
  rcases le_total m₀ (Nat.floor (γ * xTarget)) with hle | hge
  · have hm_eq : m = Nat.floor (γ * xTarget) := max_eq_right hle
    have hm_le : (m : ℝ) ≤ γ * xTarget := by
      rw [hm_eq]; exact Nat.floor_le (by positivity)
    have hsq : (m : ℝ) ^ 2 ≤ γ ^ 2 * xTarget ^ 2 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      rwa [mul_pow] at h1
    have hdiv : (m : ℝ) ^ 2 / (t : ℝ) ≤ γ ^ 2 * (xTarget ^ 2 / (t : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsq ht_pos.le
    linarith [mul_nonneg h.hρ.1.le (Nat.cast_nonneg (α := ℝ) m₀)]
  · have hm_eq : m = m₀ := max_eq_left hge
    have hm₀_le_ρt : (m₀ : ℝ) ≤ ρ * (t : ℝ) :=
      cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm₀_mem
    have hsq : (m : ℝ) ^ 2 ≤ ρ * (m₀ : ℝ) * (t : ℝ) := by
      rw [hm_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
    have hdiv : (m : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) :=
      (div_le_iff₀ ht_pos).mpr hsq
    linarith [mul_nonneg (sq_nonneg γ) (div_nonneg (sq_nonneg xTarget) ht_pos.le)]

private lemma small_regime_upper_bound {s C_S γ b ρ u : ℝ} (hs : 0 < s)
    (hC_S : 0 < C_S) (hγ : 0 < γ) (hb : 0 < b) (hbγ : b * γ ^ 2 ≤ 1 / 2)
    {R W₀ : ℕ} {c_blk C_blk : ℝ} {m₀ t₀ : ℕ} {δ : ℝ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    (hγρ : γ ≤ ρ / 2)
    (hS_ub : ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      invEigenSum t m u ≤ C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ, t₀ ≤ t → (t : ℝ) ≤ Real.log (n : ℝ) →
      ∃ m ∈ admissibleDegreesHomo ρ m₀ t,
        (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤ C * (t : ℝ) ^ (-s) := by
  obtain ⟨C_exp, hC_exp, hExp⟩ := exists_rpow_le_mul_exp_half (2 * s + 1)
  have hm₀_ge4 : 4 ≤ m₀ := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀_ge4_r : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
  let c₁ : ℝ := min (γ / 2) (γ / (m₀ : ℝ))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  let C_var : ℝ := C_S * ((m₀ : ℝ) + γ) * Real.exp (b * ρ * (m₀ : ℝ)) * C_exp
  have hC_var_pos : 0 < C_var := by positivity
  refine ⟨c₁ ^ (-s) + Real.sqrt C_var, by positivity, fun n hn t ht ht_small ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht1_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1_r
  have hγt_le : γ * (t : ℝ) ≤ ρ * (t : ℝ) := by
    have : γ ≤ ρ := by linarith [h.hρ.1]
    exact mul_le_mul_of_nonneg_right this ht_pos.le
  obtain ⟨hm_mem, hquad⟩ := admissible_degree_choice_bounds h ht hγ ht_pos hγt_le
  let m : ℕ := max m₀ (Nat.floor (γ * (t : ℝ)))
  refine ⟨m, hm_mem, ?_⟩
  have hm_ge_c₁t : c₁ * (t : ℝ) ≤ (m : ℝ) := by
    rcases le_total (m₀ : ℝ) (γ * (t : ℝ)) with hle | hge
    · have hfl : (γ / 2) * (t : ℝ) ≤ (Nat.floor (γ * (t : ℝ)) : ℝ) := by
        have := Nat.sub_one_lt_floor (γ * (t : ℝ))
        linarith
      calc c₁ * (t : ℝ) ≤ (γ / 2) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le
        _ ≤ (Nat.floor (γ * (t : ℝ)) : ℝ) := hfl
        _ ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    · have hm₀_le_m : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hdiv : (γ / (m₀ : ℝ)) * (t : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hm₀_pos]; exact hge
      calc c₁ * (t : ℝ) ≤ (γ / (m₀ : ℝ)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) ht_pos.le
        _ ≤ 1 := hdiv
        _ ≤ (m₀ : ℝ) := by linarith
        _ ≤ (m : ℝ) := hm₀_le_m
  have hm_le_sum : (m : ℝ) ≤ ((m₀ : ℝ) + γ) * (t : ℝ) := by
    have hfl : (Nat.floor (γ * (t : ℝ)) : ℝ) ≤ γ * (t : ℝ) := Nat.floor_le (by positivity)
    have hmax : (m : ℝ) ≤ max (m₀ : ℝ) (γ * (t : ℝ)) := by
      rcases le_total m₀ (Nat.floor (γ * (t : ℝ))) with hle | hge
      · rw [show m = Nat.floor (γ * (t : ℝ)) from max_eq_right hle]
        exact hfl.trans (le_max_right _ _)
      · rw [show m = m₀ from max_eq_left hge]
        exact le_max_left _ _
    have hm₀_t : (m₀ : ℝ) ≤ ((m₀ : ℝ) + γ) * (t : ℝ) := by
      have : (m₀ : ℝ) ≤ (m₀ : ℝ) * (t : ℝ) := le_mul_of_one_le_right hm₀_pos.le ht1_r
      nlinarith
    have hγ_t : γ * (t : ℝ) ≤ ((m₀ : ℝ) + γ) * (t : ℝ) := by nlinarith
    exact hmax.trans (max_le hm₀_t hγ_t)
  have hbias : (m : ℝ) ^ (-s) ≤ c₁ ^ (-s) * (t : ℝ) ^ (-s) :=
    rpow_neg_le_of_mul_le hc₁_pos ht_pos hs.le hm_ge_c₁t
  have hexp_n : ((n : ℝ))⁻¹ ≤ Real.exp (-(t : ℝ)) := by
    have h1 : Real.exp (t : ℝ) ≤ (n : ℝ) := (Real.exp_le_exp.mpr ht_small).trans_eq
      (Real.exp_log hn_pos)
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h1
  have hquad' : (m : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) + γ ^ 2 * (t : ℝ) := by
    have hsq_div : (t : ℝ) ^ 2 / (t : ℝ) = (t : ℝ) := by field_simp [ht_pos.ne']
    rwa [hsq_div] at hquad
  have hS_div_n : invEigenSum t m u / (n : ℝ) ≤ C_var * (t : ℝ) ^ (-2 * s) := by
    have hexp_split :
        Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2 * (t : ℝ))) * Real.exp (-(t : ℝ)) =
          Real.exp (b * ρ * (m₀ : ℝ)) * Real.exp (-(1 - b * γ ^ 2) * (t : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-(1 - b * γ ^ 2) * (t : ℝ)) ≤ Real.exp (-((t : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hpoly : (t : ℝ) * Real.exp (-((t : ℝ) / 2)) ≤ C_exp * (t : ℝ) ^ (-2 * s) := by
      have h1 := hExp (t : ℝ) ht1_r
      rw [Real.exp_neg]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos ((t : ℝ) / 2)).le))
        (Real.rpow_nonneg ht_pos.le (-2 * s))
      rw [mul_assoc C_exp, mul_inv_cancel₀ (Real.exp_pos ((t : ℝ) / 2)).ne', mul_one,
        mul_right_comm ((t : ℝ) ^ (2 * s + 1)), ← Real.rpow_add ht_pos,
        show 2 * s + 1 + -2 * s = 1 by ring, Real.rpow_one] at h2
      exact h2
    calc invEigenSum t m u / (n : ℝ)
        ≤ (C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) * ((n : ℝ))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hS_ub t ht m hm_mem) (by positivity)
      _ ≤ (C_S * (((m₀ : ℝ) + γ) * (t : ℝ)) *
            Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2 * (t : ℝ)))) * Real.exp (-(t : ℝ)) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hm_le_sum hC_S.le)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hquad' hb.le))
              (Real.exp_pos _).le (by positivity))
            hexp_n (by positivity) (by positivity)
      _ = C_S * ((m₀ : ℝ) + γ) * Real.exp (b * ρ * (m₀ : ℝ)) *
            ((t : ℝ) * Real.exp (-(1 - b * γ ^ 2) * (t : ℝ))) := by
          rw [mul_assoc (C_S * (((m₀ : ℝ) + γ) * (t : ℝ))), hexp_split]; ring
      _ ≤ C_S * ((m₀ : ℝ) + γ) * Real.exp (b * ρ * (m₀ : ℝ)) *
            (C_exp * (t : ℝ) ^ (-2 * s)) :=
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hexp_half ht_pos.le).trans hpoly) (by positivity)
      _ = C_var * (t : ℝ) ^ (-2 * s) := by dsimp only [C_var]; ring
  have hvar : Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤ Real.sqrt C_var * (t : ℝ) ^ (-s) := by
    have h1 := Real.sqrt_le_sqrt hS_div_n
    rw [Real.sqrt_mul hC_var_pos.le, Real.sqrt_eq_rpow ((t : ℝ) ^ (-2 * s)),
      ← Real.rpow_mul ht_pos.le, show (-2 * s) * ((1 : ℝ) / 2) = -s by ring] at h1
    exact h1
  calc (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))
      ≤ c₁ ^ (-s) * (t : ℝ) ^ (-s) + Real.sqrt C_var * (t : ℝ) ^ (-s) := add_le_add hbias hvar
    _ = (c₁ ^ (-s) + Real.sqrt C_var) * (t : ℝ) ^ (-s) := by ring

private lemma large_regime_upper_bound {s C_S γ b ρ u : ℝ} (hs : 0 < s)
    (hC_S : 0 < C_S) (hγ : 0 < γ) (hb : 0 < b)
    {R W₀ : ℕ} {c_blk C_blk : ℝ} {m₀ t₀ : ℕ} {δ : ℝ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    (hγρ : γ ≤ ρ / 2)
    (hS_ub : ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      invEigenSum t m u ≤ C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) :
    ∃ (C : ℝ) (N_large : ℕ), 0 < C ∧ 1 ≤ N_large ∧
      ∀ n : ℕ, N_large ≤ n → ∀ t : ℕ, t₀ ≤ t →
        (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) ≤ (t : ℝ) →
        ∃ m ∈ admissibleDegreesHomo ρ m₀ t,
          (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤
            C * (n : ℝ) ^ (-s / (2 * s + 1)) := by
  have hm₀_ge4 : 4 ≤ m₀ := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hm₀_ge4_r : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
  have h2s1 : 0 < 2 * s + 1 := by linarith
  let N_large : ℕ := max 1 (Nat.ceil (((m₀ : ℝ) / γ) ^ (2 * s + 1)) + 1)
  let C_var : ℝ := C_S * γ * Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2))
  refine ⟨(γ / 2) ^ (-s) + Real.sqrt C_var, N_large, by positivity, le_max_left _ _,
    fun n hn t ht ht_large ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1_r
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  let xTarget : ℝ := (n : ℝ) ^ ((1 : ℝ) / (2 * s + 1))
  have hx_pos : 0 < xTarget := Real.rpow_pos_of_pos hn_pos _
  have hx_ge1 : 1 ≤ xTarget := Real.one_le_rpow hn1_r (by positivity)
  have hx_sq : xTarget ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) := by
    dsimp only [xTarget]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have hx_sq_le_t : xTarget ^ 2 ≤ (t : ℝ) := hx_sq.symm ▸ ht_large
  have hγx_le_ρt : γ * xTarget ≤ ρ * (t : ℝ) := by
    have hx_le_x2 : xTarget ≤ xTarget ^ 2 := by nlinarith
    have hγ_le_ρ : γ ≤ ρ := by linarith [h.hρ.1]
    exact mul_le_mul hγ_le_ρ (hx_le_x2.trans hx_sq_le_t) hx_pos.le h.hρ.1.le
  have hm₀_le_γx : (m₀ : ℝ) ≤ γ * xTarget := by
    have hceil : ((m₀ : ℝ) / γ) ^ (2 * s + 1) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (((m₀ : ℝ) / γ) ^ (2 * s + 1)) ≤ n := by
        have := (le_max_right 1 _).trans hn; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow := Real.rpow_le_rpow (by positivity) hceil
      (show 0 ≤ (1 : ℝ) / (2 * s + 1) by positivity)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2s1.ne', Real.rpow_one] at hpow
    exact ((div_le_iff₀ hγ).mp hpow).trans_eq (mul_comm _ _)
  obtain ⟨hm_mem, hquad⟩ := admissible_degree_choice_bounds h ht hγ hx_pos hγx_le_ρt
  let m : ℕ := max m₀ (Nat.floor (γ * xTarget))
  refine ⟨m, hm_mem, ?_⟩
  have hm_eq : m = Nat.floor (γ * xTarget) := max_eq_right (Nat.le_floor hm₀_le_γx)
  have hm_le_γx : (m : ℝ) ≤ γ * xTarget := by
    rw [hm_eq]; exact Nat.floor_le (by positivity)
  have hm_ge_half : (γ / 2) * xTarget ≤ (m : ℝ) := by
    rw [hm_eq]
    have := Nat.sub_one_lt_floor (γ * xTarget)
    linarith
  have hbias : (m : ℝ) ^ (-s) ≤ (γ / 2) ^ (-s) * (n : ℝ) ^ (-s / (2 * s + 1)) := by
    have h1 := rpow_neg_le_of_mul_le (half_pos hγ) hx_pos hs.le hm_ge_half
    have hx_rpow : xTarget ^ (-s) = (n : ℝ) ^ (-s / (2 * s + 1)) := by
      dsimp only [xTarget]
      rw [← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rwa [hx_rpow] at h1
  have hquad' : (m : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) + γ ^ 2 := by
    have hdiv1 : xTarget ^ 2 / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr hx_sq_le_t
    nlinarith [sq_nonneg γ]
  have hS_div_n : invEigenSum t m u / (n : ℝ) ≤ C_var * (n : ℝ) ^ (-2 * s / (2 * s + 1)) := by
    have hxn : xTarget / (n : ℝ) = (n : ℝ) ^ (-2 * s / (2 * s + 1)) := by
      dsimp only [xTarget]
      rw [← Real.rpow_sub_one hn_pos.ne']
      congr 1; field_simp [h2s1.ne']; ring
    calc invEigenSum t m u / (n : ℝ)
        ≤ (C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (hS_ub t ht m hm_mem) hn_pos.le
      _ ≤ (C_S * (γ * xTarget) * Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2))) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hm_le_γx hC_S.le)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hquad' hb.le))
              (Real.exp_pos _).le (by positivity))
            hn_pos.le
      _ = C_var * (xTarget / (n : ℝ)) := by dsimp only [C_var]; ring
      _ = C_var * (n : ℝ) ^ (-2 * s / (2 * s + 1)) := by rw [hxn]
  have hvar :
      Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤
        Real.sqrt C_var * (n : ℝ) ^ (-s / (2 * s + 1)) := by
    have h1 := Real.sqrt_le_sqrt hS_div_n
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((n : ℝ) ^ (-2 * s / (2 * s + 1))),
      ← Real.rpow_mul hn_pos.le,
      show (-2 * s / (2 * s + 1)) * ((1 : ℝ) / 2) = -s / (2 * s + 1) by ring] at h1
    exact h1
  calc (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))
      ≤ (γ / 2) ^ (-s) * (n : ℝ) ^ (-s / (2 * s + 1)) +
          Real.sqrt C_var * (n : ℝ) ^ (-s / (2 * s + 1)) := add_le_add hbias hvar
    _ = ((γ / 2) ^ (-s) + Real.sqrt C_var) * (n : ℝ) ^ (-s / (2 * s + 1)) := by ring

private lemma intermediate_regime_upper_bound {s C_S γ b ρ u : ℝ} (hs : 0 < s)
    (hC_S : 0 < C_S) (hγ : 0 < γ) (hb : 0 < b) (hbγ : b * γ ^ 2 ≤ 1 / 2)
    {R W₀ : ℕ} {c_blk C_blk : ℝ} {m₀ t₀ : ℕ} {δ : ℝ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    (hγρ : γ ≤ ρ / 2)
    (hS_ub : ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      invEigenSum t m u ≤ C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) :
    ∃ (C : ℝ) (N_int : ℕ), 0 < C ∧ 1 ≤ N_int ∧
      ∀ n : ℕ, N_int ≤ n → ∀ t : ℕ, t₀ ≤ t →
        Real.log (n : ℝ) < (t : ℝ) → (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1)) →
        ∃ m ∈ admissibleDegreesHomo ρ m₀ t,
          (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤
            C * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) := by
  obtain ⟨C_exp, hC_exp, hExp⟩ := exists_rpow_le_mul_exp_half (s + 1 / 2)
  have hm₀_ge4 : 4 ≤ m₀ := by
    have := h.hW₀; have := (le_max_left _ _).trans h.hm₀; omega
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀_ge4_r : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
  let N_int : ℕ := max 3 (Nat.ceil (Real.exp (((m₀ : ℝ) / γ) ^ 2)) + 1)
  let C_var : ℝ := C_S * γ * Real.exp (b * ρ * (m₀ : ℝ) + 1) * C_exp
  refine ⟨(γ / 2) ^ (-s) + Real.sqrt C_var, N_int, by positivity, by omega,
    fun n hn t ht ht_lo ht_hi ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one ht1)
  obtain ⟨hℓ1, hℓ2t, hts_eq⟩ := logRegimeTerm_properties hs hn1 ht1 ht_lo ht_hi
  let ℓ : ℝ := logRegimeTerm s n t
  let L_term : ℝ := (t : ℝ) * ℓ
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ1
  have hL_pos : 0 < L_term := mul_pos ht_pos hℓ_pos
  let xTarget : ℝ := Real.sqrt L_term
  have hx_pos : 0 < xTarget := Real.sqrt_pos.mpr hL_pos
  have hx_sq : xTarget ^ 2 = L_term := Real.sq_sqrt hL_pos.le
  have hγx_le_ρt : γ * xTarget ≤ ρ * (t : ℝ) := by
    have hL_le : L_term ≤ 2 * (t : ℝ) ^ 2 := by
      dsimp only [L_term, ℓ]; nlinarith
    have hx_le : xTarget ≤ Real.sqrt 2 * (t : ℝ) := by
      calc xTarget = Real.sqrt L_term := rfl
        _ ≤ Real.sqrt (2 * (t : ℝ) ^ 2) := Real.sqrt_le_sqrt hL_le
        _ = Real.sqrt 2 * (t : ℝ) := by
            rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq ht_pos.le]
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]; norm_num
    calc γ * xTarget ≤ (ρ / 2) * (Real.sqrt 2 * (t : ℝ)) :=
          mul_le_mul hγρ hx_le hx_pos.le (div_nonneg h.hρ.1.le zero_le_two)
      _ ≤ (ρ / 2) * (2 * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqrt2_le2 ht_pos.le) (div_nonneg h.hρ.1.le zero_le_two)
      _ = ρ * (t : ℝ) := by ring
  have hm₀_le_γx : (m₀ : ℝ) ≤ γ * xTarget := by
    have hexp_le : Real.exp (((m₀ : ℝ) / γ) ^ 2) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (((m₀ : ℝ) / γ) ^ 2)) ≤ n := by
        have := (le_max_right 3 _).trans hn; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_ge : ((m₀ : ℝ) / γ) ^ 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (((m₀ : ℝ) / γ) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hsq_le : ((m₀ : ℝ) / γ) ^ 2 ≤ L_term := by
      have hlog_le_L : Real.log (n : ℝ) ≤ L_term := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
        dsimp only [L_term, ℓ]; nlinarith
      exact hlog_ge.trans hlog_le_L
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (div_nonneg hm₀_pos.le hγ.le)] at h1
    exact ((div_le_iff₀ hγ).mp h1).trans_eq (mul_comm _ _)
  obtain ⟨hm_mem, hquad⟩ := admissible_degree_choice_bounds h ht hγ hx_pos hγx_le_ρt
  let m : ℕ := max m₀ (Nat.floor (γ * xTarget))
  refine ⟨m, hm_mem, ?_⟩
  have hm_eq : m = Nat.floor (γ * xTarget) := max_eq_right (Nat.le_floor hm₀_le_γx)
  have hm_le_γx : (m : ℝ) ≤ γ * xTarget := by
    rw [hm_eq]; exact Nat.floor_le (by positivity)
  have hm_ge_half : (γ / 2) * xTarget ≤ (m : ℝ) := by
    rw [hm_eq]
    have := Nat.sub_one_lt_floor (γ * xTarget)
    linarith
  have hbias : (m : ℝ) ^ (-s) ≤ (γ / 2) ^ (-s) * L_term ^ (-s / 2) := by
    have h1 := rpow_neg_le_of_mul_le (half_pos hγ) hx_pos hs.le hm_ge_half
    have hx_rpow : xTarget ^ (-s) = L_term ^ (-s / 2) := by
      dsimp only [xTarget]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
      congr 1; ring
    rwa [hx_rpow] at h1
  have hquad' : (m : ℝ) ^ 2 / (t : ℝ) ≤ ρ * (m₀ : ℝ) + γ ^ 2 * ℓ := by
    have hdiv : xTarget ^ 2 / (t : ℝ) = ℓ := by
      rw [hx_sq]; dsimp only [L_term]; field_simp [ht_pos.ne']
    rwa [hdiv] at hquad
  have hS_div_n : invEigenSum t m u / (n : ℝ) ≤ C_var * L_term ^ (-s) := by
    have hprod_ub : L_term ^ s * (invEigenSum t m u / (n : ℝ)) ≤ C_var := by
      have hL_split : L_term ^ s * xTarget = (t : ℝ) ^ (s + 1 / 2) * ℓ ^ (s + 1 / 2) := by
        dsimp only [xTarget]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos, ← Real.mul_rpow ht_pos.le hℓ_pos.le]
      have hexp_half : Real.exp (-(1 - b * γ ^ 2) * ℓ) ≤ Real.exp (-(ℓ / 2)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      have hpoly : ℓ ^ (s + 1 / 2) * Real.exp (-(ℓ / 2)) ≤ C_exp := by
        have h1 := hExp ℓ hℓ1.le
        rw [Real.exp_neg]
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos (ℓ / 2)).le)
        rwa [mul_assoc C_exp, mul_inv_cancel₀ (Real.exp_pos (ℓ / 2)).ne', mul_one] at h2
      calc L_term ^ s * (invEigenSum t m u / (n : ℝ))
          ≤ L_term ^ s * ((C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ)))) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hS_ub t ht m hm_mem) hn_pos.le)
              (Real.rpow_nonneg hL_pos.le _)
        _ ≤ L_term ^ s * ((C_S * (γ * xTarget) *
              Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2 * ℓ))) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hm_le_γx hC_S.le)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hquad' hb.le))
                  (Real.exp_pos _).le (by positivity))
                hn_pos.le)
              (Real.rpow_nonneg hL_pos.le _)
        _ = C_S * γ * Real.exp (b * ρ * (m₀ : ℝ)) *
              ((t : ℝ) ^ (s + 1 / 2) / (n : ℝ)) *
              (ℓ ^ (s + 1 / 2) * Real.exp (b * γ ^ 2 * ℓ)) := by
            have h1 : L_term ^ s * ((C_S * (γ * xTarget) *
                  Real.exp (b * (ρ * (m₀ : ℝ) + γ ^ 2 * ℓ))) / (n : ℝ)) =
                C_S * γ * (L_term ^ s * xTarget) / (n : ℝ) *
                  (Real.exp (b * ρ * (m₀ : ℝ)) * Real.exp (b * γ ^ 2 * ℓ)) := by
              rw [show b * (ρ * (m₀ : ℝ) + γ ^ 2 * ℓ) = b * ρ * (m₀ : ℝ) + b * γ ^ 2 * ℓ by ring,
                Real.exp_add]; ring
            rw [h1, hL_split]; ring
        _ = C_S * γ * Real.exp (b * ρ * (m₀ : ℝ) + 1) *
              (ℓ ^ (s + 1 / 2) * Real.exp (-(1 - b * γ ^ 2) * ℓ)) := by
            rw [hts_eq]
            dsimp only [ℓ]
            have hexp_comb :
                Real.exp (b * ρ * (m₀ : ℝ)) * Real.exp (1 - logRegimeTerm s n t) *
                  Real.exp (b * γ ^ 2 * logRegimeTerm s n t) =
                Real.exp (b * ρ * (m₀ : ℝ) + 1) *
                  Real.exp (-(1 - b * γ ^ 2) * logRegimeTerm s n t) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc C_S * γ * Real.exp (b * ρ * (m₀ : ℝ)) *
                  Real.exp (1 - logRegimeTerm s n t) *
                  (logRegimeTerm s n t ^ (s + 1 / 2) * Real.exp (b * γ ^ 2 * logRegimeTerm s n t))
                = C_S * γ * (Real.exp (b * ρ * (m₀ : ℝ)) * Real.exp (1 - logRegimeTerm s n t) *
                    Real.exp (b * γ ^ 2 * logRegimeTerm s n t)) *
                    logRegimeTerm s n t ^ (s + 1 / 2) := by ring
              _ = C_S * γ * Real.exp (b * ρ * (m₀ : ℝ) + 1) *
                    (logRegimeTerm s n t ^ (s + 1 / 2) *
                      Real.exp (-(1 - b * γ ^ 2) * logRegimeTerm s n t)) := by
                  rw [hexp_comb]; ring
        _ ≤ C_S * γ * Real.exp (b * ρ * (m₀ : ℝ) + 1) * C_exp :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hexp_half (by positivity)).trans hpoly)
              (by positivity)
        _ = C_var := rfl
    have h1 := mul_le_mul_of_nonneg_left hprod_ub (Real.rpow_nonneg hL_pos.le (-s))
    rw [← mul_assoc, ← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero, one_mul] at h1
    rwa [mul_comm (L_term ^ (-s))] at h1
  have hvar : Real.sqrt (invEigenSum t m u / (n : ℝ)) ≤ Real.sqrt C_var * L_term ^ (-s / 2) := by
    have h1 := Real.sqrt_le_sqrt hS_div_n
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L_term ^ (-s)),
      ← Real.rpow_mul hL_pos.le, show (-s) * ((1 : ℝ) / 2) = -s / 2 by ring] at h1
    exact h1
  calc (m : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m u / (n : ℝ))
      ≤ (γ / 2) ^ (-s) * L_term ^ (-s / 2) + Real.sqrt C_var * L_term ^ (-s / 2) :=
        add_le_add hbias hvar
    _ = ((γ / 2) ^ (-s) + Real.sqrt C_var) * L_term ^ (-s / 2) := by ring

/-- **Corollary 3**: under Assumption 1 and
$L, p_{\max} > 1$, for all sufficiently large $n$ and all $t \ge t_0$,
$\mathcal{R}_{n,t} \asymp \mathrm{simplifiedMinimaxRate}(s, n, t)$ across all three trial
regimes $t \le \log n$, $\log n < t < n^{2/(2s+1)}$, and $t \ge n^{2/(2s+1)}$. -/
theorem simplified_minimax_rate {s : ℝ} (hs : 0 < s)
    {δ : ℝ} {R W₀ : ℕ} {c_blk C_blk ρ : ℝ} {m₀ t₀ : ℕ}
    (h : IsAdmissibleHomoConstants δ (Real.holderIntPart s) R W₀ c_blk C_blk ρ m₀ t₀)
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ (c_lb C_ub : ℝ) (N₀ : ℕ), 0 < c_lb ∧ 0 < C_ub ∧ 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ t : ℕ, t₀ ≤ t →
        c_lb * simplifiedMinimaxRate s n t ≤ minimaxRisk n t s L pMax u ∧
        minimaxRisk n t s L pMax u ≤ C_ub * simplifiedMinimaxRate s n t := by
  obtain ⟨c_rate, C_rate, hc_rate, hC_rate, hrate⟩ := minimax_rate hs h hu hL hpMax
  obtain ⟨c_S, C_S, hc_S, hC_S, hS⟩ := invEigenSum_two_sided_bounds h
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h.hρ.2
  have h1ρ_add : 0 < 1 + ρ := by linarith [h.hρ.1]
  let a' : ℝ := (1 - ρ) / (4 * (1 + ρ))
  let b : ℝ := 2 / (1 - ρ)
  have ha'_pos : 0 < a' := by dsimp only [a']; positivity
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let γ : ℝ := min (ρ / 2) (Real.sqrt (1 / (2 * b)))
  have hγ_pos : 0 < γ := lt_min (half_pos h.hρ.1) (Real.sqrt_pos.mpr (by positivity))
  have hγρ : γ ≤ ρ / 2 := min_le_left _ _
  have hbγ : b * γ ^ 2 ≤ 1 / 2 := by
    have hγ_le : γ ≤ Real.sqrt (1 / (2 * b)) := min_le_right _ _
    have hsq : γ ^ 2 ≤ 1 / (2 * b) := by
      have h1 := pow_le_pow_left₀ hγ_pos.le hγ_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    calc b * γ ^ 2 ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_left hsq hb_pos.le
      _ = 1 / 2 := by field_simp [hb_pos.ne']
  have hS_ub_all : ∀ t : ℕ, t₀ ≤ t → ∀ m ∈ admissibleDegreesHomo ρ m₀ t,
      invEigenSum t m u ≤ C_S * (m : ℝ) * Real.exp (b * ((m : ℝ) ^ 2 / (t : ℝ))) :=
    fun t ht m hm ↦ (hS t ht m hm u hu).2
  obtain ⟨C_sm, hC_sm, hsm_ub⟩ :=
    small_regime_upper_bound hs hC_S hγ_pos hb_pos hbγ h hγρ hS_ub_all
  obtain ⟨C_lg, N_lg, hC_lg, hN_lg, hlg_ub⟩ :=
    large_regime_upper_bound hs hC_S hγ_pos hb_pos h hγρ hS_ub_all
  obtain ⟨C_in, N_in, hC_in, hN_in, hin_ub⟩ :=
    intermediate_regime_upper_bound hs hC_S hγ_pos hb_pos hbγ h hγρ hS_ub_all
  let c_int_min : ℝ := min (Real.sqrt (1 / a') ^ (-s)) (Real.sqrt (c_S * Real.sqrt (1 / a')))
  have hc_int_pos : 0 < c_int_min :=
    lt_min (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _)
      (Real.sqrt_pos.mpr (mul_pos hc_S (Real.sqrt_pos.mpr (by positivity))))
  let c_lb : ℝ := c_rate * min (ρ ^ (-s)) (min (min 1 (Real.sqrt c_S)) c_int_min)
  let C_ub : ℝ := C_rate * max C_sm (max C_lg C_in)
  let N₀ : ℕ := max N_lg N_in
  refine ⟨c_lb, C_ub, N₀,
    mul_pos hc_rate (lt_min (Real.rpow_pos_of_pos h.hρ.1 _)
      (lt_min (lt_min zero_lt_one (Real.sqrt_pos.mpr hc_S)) hc_int_pos)),
    mul_pos hC_rate (lt_of_lt_of_le hC_sm (le_max_left _ _)),
    hN_lg.trans (le_max_left _ _), fun n hn t ht ↦ ?_⟩
  have hn1 : 1 ≤ n := hN_lg.trans ((le_max_left _ _).trans hn)
  have ht1 : 1 ≤ t := one_le_of_ge_t₀ h ht
  obtain ⟨hub_all, m_lb, hm_lb_mem, hlb_m⟩ := hrate n hn1 t ht
  have hm_lb1 : 1 ≤ m_lb := one_le_of_mem_admissibleDegreesHomo h hm_lb_mem
  have hm_lb_ρt : (m_lb : ℝ) ≤ ρ * (t : ℝ) :=
    cast_le_mul_of_mem_admissibleDegreesHomo h.hρ.1.le hm_lb_mem
  have hS_lb_full := (hS t ht m_lb hm_lb_mem u hu).1
  have hS_lb_lin : c_S * (m_lb : ℝ) ≤ invEigenSum t m_lb u := by
    have hexp1 : 1 ≤ Real.exp (a' * ((m_lb : ℝ) ^ 2 / (t : ℝ))) :=
      Real.one_le_exp (by positivity)
    calc c_S * (m_lb : ℝ) = c_S * (m_lb : ℝ) * 1 := by ring
      _ ≤ c_S * (m_lb : ℝ) * Real.exp (a' * ((m_lb : ℝ) ^ 2 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ invEigenSum t m_lb u := hS_lb_full
  have huniv := minimax_term_universal_lower_bound hs h.hρ.1 hc_S hn1 ht1 hm_lb1 hm_lb_ρt hS_lb_lin
  by_cases h_small : (t : ℝ) ≤ Real.log (n : ℝ)
  · rw [simplifiedMinimaxRate_of_small h_small]
    constructor
    · calc c_lb * (t : ℝ) ^ (-s)
          ≤ c_rate * (ρ ^ (-s) * (t : ℝ) ^ (-s)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_rate.le)
              (Real.rpow_nonneg (Nat.cast_nonneg t) _)
        _ ≤ c_rate * ((m_lb : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_lb u / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left huniv.1 hc_rate.le
        _ ≤ minimaxRisk n t s L pMax u := hlb_m
    · obtain ⟨m_ub, hm_ub_mem, hub_m⟩ := hsm_ub n hn1 t ht h_small
      calc minimaxRisk n t s L pMax u
          ≤ C_rate * ((m_ub : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_ub u / (n : ℝ))) :=
            hub_all m_ub hm_ub_mem
        _ ≤ C_rate * (C_sm * (t : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_left hub_m hC_rate.le
        _ ≤ C_ub * (t : ℝ) ^ (-s) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_rate.le)
              (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  · push Not at h_small
    by_cases h_inter : (t : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (2 * s + 1))
    · rw [simplifiedMinimaxRate_of_intermediate h_small h_inter]
      have hint_lb : c_int_min * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) ≤
          (m_lb : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_lb u / (n : ℝ)) :=
        minimax_term_intermediate_lower_bound
          hs ha'_pos hc_S hn1 ht1 hm_lb1 h_small h_inter hS_lb_full
      have hr_nn : 0 ≤ ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) :=
        Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg t)
          (zero_le_one.trans (logRegimeTerm_properties hs hn1 ht1 h_small h_inter).1.le)) _
      constructor
      · calc c_lb * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2)
            ≤ c_rate * (c_int_min * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((min_le_right _ _).trans (min_le_right _ _)) hc_rate.le) hr_nn
          _ ≤ c_rate * ((m_lb : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_lb u / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hint_lb hc_rate.le
          _ ≤ minimaxRisk n t s L pMax u := hlb_m
      · obtain ⟨m_ub, hm_ub_mem, hub_m⟩ :=
          hin_ub n ((le_max_right _ _).trans hn) t ht h_small h_inter
        calc minimaxRisk n t s L pMax u
            ≤ C_rate * ((m_ub : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_ub u / (n : ℝ))) :=
              hub_all m_ub hm_ub_mem
          _ ≤ C_rate * (C_in * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2)) :=
              mul_le_mul_of_nonneg_left hub_m hC_rate.le
          _ ≤ C_ub * ((t : ℝ) * logRegimeTerm s n t) ^ (-s / 2) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((le_max_right _ _).trans (le_max_right _ _)) hC_rate.le) hr_nn
    · push Not at h_inter
      rw [simplifiedMinimaxRate_of_large h_small h_inter]
      have hr_nn : 0 ≤ (n : ℝ) ^ (-s / (2 * s + 1)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      constructor
      · calc c_lb * (n : ℝ) ^ (-s / (2 * s + 1))
            ≤ c_rate * (min 1 (Real.sqrt c_S) * (n : ℝ) ^ (-s / (2 * s + 1))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((min_le_right _ _).trans (min_le_left _ _)) hc_rate.le) hr_nn
          _ ≤ c_rate * ((m_lb : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_lb u / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left huniv.2 hc_rate.le
          _ ≤ minimaxRisk n t s L pMax u := hlb_m
      · obtain ⟨m_ub, hm_ub_mem, hub_m⟩ :=
          hlg_ub n ((le_max_left _ _).trans hn) t ht h_inter
        calc minimaxRisk n t s L pMax u
            ≤ C_rate * ((m_ub : ℝ) ^ (-s) + Real.sqrt (invEigenSum t m_ub u / (n : ℝ))) :=
              hub_all m_ub hm_ub_mem
          _ ≤ C_rate * (C_lg * (n : ℝ) ^ (-s / (2 * s + 1))) :=
              mul_le_mul_of_nonneg_left hub_m hC_rate.le
          _ ≤ C_ub * (n : ℝ) ^ (-s / (2 * s + 1)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  ((le_max_left _ _).trans (le_max_right _ _)) hC_rate.le) hr_nn

end SimplifiedMinimaxRate

/-! ### Section 5: Fundamental Minimax Lower Bound (Theorem 1) -/

section FundamentalLowerBound

/-- **Theorem 1**: for $s > 0$, $\delta \in (0, 1/2)$,
$u \in [\delta, 1 - \delta]$, and $L, p_{\max} > 1$, there exist $c_{\mathrm{lb}} > 0$ and
$N_0 \ge 1$ such that for all $n \ge N_0$ and all $t \in \mathbb{N}$,
$c_{\mathrm{lb}} \cdot \mathrm{simplifiedMinimaxRate}(s, n, t) \le \mathcal{R}_{n,t}$. -/
theorem fundamental_lower_bound {s : ℝ} (hs : 0 < s)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {u : ℝ} (hu : u ∈ Set.Icc δ (1 - δ))
    {L pMax : ℝ} (hL : 1 < L) (hpMax : 1 < pMax) :
    ∃ (c_lb : ℝ) (N₀ : ℕ), 0 < c_lb ∧ 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ t : ℕ,
        c_lb * simplifiedMinimaxRate s n t ≤ minimaxRisk n t s L pMax u := by
  obtain ⟨R, W₀, c_blk, C_blk, m₀, t₀, h⟩ :=
    exists_admissibleHomoConstants hδ (Real.holderIntPart s)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  obtain ⟨c₁, _, N₁, hc₁, _, hN₁, hsimp⟩ := simplified_minimax_rate hs h hu hL hpMax
  obtain ⟨c₂, hc₂, htrial⟩ := trial_lower_bound hs hδ hu hL hpMax
  let N₀ : ℕ := max N₁ (Nat.ceil (Real.exp (t₀ : ℝ)) + 1)
  refine ⟨min c₁ c₂, N₀, lt_min hc₁ hc₂, hN₁.trans (le_max_left _ _), fun n hn t ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₁.trans ((le_max_left _ _).trans hn)
  by_cases ht : t₀ ≤ t
  · calc min c₁ c₂ * simplifiedMinimaxRate s n t
        ≤ c₁ * simplifiedMinimaxRate s n t :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (simplifiedMinimaxRate_nonneg s n t)
      _ ≤ minimaxRisk n t s L pMax u := (hsimp n ((le_max_left _ _).trans hn) t ht).1
  · push Not at ht
    cases t with
    | zero =>
      have h0_le_log : (0 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hn1)
      rw [simplifiedMinimaxRate_of_small (by simpa using h0_le_log), Nat.cast_zero,
        Real.zero_rpow (neg_ne_zero.mpr hs.ne'), mul_zero, minimaxRisk_def]
      exact minimaxRiskHet_nonneg n (fun _ ↦ 0) s L pMax u
    | succ k =>
      have hexp_le : Real.exp (t₀ : ℝ) ≤ (n : ℝ) := by
        have h1 : Nat.ceil (Real.exp (t₀ : ℝ)) ≤ n := by
          have := (le_max_right N₁ _).trans hn; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have ht_le_log : ((k + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
        have ht_le_t₀ : ((k + 1 : ℕ) : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht.le
        have ht₀_le_log : (t₀ : ℝ) ≤ Real.log (n : ℝ) := by
          rw [← Real.log_exp (t₀ : ℝ)]
          exact Real.log_le_log (Real.exp_pos _) hexp_le
        exact ht_le_t₀.trans ht₀_le_log
      rw [simplifiedMinimaxRate_of_small ht_le_log]
      calc min c₁ c₂ * ((k + 1 : ℕ) : ℝ) ^ (-s)
          ≤ c₂ * ((k + 1 : ℕ) : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ minimaxRisk n (k + 1) s L pMax u := htrial n hn1 (k + 1) (Nat.succ_pos k)

end FundamentalLowerBound

end Papers.arxiv_2610_04135
