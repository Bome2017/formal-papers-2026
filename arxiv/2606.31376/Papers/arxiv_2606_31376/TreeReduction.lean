module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2606_31376.CollisionWeight

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Optimization.Combinatorial.Bottleneck

/-!
# Normalized Weighted Permutation Sum, Kruskal Majorization, and Tree Defect Reduction

Formalization of Section 5 intro, Section 5.1 (Preliminaries), Section 5.2 (The easy case: small
weights), and the first half of Section 5.3 (Tree data overcount) of *The sharp threshold for
rainbow stackings of random edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 490–675).

## Main declarations

- **Normalized sum & $\rho$-endpoint asymptotics**: `normalizedPermSum`,
  `one_le_normalizedPermSum`, `normalizedPermSum_antitone_on`,
  `rhoEndpoint`, `tendsto_edgeCount_div_sq`,
  `tendsto_logFact_div_mul_log`,
  `tendsto_entropyThreshold_div_div_log`,
  `tendsto_logFact_div_entropyThreshold_mul_sq_log`,
  `eventually_entropyThreshold_le_rhoEndpoint`,
  `eventually_rhoEndpoint_pos`, `tendsto_rhoEndpoint_div_div_log`,
  `tendsto_rhoEndpoint_atTop`,
  `tendsto_natCast_div_rhoEndpoint_mul_log`,
  `tendsto_edgeCount_div_rhoEndpoint_mul_logFact`,
  `tendsto_logFact_div_rhoEndpoint_mul_sq_log`,
  `all_diagonal_exponent_eq`, `tendsto_exp_all_diagonal_zero`,
  `tendsto_normalizedPermSum_of_rhoEndpoint`.
- **Kruskal majorization for stackings**: `maxPairWeight`,
  `layerEdgeWeight_le_maxPairWeight`, `pairWeight_le_maxPairWeight`,
  `totalWeight_le_choose_mul_maxPairWeight`,
  `exists_kruskalTree_for_stacking`.
- **Section-5 cutoffs & small-weight regime**: `smallWeightX0`,
  `smallWeightK0`, `movedCutoffY`, `lowWeightPart`,
  `highWeightPart`,
  `normalizedPermSum_eq_lowWeightPart_add_highWeightPart`,
  `lowWeightPart_le_exp`, `tendsto_exp_smallWeightK0_one`.
- **Tree defect overcount & witnesses**: `treeDefectWeight`,
  `admissibleTreeDefects`, `mem_admissibleTreeDefects_iff`,
  `treeDefectTerm`, `treeDefectTerm_const_allFixed`,
  `treeOvercountConst`, `treeOvercountConst_pos`,
  `highWeightPart_le_treeDefectSum`,
  `exists_mem_admissibleTreeDefects`,
  `exists_notMem_admissibleTreeDefects`.

## Source correspondence

- Section 5 intro (`\label{sec:weighted_permutation_sum}`, lines 492–499): `\label{eq:core_sum}`
  (`normalizedPermSum`, `normalizedPermSum_def`, `normalizedPermSum_eq_sum_div`,
  `sum_exp_totalWeight_div_eq_mul_normalizedPermSum`, `one_le_normalizedPermSum`).
- Section 5.1 (`\label{subsec:preliminaries}`, lines 532–609):
  - `\label{lem:rho-normalization-detailed}` and `\label{eq:rho-endpoint-detailed}`:
    `normalizedPermSum_antitone_on`, `rhoEndpoint`, `rhoEndpoint_def`,
    `eventually_entropyThreshold_le_rhoEndpoint`, `eventually_rhoEndpoint_pos`,
    `tendsto_rhoEndpoint_atTop`, `tendsto_normalizedPermSum_of_rhoEndpoint`.
  - `\label{eq:rho-asymptotics-refined}`: `tendsto_edgeCount_div_sq`,
    `tendsto_logFact_div_mul_log`, `tendsto_entropyThreshold_div_div_log`,
    `tendsto_logFact_div_entropyThreshold_mul_sq_log`, `tendsto_rhoEndpoint_div_div_log`,
    `tendsto_natCast_div_rhoEndpoint_mul_log`, `tendsto_edgeCount_div_rhoEndpoint_mul_logFact`,
    `tendsto_logFact_div_rhoEndpoint_mul_sq_log`.
  - `\label{eq:all-diagonal-decay}`: `all_diagonal_exponent_eq`, `tendsto_exp_all_diagonal_zero`.
  - `\label{lem:kruskal-majorization-detailed}` and `\label{eq:refined-tree-majorization}`:
    `maxPairWeight`, `totalWeight_le_choose_mul_maxPairWeight`, `exists_kruskalTree_for_stacking`.
- Section 5.2 (`\label{subsec:easy_regime}`, lines 614–639): `\label{lem:low-weight-part-detailed}`
  (`smallWeightX0`, `smallWeightK0`, `movedCutoffY`, `lowWeightPart`, `highWeightPart`,
  `normalizedPermSum_eq_lowWeightPart_add_highWeightPart`, `lowWeightPart_le_exp`,
  `tendsto_exp_smallWeightK0_one`).
- Section 5.3 (`\label{subsec:hard_regime_near}`, lines 644–673):
  `\label{lem:tree-data-overcount-detailed}`, and
  `\label{eq:fixed-transposition-count-detailed}` (`treeDefectWeight`, `admissibleTreeDefects`,
  `mem_admissibleTreeDefects_iff`, `treeDefectTerm`, `treeOvercountConst`,
  `highWeightPart_le_treeDefectSum`).

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Normalized Weighted Permutation Sum and $\rho$-Endpoint Normalization -/

section NormalizedSum

/-- Normalized weighted permutation sum
$S_n(\rho) := \frac{1}{(n!)^m} \sum_{\pi \in \mathfrak{S}_n^m} \exp(\mathrm{wt}(\pi) / \rho)$. -/
noncomputable def normalizedPermSum (m n : ℕ) (ρ : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ m)⁻¹ *
    ∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ)

theorem normalizedPermSum_def (m n : ℕ) (ρ : ℝ) :
    normalizedPermSum m n ρ =
      ((n.factorial : ℝ) ^ m)⁻¹ *
        ∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ) := by rfl

/-- Division-by-$(n!)^m$ reformulation of `normalizedPermSum`. -/
theorem normalizedPermSum_eq_sum_div (m n : ℕ) (ρ : ℝ) :
    normalizedPermSum m n ρ =
      (∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ)) /
        ((n.factorial : ℝ) ^ m) := by
  rw [normalizedPermSum_def, div_eq_inv_mul]

/-- Unnormalized weighted permutation sum expressed as $(n!)^m S_n(\rho)$. -/
theorem sum_exp_totalWeight_div_eq_mul_normalizedPermSum (m n : ℕ) (ρ : ℝ) :
    (∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ)) =
      (n.factorial : ℝ) ^ m * normalizedPermSum m n ρ := by
  have hne : ((n.factorial : ℝ) ^ m) ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [normalizedPermSum_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- `normalizedPermSum m n ρ` is nonnegative for all `m n : ℕ` and `ρ : ℝ`. -/
theorem normalizedPermSum_nonneg (m n : ℕ) (ρ : ℝ) : 0 ≤ normalizedPermSum m n ρ := by
  rw [normalizedPermSum_def]; positivity

/-- For every $\rho > 0$, each summand satisfies $\exp(\mathrm{wt}(\pi) / \rho) \ge 1$, so
$S_n(\rho) \ge 1$. -/
theorem one_le_normalizedPermSum {m n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    1 ≤ normalizedPermSum m n ρ := by
  have hpow_pos : (0 : ℝ) < (n.factorial : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m
  rw [normalizedPermSum_def]
  calc
    (1 : ℝ) = ((n.factorial : ℝ) ^ m)⁻¹ * ((n.factorial : ℝ) ^ m) :=
      (inv_mul_cancel₀ hpow_pos.ne').symm
    _ = ((n.factorial : ℝ) ^ m)⁻¹ * ∑ _π : Fin m → Equiv.Perm (Fin n), (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, card_stacking, nsmul_eq_mul, mul_one, Nat.cast_pow]
    _ ≤ ((n.factorial : ℝ) ^ m)⁻¹ *
          ∑ π : Fin m → Equiv.Perm (Fin n), Real.exp ((totalWeight π : ℝ) / ρ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun π _ ↦
          Real.one_le_exp (div_nonneg (Nat.cast_nonneg (totalWeight π)) hρ.le))
        (inv_nonneg.mpr hpow_pos.le)

/-- Because $\mathrm{wt}(\pi) \ge 0$, $\rho \mapsto S_n(\rho)$ is antitone on $(0, \infty)$. -/
theorem normalizedPermSum_antitone_on {m n : ℕ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    normalizedPermSum m n ρ₂ ≤ normalizedPermSum m n ρ₁ := by
  rw [normalizedPermSum_def, normalizedPermSum_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ ?_) (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hρ₁ hρ)

/-- Truncated supercritical endpoint sequence
$\rho_0(n) := R_n + \frac{\min(\omega(n), \log n)}{(\log n)^2}$. -/
noncomputable def rhoEndpoint (m n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  entropyThreshold m n + min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2

theorem rhoEndpoint_def (m n : ℕ) (ω : ℕ → ℝ) :
    rhoEndpoint m n ω =
      entropyThreshold m n + min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by rfl

/-- Excess of `rhoEndpoint m n ω` above `entropyThreshold m n`. -/
theorem rhoEndpoint_sub_entropyThreshold (m n : ℕ) (ω : ℕ → ℝ) :
    rhoEndpoint m n ω - entropyThreshold m n =
      min (ω n) (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by
  rw [rhoEndpoint_def]; ring

private lemma tendsto_zero_of_eventually_nonneg_le {f g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg h0 hle

private lemma tendsto_pow_log_div_natCast (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_min_atTop {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ min (f n) (g n)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hf.eventually_ge_atTop b, hg.eventually_ge_atTop b] with n hfb hgb
  exact le_min hfb hgb

private lemma choose_two_cast_eq {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    have hj' : ((j + 1 - 1 : ℕ) : ℝ) = (j : ℝ) := by simp
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    rw [hj', hj_sub]
    push_cast; ring

private lemma choose_two_le_sq (k : ℕ) : k.choose 2 ≤ k ^ 2 := by
  induction k with
  | zero => simp
  | succ j ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith

/-- Edge-count quadratic asymptotic $\binom{n}{2} / n^2 \to 1 / 2$ as $n \to \infty$. -/
theorem tendsto_edgeCount_div_sq :
    Tendsto (fun n : ℕ ↦ (edgeCount n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [edgeCount_def, choose_two_cast_eq hn, Nat.cast_sub hn, Nat.cast_one]
  field_simp

/-- Stirling leading-order asymptotic $\log(n!) / (n \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_logFact_div_mul_log :
    Tendsto (fun n : ℕ ↦ logFact n / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.pi) / (2 * (n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * Real.log (n : ℝ)) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro B
      filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1,
          tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 B)] with n hlog hnB
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hB : B ≤ (n : ℝ) := (le_max_right 1 B).trans hnB
      nlinarith
    exact tendsto_const_nhds.div_atTop hden
  have h3 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  have hrem : Tendsto (fun n : ℕ ↦ Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_nonneg_le h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hpos := (show (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) by positivity).trans
        (Real.one_div_twelve_mul_add_one_lt_robbinsRem (by omega))
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlt := Real.robbinsRem_lt_one_div_twelve_mul (n := n) (by omega)
      have hle1 : Real.robbinsRem n ≤ (n : ℝ) := by
        have : 1 / (12 * (n : ℝ)) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        linarith
      calc
        Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ))
          ≤ (n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hle1 (by positivity)
        _ = 1 / Real.log (n : ℝ) := by field_simp
  have hcomb :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / Real.log (n : ℝ) +
        Real.log (2 * Real.pi) / (2 * (n : ℝ) * Real.log (n : ℝ)) +
        1 / (2 * (n : ℝ)) + Real.robbinsRem n / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds.sub h1).add h2).add h3).add hrem
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrob := Real.robbinsRem_def n
  have hlog2pi : Real.log (2 * Real.pi * (n : ℝ)) = Real.log (2 * Real.pi) + Real.log (n : ℝ) :=
    Real.log_mul (by positivity) hn_pos.ne'
  have hL : logFact n = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
      (Real.log (2 * Real.pi) + Real.log (n : ℝ)) / 2 + Real.robbinsRem n := by
    rw [logFact_def, ← hlog2pi]; linarith
  rw [hL]; field_simp; ring

/-- Entropy-threshold scaling $R_n / (n / \log n) \to m / 4$ as $n \to \infty$. -/
theorem tendsto_entropyThreshold_div_div_log (m : ℕ) :
    Tendsto (fun n : ℕ ↦ entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have hlim :
      Tendsto (fun n : ℕ ↦ ((m : ℝ) / 2) * ((edgeCount n : ℝ) / (n : ℝ) ^ 2) /
        (logFact n / ((n : ℝ) * Real.log (n : ℝ)))) atTop (𝓝 (((m : ℝ) / 2) * (1 / 2) / 1)) :=
    (tendsto_const_nhds.mul tendsto_edgeCount_div_sq).div tendsto_logFact_div_mul_log one_ne_zero
  have heq_val : ((m : ℝ) / 2) * (1 / 2) / 1 = (m : ℝ) / 4 := by ring
  rw [heq_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hL_ne : logFact n ≠ 0 := (logFact_pos (by omega)).ne'
  rw [entropyThreshold_def]; field_simp

/-- Ratio asymptotic $\frac{\log(n!)}{R_n (\log n)^2} \to \frac{4}{m}$ for $m \ge 1$. -/
theorem tendsto_logFact_div_entropyThreshold_mul_sq_log {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ logFact n / (entropyThreshold m n * (Real.log (n : ℝ)) ^ 2))
      atTop (𝓝 (4 / (m : ℝ))) := by
  have hm_ne : (m : ℝ) / 4 ≠ 0 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hlim :
      Tendsto (fun n : ℕ ↦ (logFact n / ((n : ℝ) * Real.log (n : ℝ))) /
        (entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ)))) atTop (𝓝 (1 / ((m : ℝ) / 4))) :=
    tendsto_logFact_div_mul_log.div (tendsto_entropyThreshold_div_div_log m) hm_ne
  have heq_val : (1 : ℝ) / ((m : ℝ) / 4) = 4 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  rw [heq_val] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm (by omega)).ne'
  field_simp

/-- Whenever $\omega(n) \to \infty$, `rhoEndpoint m n ω` eventually dominates
`entropyThreshold m n`. -/
theorem eventually_entropyThreshold_le_rhoEndpoint (m : ℕ) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, entropyThreshold m n ≤ rhoEndpoint m n ω := by
  filter_upwards [hω.eventually_ge_atTop 0, eventually_ge_atTop 1] with n hω0 hn1
  rw [rhoEndpoint_def]
  exact le_add_of_nonneg_right
    (div_nonneg (le_min hω0 (Real.log_nonneg (by exact_mod_cast hn1))) (sq_nonneg _))

/-- Whenever $\omega(n) \to \infty$, `rhoEndpoint m n ω` is eventually strictly positive. -/
theorem eventually_rhoEndpoint_pos (m : ℕ) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop, 0 < rhoEndpoint m n ω := by
  filter_upwards [hω.eventually_ge_atTop 1, eventually_ge_atTop 3] with n hω1 hn3
  rw [rhoEndpoint_def]
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact add_pos_of_nonneg_of_pos (entropyThreshold_nonneg m n)
    (div_pos (lt_min (by linarith) hlog_pos) (sq_pos_of_pos hlog_pos))

/-- Whenever $\omega(n) \to \infty$, $\rho_0(n) / (n / \log n) \to m / 4$ as $n \to \infty$. -/
theorem tendsto_rhoEndpoint_div_div_log (m : ℕ) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ rhoEndpoint m n ω / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((m : ℝ) / 4)) := by
  have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr :
      Tendsto (fun n : ℕ ↦ min (ω n) (Real.log (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ)))
        atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_nonneg_le hinv_n ?_ ?_
    · filter_upwards [hω.eventually_ge_atTop 0, eventually_ge_atTop 3] with n hω0 hn3
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact div_nonneg (le_min hω0 hlog_pos.le) (mul_nonneg hn_pos.le hlog_pos.le)
    · filter_upwards [eventually_ge_atTop 3] with n hn3
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc
        min (ω n) (Real.log (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ))
          ≤ Real.log (n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 / (n : ℝ) := by field_simp
  have hsum :
      Tendsto (fun n : ℕ ↦ entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ)) +
        min (ω n) (Real.log (n : ℝ)) / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 ((m : ℝ) / 4)) := by
    simpa using (tendsto_entropyThreshold_div_div_log m).add herr
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [rhoEndpoint_def]; field_simp

private lemma tendsto_natCast_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_natCast 1
  filter_upwards [h0.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos)),
      eventually_ge_atTop 3] with n hlt hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : M * Real.log (n : ℝ) < (n : ℝ) := by
    have := (div_lt_div_iff₀ hn_pos hM_pos).mp hlt; linarith
  exact (le_max_left B 1).trans ((le_div_iff₀ hlog_pos).mpr hmul.le)

/-- For $m \ge 1$ and $\omega(n) \to \infty$, `rhoEndpoint m n ω` diverges to $+\infty$. -/
theorem tendsto_rhoEndpoint_atTop {m : ℕ} (hm : 1 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ rhoEndpoint m n ω) atTop atTop := by
  have hm_pos : 0 < (m : ℝ) / 8 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hlt : (m : ℝ) / 8 < (m : ℝ) / 4 := by linarith
  refine tendsto_atTop_mono' atTop ?_
    (Filter.Tendsto.const_mul_atTop hm_pos tendsto_natCast_div_log_atTop)
  filter_upwards [(tendsto_rhoEndpoint_div_div_log m hω).eventually (lt_mem_nhds hlt),
      eventually_ge_atTop 3] with n hquo hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact (le_div_iff₀ (div_pos hn_pos hlog_pos)).mp hquo.le

/-- First refined endpoint asymptotic $\frac{n}{\rho_0(n) \log n} \to \frac{4}{m}$ for $m \ge 1$
and $\omega(n) \to \infty$. -/
theorem tendsto_natCast_div_rhoEndpoint_mul_log {m : ℕ} (hm : 1 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (rhoEndpoint m n ω * Real.log (n : ℝ)))
      atTop (𝓝 (4 / (m : ℝ))) := by
  have hm_ne : (m : ℝ) / 4 ≠ 0 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hinv := (tendsto_rhoEndpoint_div_div_log m hω).inv₀ hm_ne
  have heq : ((m : ℝ) / 4)⁻¹ = 4 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  rw [heq] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω] with n hn3 hρ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
  field_simp

/-- Second refined endpoint asymptotic $\frac{\binom{n}{2}}{\rho_0(n) \log(n!)} \to \frac{2}{m}$
for $m \ge 1$ and $\omega(n) \to \infty$. -/
theorem tendsto_edgeCount_div_rhoEndpoint_mul_logFact {m : ℕ} (hm : 1 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n : ℕ ↦ (edgeCount n : ℝ) / (rhoEndpoint m n ω * logFact n))
      atTop (𝓝 (2 / (m : ℝ))) := by
  have hm_ne : ((m : ℝ) / 4) * 1 ≠ 0 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hlim :
      Tendsto (fun n : ℕ ↦ ((edgeCount n : ℝ) / (n : ℝ) ^ 2) /
        ((rhoEndpoint m n ω / ((n : ℝ) / Real.log (n : ℝ))) *
          (logFact n / ((n : ℝ) * Real.log (n : ℝ)))))
        atTop (𝓝 ((1 / 2) / (((m : ℝ) / 4) * 1))) :=
    tendsto_edgeCount_div_sq.div
      ((tendsto_rhoEndpoint_div_div_log m hω).mul tendsto_logFact_div_mul_log) hm_ne
  have heq : (1 / 2 : ℝ) / (((m : ℝ) / 4) * 1) = 2 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω] with n hn3 hρ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hL_ne : logFact n ≠ 0 := (logFact_pos (by omega)).ne'
  have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
  field_simp

/-- Third refined endpoint asymptotic $\frac{\log(n!)}{\rho_0(n) (\log n)^2} \to \frac{4}{m}$ for
$m \ge 1$ and $\omega(n) \to \infty$. -/
theorem tendsto_logFact_div_rhoEndpoint_mul_sq_log {m : ℕ} (hm : 1 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n : ℕ ↦ logFact n / (rhoEndpoint m n ω * (Real.log (n : ℝ)) ^ 2))
      atTop (𝓝 (4 / (m : ℝ))) := by
  have hm_ne : (m : ℝ) / 4 ≠ 0 := by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
  have hlim :
      Tendsto (fun n : ℕ ↦ (logFact n / ((n : ℝ) * Real.log (n : ℝ))) /
        (rhoEndpoint m n ω / ((n : ℝ) / Real.log (n : ℝ))))
        atTop (𝓝 (1 / ((m : ℝ) / 4))) :=
    tendsto_logFact_div_mul_log.div (tendsto_rhoEndpoint_div_div_log m hω) hm_ne
  have heq : (1 : ℝ) / ((m : ℝ) / 4) = 4 / (m : ℝ) := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω] with n hn3 hρ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
  field_simp

/-- Exact factorization of the all-diagonal exponent
$\binom{m}{2} \frac{N}{\rho} - (m - 1) L = -(m - 1) \frac{L}{\rho} (\rho - R_n)$ for $1 \le m$,
$2 \le n$, and $\rho > 0$. -/
theorem all_diagonal_exponent_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (m.choose 2 : ℝ) * (edgeCount n : ℝ) / ρ - ((m - 1 : ℕ) : ℝ) * logFact n =
      -(((m - 1 : ℕ) : ℝ) * (logFact n / ρ) * (ρ - entropyThreshold m n)) := by
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos hm hn).ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hL : (m : ℝ) * (edgeCount n : ℝ) = 2 * entropyThreshold m n * logFact n := by
    have hinv := mul_edgeCount_div_two_entropyThreshold hm hn
    field_simp at hinv; linarith
  rw [choose_two_cast_eq hm]
  have hprod :
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 * (edgeCount n : ℝ) =
        ((m - 1 : ℕ) : ℝ) * entropyThreshold m n * logFact n := by
    calc
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 * (edgeCount n : ℝ)
        = ((m - 1 : ℕ) : ℝ) * ((m : ℝ) * (edgeCount n : ℝ)) / 2 := by ring
      _ = ((m - 1 : ℕ) : ℝ) * (2 * entropyThreshold m n * logFact n) / 2 := by rw [hL]
      _ = ((m - 1 : ℕ) : ℝ) * entropyThreshold m n * logFact n := by ring
  rw [hprod]; field_simp; ring

/-- For $m \ge 2$ and $\omega(n) \to \infty$, the all-diagonal endpoint factor
$\exp\left(\binom{m}{2} \frac{N}{\rho_0(n)} - (m - 1) L\right)$ converges to $0$. -/
theorem tendsto_exp_all_diagonal_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.exp
      ((m.choose 2 : ℝ) * (edgeCount n : ℝ) / rhoEndpoint m n ω -
        ((m - 1 : ℕ) : ℝ) * logFact n)) atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  have hcoef_pos : 0 < ((m - 1 : ℕ) : ℝ) * (4 / (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hd_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcoef :
      Tendsto (fun n : ℕ ↦
        ((m - 1 : ℕ) : ℝ) * (logFact n / (rhoEndpoint m n ω * (Real.log (n : ℝ)) ^ 2)))
        atTop (𝓝 (((m - 1 : ℕ) : ℝ) * (4 / (m : ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_logFact_div_rhoEndpoint_mul_sq_log hm1 hω)
  have hprod_top :
      Tendsto (fun n : ℕ ↦
        (((m - 1 : ℕ) : ℝ) * (logFact n / (rhoEndpoint m n ω * (Real.log (n : ℝ)) ^ 2))) *
          min (ω n) (Real.log (n : ℝ))) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hcoef_pos hcoef (tendsto_min_atTop hω tendsto_log_natCast_atTop)
  have hexp_bot :
      Tendsto (fun n : ℕ ↦ (m.choose 2 : ℝ) * (edgeCount n : ℝ) / rhoEndpoint m n ω -
        ((m - 1 : ℕ) : ℝ) * logFact n) atTop atBot := by
    refine (Filter.tendsto_neg_atTop_atBot.comp hprod_top).congr' ?_
    filter_upwards [eventually_ge_atTop 3, eventually_rhoEndpoint_pos m hω] with n hn3 hρ
    dsimp only [Function.comp_def]
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
    rw [all_diagonal_exponent_eq hm1 (by omega) hρ, rhoEndpoint_sub_entropyThreshold]
    field_simp
  exact Real.tendsto_exp_atBot.comp hexp_bot

/-- Endpoint reduction for $S_n(\rho)$: if $S_n(\rho_0(n)) \to 1$ at the truncated endpoint
$\rho_0(n) = R_n + \min(\omega(n), \log n) / (\log n)^2$, then $S_n(\rho(n)) \to 1$ for every
sequence $\rho(n)$ eventually satisfying $\rho(n) \ge R_n + \omega(n) / (\log n)^2$. -/
theorem tendsto_normalizedPermSum_of_rhoEndpoint {m : ℕ} {ω ρ : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop)
    (hEnd : Tendsto (fun n ↦ normalizedPermSum m n (rhoEndpoint m n ω)) atTop (𝓝 1))
    (hρ : ∀ᶠ n in atTop, entropyThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ ρ n) :
    Tendsto (fun n ↦ normalizedPermSum m n (ρ n)) atTop (𝓝 1) := by
  have hle_ρ : ∀ᶠ n in atTop, rhoEndpoint m n ω ≤ ρ n := by
    filter_upwards [hρ] with n hn
    rw [rhoEndpoint_def]
    linarith [div_le_div_of_nonneg_right (min_le_left (ω n) (Real.log (n : ℝ)))
      (sq_nonneg (Real.log (n : ℝ)))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEnd ?_ ?_
  · filter_upwards [eventually_rhoEndpoint_pos m hω, hle_ρ] with n hpos hle
    exact one_le_normalizedPermSum (lt_of_lt_of_le hpos hle)
  · filter_upwards [eventually_rhoEndpoint_pos m hω, hle_ρ] with n hpos hle
    exact normalizedPermSum_antitone_on hpos hle

end NormalizedSum

/-! ### 2. Kruskal Spanning-Tree Majorization for Layer Stackings -/

section KruskalStacking

/-- Maximum pairwise collision weight
$K_1(\pi) := \max_{\{k, \ell\} \in \binom{[m]}{2}} \mathrm{wt}_{k\ell}(\pi)$ across all distinct
layer pairs of $K_m$ (equal to `0` when $m \le 1$). -/
def maxPairWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) : ℕ :=
  (⊤ : SimpleGraph (Fin m)).edgeFinset.sup (layerEdgeWeight π)

theorem maxPairWeight_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    maxPairWeight π = (⊤ : SimpleGraph (Fin m)).edgeFinset.sup (layerEdgeWeight π) := by rfl

/-- Every complete-graph layer edge $e \in E(K_m)$ has collision weight at most
`maxPairWeight π`. -/
theorem layerEdgeWeight_le_maxPairWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {e : Sym2 (Fin m)} (he : e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset) :
    layerEdgeWeight π e ≤ maxPairWeight π :=
  Finset.le_sup he

/-- Every distinct pair of layers $k \ne \ell$ satisfies `pairWeight π k l ≤ maxPairWeight π`. -/
theorem pairWeight_le_maxPairWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    {k l : Fin m} (hkl : k ≠ l) :
    pairWeight π k l ≤ maxPairWeight π := by
  have he : s(k, l) ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset := by
    simpa [SimpleGraph.mem_edgeFinset] using hkl
  simpa only [layerEdgeWeight_mk] using layerEdgeWeight_le_maxPairWeight π he

/-- `maxPairWeight π` never exceeds $N = \binom{n}{2}$. -/
theorem maxPairWeight_le_edgeCount {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    maxPairWeight π ≤ edgeCount n := by
  rw [maxPairWeight_def]
  refine Finset.sup_le fun e _ ↦ ?_
  rcases e with ⟨k, l⟩
  exact pairWeight_le_edgeCount π k l

/-- For $m \ge 2$, the identity stacking attains `maxPairWeight (idStacking m n) = edgeCount n`. -/
theorem maxPairWeight_idStacking {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    maxPairWeight (idStacking m n) = edgeCount n := by
  apply le_antisymm (maxPairWeight_le_edgeCount _)
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  simpa using pairWeight_le_maxPairWeight (idStacking m n) hne

/-- Global upper bound $\mathrm{wt}(\pi) \le \binom{m}{2} K_1(\pi)$. -/
theorem totalWeight_le_choose_mul_maxPairWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    totalWeight π ≤ m.choose 2 * maxPairWeight π := by
  rw [totalWeight_def]
  calc
    ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, layerEdgeWeight π e
      ≤ ∑ _e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, maxPairWeight π :=
        Finset.sum_le_sum fun _ he ↦ layerEdgeWeight_le_maxPairWeight π he
    _ = m.choose 2 * maxPairWeight π := by
      rw [Finset.sum_const, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin, smul_eq_mul]

/-- **Kruskal Spanning-Tree Majorization for Stackings**: for $m \ge 2$ and every stacking
$\pi \in \mathfrak{S}_n^m$, there exists an ordered edge sequence
$e : \mathrm{Fin}(m - 1) \hookrightarrow \mathrm{Sym}^2(\mathrm{Fin}\,m)$ forming a spanning tree
of $K_m$ whose collision weights $K_j = \mathrm{layerEdgeWeight}\,\pi\,(e_j)$ are nonincreasing,
start at $K_1(\pi) = \mathrm{maxPairWeight}\,\pi$, and satisfy
$\mathrm{wt}(\pi) \le \sum_{j=0}^{m-2} (j + 1) K_j$. -/
theorem exists_kruskalTree_for_stacking {m n : ℕ} (hm : 2 ≤ m)
    (π : Fin m → Equiv.Perm (Fin n)) :
    ∃ e : Fin (m - 1) ↪ Sym2 (Fin m),
      (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e) ∧
      Antitone (fun j ↦ layerEdgeWeight π (e j)) ∧
      layerEdgeWeight π (e ⟨0, by omega⟩) = maxPairWeight π ∧
      totalWeight π ≤ ∑ j : Fin (m - 1), (j.val + 1) * layerEdgeWeight π (e j) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e₀, hST₀, hanti₀, hcyc₀, hsum₀⟩ :=
    SimpleGraph.exists_antitone_spanningTree_top_sum_le_nat (V := Fin m) (layerEdgeWeight π)
  let ι : Fin (m - 1) ≃o Fin (Fintype.card (Fin m) - 1) :=
    Fin.castOrderIso (by rw [Fintype.card_fin])
  let e : Fin (m - 1) ↪ Sym2 (Fin m) := ι.toEquiv.toEmbedding.trans e₀
  have hmap : Finset.univ.map e = Finset.univ.map e₀ := by
    ext x
    simp only [e, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨ι j, hj⟩, fun ⟨j', hj'⟩ ↦ ⟨ι.symm j', by simp [hj']⟩⟩
  have hST : (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e) := hmap ▸ hST₀
  have hanti : Antitone (fun j ↦ layerEdgeWeight π (e j)) := hanti₀.comp_monotone ι.monotone
  refine ⟨e, hST, hanti, ?_, ?_⟩
  · let j₀ : Fin (m - 1) := ⟨0, by omega⟩
    apply le_antisymm
    · have hsub := (SimpleGraph.isSpanningTree_iff.mp hST).1
      exact layerEdgeWeight_le_maxPairWeight π
        (SimpleGraph.mem_edgeFinset.mpr (hsub (Finset.mem_map_of_mem e (Finset.mem_univ j₀))))
    · rw [maxPairWeight_def]
      refine Finset.sup_le fun g hg ↦ ?_
      induction g using Sym2.inductionOn with | _ u v =>
        have huv : s(u, v) ∈ (⊤ : SimpleGraph (Fin m)).edgeSet :=
          SimpleGraph.mem_edgeFinset.mp hg
        have hne : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using huv
        obtain ⟨p, hp, -⟩ := (SimpleGraph.isSpanningTree_iff.mp hST₀).2.existsUnique_path u v
        cases p with
        | nil => exact absurd rfl hne
        | @cons _ w _ hadj p' =>
          have hf_mem : s(u, w) ∈ (SimpleGraph.Walk.cons hadj p').edges := List.mem_cons_self
          have hle_f : layerEdgeWeight π s(u, v) ≤ layerEdgeWeight π s(u, w) :=
            hcyc₀ u v huv (SimpleGraph.Walk.cons hadj p') hp s(u, w) hf_mem
          have hf_T : s(u, w) ∈ Finset.univ.map e := by
            rw [hmap]
            have hed := (SimpleGraph.Walk.cons hadj p').edges_subset_edgeSet hf_mem
            rw [SimpleGraph.edgeSet_fromEdgeSet] at hed
            exact Finset.mem_coe.mp hed.1
          obtain ⟨r, -, hr⟩ := Finset.mem_map.mp hf_T
          exact hle_f.trans (hr ▸ hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le r.val)))
  · rw [totalWeight_def]
    refine hsum₀.trans_eq ?_
    rw [← Equiv.sum_comp ι.toEquiv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e, ι]

end KruskalStacking

/-! ### 3. Section-5 Cutoffs and the Small-Weight Regime -/

section SmallWeights

/-- Polylogarithmic fixed-point cutoff $x_0(n) := \lceil \log n \rceil$. -/
noncomputable def smallWeightX0 (n : ℕ) : ℕ := ⌈Real.log (n : ℝ)⌉₊

theorem smallWeightX0_def (n : ℕ) : smallWeightX0 n = ⌈Real.log (n : ℝ)⌉₊ := by rfl

/-- `Real.log (n : ℝ) ≤ smallWeightX0 n` for every `n : ℕ`. -/
theorem le_smallWeightX0 (n : ℕ) : Real.log (n : ℝ) ≤ (smallWeightX0 n : ℝ) := Nat.le_ceil _

/-- For $n \ge 1$, `smallWeightX0 n < Real.log (n : ℝ) + 1`. -/
theorem smallWeightX0_lt_add_one {n : ℕ} (hn : 1 ≤ n) :
    (smallWeightX0 n : ℝ) < Real.log (n : ℝ) + 1 :=
  Nat.ceil_lt_add_one (Real.log_nonneg (by exact_mod_cast hn))

/-- Asymptotic equivalence $x_0(n) / \log n \to 1$ as $n \to \infty$. -/
theorem tendsto_smallWeightX0_div_log :
    Tendsto (fun n : ℕ ↦ (smallWeightX0 n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_natCast_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (one_le_div hlog).mpr (le_smallWeightX0 n)
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt := smallWeightX0_lt_add_one (n := n) (by omega)
    calc
      (smallWeightX0 n : ℝ) / Real.log (n : ℝ)
        ≤ (Real.log (n : ℝ) + 1) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlt.le hlog.le
      _ = 1 + 1 / Real.log (n : ℝ) := by rw [add_div, div_self hlog.ne']

/-- Small-weight pair-collision cutoff $K_0(n) := \binom{x_0(n)}{2}$. -/
noncomputable def smallWeightK0 (n : ℕ) : ℕ := (smallWeightX0 n).choose 2

theorem smallWeightK0_def (n : ℕ) : smallWeightK0 n = (smallWeightX0 n).choose 2 := by rfl

/-- Near-endpoint moved-vertex cutoff $y(n) := \lfloor n / \log n \rfloor$. -/
noncomputable def movedCutoffY (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊

theorem movedCutoffY_def (n : ℕ) : movedCutoffY n = ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊ := by rfl

/-- For $n \ge 2$, `(movedCutoffY n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ)`. -/
theorem movedCutoffY_le_div_log {n : ℕ} (hn : 2 ≤ n) :
    (movedCutoffY n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hlog.le)

/-- Eventually $y(n) \le n$. -/
theorem eventually_movedCutoffY_le : ∀ᶠ n in atTop, movedCutoffY n ≤ n := by
  filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1] with n hlog
  rw [movedCutoffY_def]
  exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg n) hlog)

/-- Asymptotic equivalence $y(n) / (n / \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_movedCutoffY_div_div_log :
    Tendsto (fun n : ℕ ↦ (movedCutoffY n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_div_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hq_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have hsub : (n : ℝ) / Real.log (n : ℝ) - 1 < (movedCutoffY n : ℝ) := Nat.sub_one_lt_floor _
    calc
      1 - 1 / ((n : ℝ) / Real.log (n : ℝ))
        = ((n : ℝ) / Real.log (n : ℝ) - 1) / ((n : ℝ) / Real.log (n : ℝ)) := by
          rw [sub_div, div_self hq_pos.ne']
      _ ≤ (movedCutoffY n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hsub.le hq_pos.le
  · filter_upwards [eventually_ge_atTop 3] with n hn3
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (div_le_one (div_pos hn_pos hlog_pos)).mpr (movedCutoffY_le_div_log (by omega))

/-- Low-weight contribution
$S_n^{\le K_0}(\rho) := \frac{1}{(n!)^m} \sum_{\pi : K_1(\pi) \le K_0(n)}
\exp(\mathrm{wt}(\pi) / \rho)$ to `normalizedPermSum`. -/
noncomputable def lowWeightPart (m n : ℕ) (ρ : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ m)⁻¹ *
    ∑ π ∈ Finset.univ.filter
      (fun π : Fin m → Equiv.Perm (Fin n) ↦ maxPairWeight π ≤ smallWeightK0 n),
      Real.exp ((totalWeight π : ℝ) / ρ)

theorem lowWeightPart_def (m n : ℕ) (ρ : ℝ) :
    lowWeightPart m n ρ =
      ((n.factorial : ℝ) ^ m)⁻¹ *
        ∑ π ∈ Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ maxPairWeight π ≤ smallWeightK0 n),
          Real.exp ((totalWeight π : ℝ) / ρ) := by rfl

/-- `lowWeightPart m n ρ` is nonnegative for all `m n : ℕ` and `ρ : ℝ`. -/
theorem lowWeightPart_nonneg (m n : ℕ) (ρ : ℝ) : 0 ≤ lowWeightPart m n ρ := by
  rw [lowWeightPart_def]; positivity

/-- High-weight contribution
$S_n^{> K_0}(\rho) := \frac{1}{(n!)^m} \sum_{\pi : K_0(n) < K_1(\pi)}
\exp(\mathrm{wt}(\pi) / \rho)$ to `normalizedPermSum`. -/
noncomputable def highWeightPart (m n : ℕ) (ρ : ℝ) : ℝ :=
  ((n.factorial : ℝ) ^ m)⁻¹ *
    ∑ π ∈ Finset.univ.filter
      (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π),
      Real.exp ((totalWeight π : ℝ) / ρ)

theorem highWeightPart_def (m n : ℕ) (ρ : ℝ) :
    highWeightPart m n ρ =
      ((n.factorial : ℝ) ^ m)⁻¹ *
        ∑ π ∈ Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π),
          Real.exp ((totalWeight π : ℝ) / ρ) := by rfl

/-- `highWeightPart m n ρ` is nonnegative for all `m n : ℕ` and `ρ : ℝ`. -/
theorem highWeightPart_nonneg (m n : ℕ) (ρ : ℝ) : 0 ≤ highWeightPart m n ρ := by
  rw [highWeightPart_def]; positivity

/-- Exact partition `normalizedPermSum m n ρ = lowWeightPart m n ρ + highWeightPart m n ρ` across
the small-weight cutoff `smallWeightK0 n`. -/
theorem normalizedPermSum_eq_lowWeightPart_add_highWeightPart (m n : ℕ) (ρ : ℝ) :
    normalizedPermSum m n ρ = lowWeightPart m n ρ + highWeightPart m n ρ := by
  rw [normalizedPermSum_def, lowWeightPart_def, highWeightPart_def, ← mul_add]
  congr 1
  have hcomp :
      Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π) =
        Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ ¬ maxPairWeight π ≤ smallWeightK0 n) := by
    ext π; simp
  rw [hcomp, Finset.sum_filter_add_sum_filter_not]

/-- For every $\rho > 0$, `lowWeightPart m n ρ` is bounded above by
$\exp\left(\binom{m}{2} K_0(n) / \rho\right)$. -/
theorem lowWeightPart_le_exp {m n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    lowWeightPart m n ρ ≤ Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / ρ) := by
  have hpow_pos : (0 : ℝ) < (n.factorial : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m
  let F := Finset.univ.filter
    (fun π : Fin m → Equiv.Perm (Fin n) ↦ maxPairWeight π ≤ smallWeightK0 n)
  have hcard : (F.card : ℝ) ≤ (n.factorial : ℝ) ^ m := by
    have hle : F.card ≤ n.factorial ^ m := by
      simpa only [Finset.card_univ, card_stacking] using
        (Finset.card_filter_le (Finset.univ : Finset (Stacking m n))
          (fun π ↦ maxPairWeight π ≤ smallWeightK0 n))
    exact_mod_cast hle
  rw [lowWeightPart_def]
  calc
    ((n.factorial : ℝ) ^ m)⁻¹ * ∑ π ∈ F, Real.exp ((totalWeight π : ℝ) / ρ)
      ≤ ((n.factorial : ℝ) ^ m)⁻¹ *
          ∑ _π ∈ F, Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / ρ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π hπ ↦ ?_)
          (inv_nonneg.mpr hpow_pos.le)
        have hwt : totalWeight π ≤ m.choose 2 * smallWeightK0 n :=
          (totalWeight_le_choose_mul_maxPairWeight π).trans
            (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hπ).2)
        have hwtR : (totalWeight π : ℝ) ≤ (m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) := by
          exact_mod_cast hwt
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hwtR hρ.le)
    _ = ((n.factorial : ℝ) ^ m)⁻¹ *
          ((F.card : ℝ) * Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / ρ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n.factorial : ℝ) ^ m)⁻¹ *
          (((n.factorial : ℝ) ^ m) *
            Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / ρ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)) (inv_nonneg.mpr hpow_pos.le)
    _ = Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / ρ) :=
        inv_mul_cancel_left₀ hpow_pos.ne' _

/-- For $m \ge 1$ and $\omega(n) \to \infty$, $K_0(n) / \rho_0(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_smallWeightK0_div_rhoEndpoint_zero {m : ℕ} (hm : 1 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ (smallWeightK0 n : ℝ) / rhoEndpoint m n ω) atTop (𝓝 0) := by
  have hmaj :
      Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) / (rhoEndpoint m n ω * Real.log (n : ℝ))) *
        ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_natCast_div_rhoEndpoint_mul_log hm hω)).mul
      (tendsto_pow_log_div_natCast 3)
  refine tendsto_zero_of_eventually_nonneg_le hmaj ?_ ?_
  · filter_upwards [eventually_rhoEndpoint_pos m hω] with n hρ
    exact div_nonneg (Nat.cast_nonneg _) hρ.le
  · filter_upwards [eventually_ge_atTop 3, tendsto_log_natCast_atTop.eventually_gt_atTop 1,
        eventually_rhoEndpoint_pos m hω] with n hn3 hlog1 hρ
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hx0_le : (smallWeightX0 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      linarith [smallWeightX0_lt_add_one (n := n) (by omega)]
    have hK0_le : (smallWeightK0 n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
      have hch : (smallWeightK0 n : ℝ) ≤ (smallWeightX0 n : ℝ) ^ 2 := by
        rw [smallWeightK0_def]; exact_mod_cast choose_two_le_sq (smallWeightX0 n)
      have hx0_nn : 0 ≤ (smallWeightX0 n : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      (smallWeightK0 n : ℝ) / rhoEndpoint m n ω
        ≤ 4 * (Real.log (n : ℝ)) ^ 2 / rhoEndpoint m n ω :=
          div_le_div_of_nonneg_right hK0_le hρ.le
      _ = 4 * ((n : ℝ) / (rhoEndpoint m n ω * Real.log (n : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by
          have hρ_ne : rhoEndpoint m n ω ≠ 0 := hρ.ne'
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
          field_simp

/-- For $m \ge 2$ and $\omega(n) \to \infty$, the small-weight upper bound
$\exp\left(\binom{m}{2} K_0(n) / \rho_0(n)\right)$ converges to $1$. -/
theorem tendsto_exp_smallWeightK0_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n ↦ Real.exp ((m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / rhoEndpoint m n ω))
      atTop (𝓝 1) := by
  have hexp0 :
      Tendsto (fun n ↦ (m.choose 2 : ℝ) * (smallWeightK0 n : ℝ) / rhoEndpoint m n ω)
        atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (m.choose 2 : ℝ))).mul
      (tendsto_smallWeightK0_div_rhoEndpoint_zero (by omega : 1 ≤ m) hω)
    simpa only [mul_zero, mul_div_assoc] using h
  have hcomp := (Real.continuous_exp.tendsto 0).comp hexp0
  simpa only [Real.exp_zero, Function.comp_def] using hcomp

end SmallWeights

/-! ### 4. Tree Defect Overcount and Reduction to Admissible $(f_j, t_j)$ Data -/

section TreeDefectOvercount

/-- Setwise-fixed pair weight $K_j = \binom{f_j}{2} + t_j$ associated to the $j$-th tree-edge
defect pair $(f_j, t_j)$. -/
def treeDefectWeight {d : ℕ} (ft : Fin d → ℕ × ℕ) (j : Fin d) : ℕ :=
  (ft j).1.choose 2 + (ft j).2

theorem treeDefectWeight_def {d : ℕ} (ft : Fin d → ℕ × ℕ) :
    treeDefectWeight ft = fun j ↦ (ft j).1.choose 2 + (ft j).2 := by rfl

@[simp, grind =]
theorem treeDefectWeight_apply {d : ℕ} (ft : Fin d → ℕ × ℕ) (j : Fin d) :
    treeDefectWeight ft j = (ft j).1.choose 2 + (ft j).2 := by rfl

private lemma choose_two_add_le_choose_two_add_two_mul (f t : ℕ) :
    f.choose 2 + t ≤ (f + 2 * t).choose 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    have h1 : (f + 2 * k + 1).choose 2 = (f + 2 * k).choose 2 + (f + 2 * k) := by
      rw [Nat.choose_succ_succ (f + 2 * k) 1, Nat.choose_one_right, add_comm]
    have h2 : (f + 2 * k + 2).choose 2 = (f + 2 * k + 1).choose 2 + (f + 2 * k + 1) := by
      rw [show f + 2 * k + 2 = (f + 2 * k + 1) + 1 from rfl,
        Nat.choose_succ_succ (f + 2 * k + 1) 1, Nat.choose_one_right, add_comm]
    rw [show f + 2 * (k + 1) = f + 2 * k + 2 from by omega]
    omega

/-- Whenever $f_j + 2 t_j \le n$, the defect weight $K_j = \binom{f_j}{2} + t_j$ is at most
$N = \binom{n}{2}$. -/
theorem treeDefectWeight_le_edgeCount {d n : ℕ} {ft : Fin d → ℕ × ℕ} {j : Fin d}
    (hjn : (ft j).1 + 2 * (ft j).2 ≤ n) :
    treeDefectWeight ft j ≤ edgeCount n := by
  rw [treeDefectWeight_apply, edgeCount_def]
  exact (choose_two_add_le_choose_two_add_two_mul (ft j).1 (ft j).2).trans
    (Nat.choose_le_choose 2 hjn)

/-- Finite set of admissible tree defect profiles $(f_j, t_j)_{j \in \mathrm{Fin}\,d}$ satisfying
$f_j + 2 t_j \le n$ for all $j$, nonincreasing defect weights $K_1 \ge \cdots \ge K_d$, and
$K_1 > K_0(n)$ whenever $d > 0$. -/
noncomputable def admissibleTreeDefects (d n : ℕ) : Finset (Fin d → ℕ × ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (n, n)).filter fun ft ↦
    (∀ j : Fin d, (ft j).1 + 2 * (ft j).2 ≤ n) ∧
      Antitone (treeDefectWeight ft) ∧
      (∀ h : 0 < d, smallWeightK0 n < treeDefectWeight ft ⟨0, h⟩)

theorem admissibleTreeDefects_def (d n : ℕ) :
    admissibleTreeDefects d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (n, n)).filter fun ft ↦
        (∀ j : Fin d, (ft j).1 + 2 * (ft j).2 ≤ n) ∧
          Antitone (treeDefectWeight ft) ∧
          (∀ h : 0 < d, smallWeightK0 n < treeDefectWeight ft ⟨0, h⟩) := by rfl

/-- Membership characterization of `admissibleTreeDefects d n`. -/
@[simp, grind =]
theorem mem_admissibleTreeDefects_iff {d n : ℕ} {ft : Fin d → ℕ × ℕ} :
    ft ∈ admissibleTreeDefects d n ↔
      (∀ j : Fin d, (ft j).1 + 2 * (ft j).2 ≤ n) ∧
        Antitone (treeDefectWeight ft) ∧
        (∀ h : 0 < d, smallWeightK0 n < treeDefectWeight ft ⟨0, h⟩) := by
  rw [admissibleTreeDefects_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hj := h.1 j
  rw [Finset.mem_Iic, Prod.le_def]; omega

/-- Decoupled summand $\prod_{j=0}^{d-1} \frac{\exp((j + 1) K_j / \rho)}{f_j! \, 2^{t_j} \, t_j!}$
associated to a tree defect profile `ft : Fin d → ℕ × ℕ`. -/
noncomputable def treeDefectTerm {d : ℕ} (ρ : ℝ) (ft : Fin d → ℕ × ℕ) : ℝ :=
  ∏ j : Fin d,
    Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) /
      (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ))

theorem treeDefectTerm_def {d : ℕ} (ρ : ℝ) (ft : Fin d → ℕ × ℕ) :
    treeDefectTerm ρ ft =
      ∏ j : Fin d,
        Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) /
          (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ)) := by rfl

/-- `treeDefectTerm ρ ft` is strictly positive for all `ρ : ℝ` and `ft : Fin d → ℕ × ℕ`. -/
theorem treeDefectTerm_pos {d : ℕ} (ρ : ℝ) (ft : Fin d → ℕ × ℕ) :
    0 < treeDefectTerm ρ ft := by
  rw [treeDefectTerm_def]
  refine Finset.prod_pos fun j _ ↦ div_pos (Real.exp_pos _) ?_
  have hf : (0 : ℝ) < (ft j).1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : (0 : ℝ) < (ft j).2.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- `treeDefectTerm ρ ft` is nonnegative for all `ρ : ℝ` and `ft : Fin d → ℕ × ℕ`. -/
theorem treeDefectTerm_nonneg {d : ℕ} (ρ : ℝ) (ft : Fin d → ℕ × ℕ) :
    0 ≤ treeDefectTerm ρ ft :=
  (treeDefectTerm_pos ρ ft).le

private lemma sum_fin_val_add_one (d : ℕ) : ∑ j : Fin d, (j.val + 1) = (d + 1).choose 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right, add_comm]

/-- At the all-identity defect profile `fun _ : Fin (m - 1) ↦ (n, 0)`, `treeDefectTerm` equals
$\exp\left(\binom{m}{2} \frac{N}{\rho} - (m - 1) L\right)$ whenever $m \ge 1$. -/
theorem treeDefectTerm_const_allFixed {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ρ : ℝ) :
    treeDefectTerm ρ (fun _ : Fin (m - 1) ↦ (n, 0)) =
      Real.exp ((m.choose 2 : ℝ) * (edgeCount n : ℝ) / ρ - ((m - 1 : ℕ) : ℝ) * logFact n) := by
  rw [treeDefectTerm_def]
  have hfac : ∀ j : Fin (m - 1),
      Real.exp (((j.val + 1 : ℕ) : ℝ) *
          (treeDefectWeight (fun _ : Fin (m - 1) ↦ (n, 0)) j : ℝ) / ρ) /
        ((n.factorial : ℝ) * (2 : ℝ) ^ 0 * ((0 : ℕ).factorial : ℝ)) =
      Real.exp (((j.val + 1 : ℕ) : ℝ) * (edgeCount n : ℝ) / ρ - logFact n) := fun j ↦ by
    rw [treeDefectWeight_apply, add_zero, ← edgeCount_def, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, mul_one, ← exp_logFact, Real.exp_sub]
  simp_rw [hfac, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_mul]
  congr 1
  have hsum_nat : ∑ j : Fin (m - 1), (j.val + 1) = m.choose 2 := by
    rw [sum_fin_val_add_one, Nat.sub_add_cancel hm]
  have hsum : (∑ j : Fin (m - 1), ((j.val + 1 : ℕ) : ℝ)) = (m.choose 2 : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum]

/-- Combinatorial constant $C_m$ counting ordered spanning-tree edge embeddings
$e : \mathrm{Fin}(m - 1) \hookrightarrow \mathrm{Sym}^2(\mathrm{Fin}\,m)$ of $K_m$. -/
noncomputable def treeOvercountConst (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin (m - 1) ↪ Sym2 (Fin m) ↦
    (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)).card

theorem treeOvercountConst_def (m : ℕ)
    [DecidablePred fun e : Fin (m - 1) ↪ Sym2 (Fin m) ↦
      (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)] :
    treeOvercountConst m =
      (Finset.univ.filter fun e : Fin (m - 1) ↪ Sym2 (Fin m) ↦
        (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)).card := by
  dsimp only [treeOvercountConst]
  congr 2

/-- For every $m \ge 1$, $K_m$ admits at least one ordered spanning tree, so
`0 < treeOvercountConst m`. -/
theorem treeOvercountConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < treeOvercountConst m := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨e₀, hST₀, -, -, -⟩ :=
    SimpleGraph.exists_antitone_spanningTree_top_sum_le_nat (V := Fin m) (fun _ ↦ 0)
  let ι : Fin (m - 1) ≃ Fin (Fintype.card (Fin m) - 1) :=
    (Fin.castOrderIso (by rw [Fintype.card_fin])).toEquiv
  let e : Fin (m - 1) ↪ Sym2 (Fin m) := ι.toEmbedding.trans e₀
  have hmap : Finset.univ.map e = Finset.univ.map e₀ := by
    ext x
    simp only [e, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨ι j, hj⟩, fun ⟨j', hj'⟩ ↦ ⟨ι.symm j', by simp [hj']⟩⟩
  rw [treeOvercountConst_def, Finset.card_pos]
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hmap ▸ hST₀⟩⟩

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 := hf a (Finset.mem_cons_self a s)
    have hale := hfg a (Finset.mem_cons_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul hale (ih hs0 fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))
      (Finset.prod_nonneg hs0) (ha0.trans hale)

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hf x)
    exact hunion.trans (add_le_add le_rfl ih)

private noncomputable def treeEncode {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    (e : Fin (m - 1) ↪ Sym2 (Fin m)) (π : Fin m → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × (Fin (m - 1) → Equiv.Perm (Fin n)) :=
  (π ⟨0, by omega⟩, fun j ↦ relPerm π (Quot.out (e j)).1 (Quot.out (e j)).2)

private lemma treeEncode_injective {m : ℕ} (hm : 2 ≤ m) (n : ℕ)
    {e : Fin (m - 1) ↪ Sym2 (Fin m)}
    (hST : (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)) :
    Function.Injective (treeEncode hm n e) := by
  intro π₁ π₂ heq
  have hroot : π₁ ⟨0, by omega⟩ = π₂ ⟨0, by omega⟩ := congrArg Prod.fst heq
  have hrel : ∀ j : Fin (m - 1),
      relPerm π₁ (Quot.out (e j)).1 (Quot.out (e j)).2 =
        relPerm π₂ (Quot.out (e j)).1 (Quot.out (e j)).2 :=
    congr_fun (congrArg Prod.snd heq)
  let T : Finset (Sym2 (Fin m)) := Finset.univ.map e
  let H : SimpleGraph (Fin m) := SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))
  have hadj_rel : ∀ {a b : Fin m}, H.Adj a b → relPerm π₁ a b = relPerm π₂ a b := by
    intro a b hadj
    have hmemT : s(a, b) ∈ T := by
      have hadj' : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))).Adj a b := hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj'
      exact Finset.mem_coe.mp hadj'.1
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmemT
    have hout : s((Quot.out (e j)).1, (Quot.out (e j)).2) = s(a, b) :=
      (Quot.out_eq (e j)).trans hj
    rcases Sym2.eq_iff.mp hout with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv]; exact hrel j
    · have hinv := congrArg Inv.inv (hrel j)
      rw [relPerm_inv, relPerm_inv, hu, hv] at hinv
      exact hinv
  have hwalk : ∀ {a b : Fin m}, H.Walk a b → π₁ a = π₂ a → π₁ b = π₂ b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a c b hadj _ ih =>
      intro ha
      apply ih
      have h1 : π₁ c = π₁ a * relPerm π₁ a c := by rw [relPerm_def, mul_inv_cancel_left]
      have h2 : π₂ c = π₂ a * relPerm π₂ a c := by rw [relPerm_def, mul_inv_cancel_left]
      rw [h1, h2, ha, hadj_rel hadj]
  funext w
  obtain ⟨p⟩ := (SimpleGraph.isSpanningTree_iff.mp hST).2.connected.preconnected ⟨0, by omega⟩ w
  exact hwalk p hroot

private lemma sum_compat_le_pow_mul_treeDefectSum {m n : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    {e : Fin (m - 1) ↪ Sym2 (Fin m)}
    (hST : (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)) :
    ∑ π ∈ Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin n) ↦
        Antitone (fun j ↦ layerEdgeWeight π (e j)) ∧
          smallWeightK0 n < layerEdgeWeight π (e ⟨0, by omega⟩) ∧
          totalWeight π ≤ ∑ j : Fin (m - 1), (j.val + 1) * layerEdgeWeight π (e j)),
      Real.exp ((totalWeight π : ℝ) / ρ) ≤
    (n.factorial : ℝ) ^ m *
      ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft := by
  classical
  let H_e := Finset.univ.filter (fun π : Fin m → Equiv.Perm (Fin n) ↦
    Antitone (fun j ↦ layerEdgeWeight π (e j)) ∧
      smallWeightK0 n < layerEdgeWeight π (e ⟨0, by omega⟩) ∧
      totalWeight π ≤ ∑ j : Fin (m - 1), (j.val + 1) * layerEdgeWeight π (e j))
  let ftOf : (Fin m → Equiv.Perm (Fin n)) → Fin (m - 1) → ℕ × ℕ := fun π j ↦
    ((relPerm π (Quot.out (e j)).1 (Quot.out (e j)).2).fixedPointCount,
      (relPerm π (Quot.out (e j)).1 (Quot.out (e j)).2).unorderedTwoCycleCount)
  have hwt_eq : ∀ (π : Fin m → Equiv.Perm (Fin n)) (j : Fin (m - 1)),
      treeDefectWeight (ftOf π) j = layerEdgeWeight π (e j) := fun π j ↦ by
    have hout : s((Quot.out (e j)).1, (Quot.out (e j)).2) = e j := Quot.out_eq (e j)
    rw [treeDefectWeight_apply, ← pairWeight_eq_choose_add_twoCycleCount, ← layerEdgeWeight_mk,
      hout]
  have hmaps : Set.MapsTo ftOf H_e (admissibleTreeDefects (m - 1) n) := by
    intro π hπ
    obtain ⟨hanti, hK0, -⟩ := (Finset.mem_filter.mp hπ).2
    rw [Finset.mem_coe, mem_admissibleTreeDefects_iff]
    refine ⟨fun j ↦ ?_, by simpa only [funext (hwt_eq π)] using hanti, fun hd ↦ ?_⟩
    · simpa [ftOf, Fintype.card_fin] using
        (relPerm π (Quot.out (e j)).1
          (Quot.out (e j)).2).fixedPointCount_add_two_mul_unorderedTwoCycleCount_le_card
    · have hidx : (⟨0, hd⟩ : Fin (m - 1)) = ⟨0, by omega⟩ := rfl
      rw [hwt_eq, hidx]; exact hK0
  have hexp_le : ∀ π ∈ H_e,
      Real.exp ((totalWeight π : ℝ) / ρ) ≤
        ∏ j : Fin (m - 1),
          Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight (ftOf π) j : ℝ) / ρ) := by
    intro π hπ
    have htot := (Finset.mem_filter.mp hπ).2.2.2
    simp_rw [← hwt_eq π] at htot
    have htotR : (totalWeight π : ℝ) ≤
        ∑ j : Fin (m - 1), ((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight (ftOf π) j : ℝ) := by
      exact_mod_cast htot
    rw [← Real.exp_sum, ← Finset.sum_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right htotR hρ.le)
  have hfib_card : ∀ ft ∈ admissibleTreeDefects (m - 1) n,
      (((H_e.filter fun π ↦ ftOf π = ft).card : ℝ) *
        ∏ j : Fin (m - 1),
          Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ)) ≤
      (n.factorial : ℝ) ^ m * treeDefectTerm ρ ft := by
    intro ft _
    let target := (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ
      Fintype.piFinset fun j : Fin (m - 1) ↦
        Equiv.Perm.fixedTwoCycleFinset (Fin n) (ft j).1 (ft j).2
    have hto : Set.MapsTo (treeEncode hm n e) (H_e.filter fun π ↦ ftOf π = ft) target := by
      intro π hπ
      have hft : ftOf π = ft := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_coe.mpr
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩)
      have hj := congr_fun hft j
      exact Equiv.Perm.mem_fixedTwoCycleFinset_iff.mpr
        ⟨congrArg Prod.fst hj, congrArg Prod.snd hj⟩
    have hcard_nat : (H_e.filter fun π ↦ ftOf π = ft).card ≤ target.card :=
      Finset.card_le_card_of_injOn (treeEncode hm n e) hto (treeEncode_injective hm n hST).injOn
    have htarget_card : (target.card : ℝ) = (n.factorial : ℝ) *
        ∏ j : Fin (m - 1),
          ((Equiv.Perm.fixedTwoCycleFinset (Fin n) (ft j).1 (ft j).2).card : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_piFinset, Nat.cast_mul, Nat.cast_prod]
    have hprod_bound :
        (∏ j : Fin (m - 1),
            ((Equiv.Perm.fixedTwoCycleFinset (Fin n) (ft j).1 (ft j).2).card : ℝ)) ≤
          ∏ j : Fin (m - 1), ((n.factorial : ℝ) /
            (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ))) := by
      refine prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
      simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        Equiv.Perm.card_fixedTwoCycleFinset_le_factorial_div_real (Fin n) (ft j).1 (ft j).2
    have hcard_real : ((H_e.filter fun π ↦ ftOf π = ft).card : ℝ) ≤ (n.factorial : ℝ) *
        ∏ j : Fin (m - 1), ((n.factorial : ℝ) /
          (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ))) := by
      have h1 : ((H_e.filter fun π ↦ ftOf π = ft).card : ℝ) ≤ (target.card : ℝ) := by
        exact_mod_cast hcard_nat
      exact h1.trans (htarget_card.trans_le
        (mul_le_mul_of_nonneg_left hprod_bound (Nat.cast_nonneg _)))
    calc
      ((H_e.filter fun π ↦ ftOf π = ft).card : ℝ) *
          ∏ j : Fin (m - 1), Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ)
        ≤ ((n.factorial : ℝ) * ∏ j : Fin (m - 1), ((n.factorial : ℝ) /
            (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ)))) *
            ∏ j : Fin (m - 1),
              Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) :=
          mul_le_mul_of_nonneg_right hcard_real (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
      _ = ((n.factorial : ℝ) * ∏ _j : Fin (m - 1), (n.factorial : ℝ)) * treeDefectTerm ρ ft := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          have hmul :
              (∏ j : Fin (m - 1),
                ((n.factorial : ℝ) /
                  (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 * ((ft j).2.factorial : ℝ))) *
                Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ)) =
              ∏ j : Fin (m - 1),
                (n.factorial : ℝ) *
                  (Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) /
                    (((ft j).1.factorial : ℝ) * (2 : ℝ) ^ (ft j).2 *
                      ((ft j).2.factorial : ℝ))) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
          rw [hmul, Finset.prod_mul_distrib, ← treeDefectTerm_def, mul_assoc]
      _ = (n.factorial : ℝ) ^ m * treeDefectTerm ρ ft := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ',
            Nat.sub_add_cancel (by omega : 1 ≤ m)]
  calc
    ∑ π ∈ H_e, Real.exp ((totalWeight π : ℝ) / ρ)
      ≤ ∑ π ∈ H_e, ∏ j : Fin (m - 1),
          Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight (ftOf π) j : ℝ) / ρ) :=
        Finset.sum_le_sum hexp_le
    _ = ∑ ft ∈ admissibleTreeDefects (m - 1) n, ∑ π ∈ H_e.filter (fun π ↦ ftOf π = ft),
          ∏ j : Fin (m - 1),
            Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight (ftOf π) j : ℝ) / ρ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ = ∑ ft ∈ admissibleTreeDefects (m - 1) n, ((H_e.filter fun π ↦ ftOf π = ft).card : ℝ) *
          ∏ j : Fin (m - 1),
            Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) := by
        refine Finset.sum_congr rfl fun ft _ ↦ ?_
        have hconst : ∀ π ∈ H_e.filter (fun π ↦ ftOf π = ft),
            (∏ j : Fin (m - 1),
              Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight (ftOf π) j : ℝ) / ρ)) =
            ∏ j : Fin (m - 1),
              Real.exp (((j.val + 1 : ℕ) : ℝ) * (treeDefectWeight ft j : ℝ) / ρ) :=
          fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ft ∈ admissibleTreeDefects (m - 1) n, (n.factorial : ℝ) ^ m * treeDefectTerm ρ ft :=
        Finset.sum_le_sum hfib_card
    _ = (n.factorial : ℝ) ^ m * ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft := by
        rw [← Finset.mul_sum]

/-- **Tree Defect Overcount Bound**: for $m \ge 2$, every `n : ℕ`, and every $\rho > 0$,
`highWeightPart m n ρ` is bounded above by `treeOvercountConst m` times the decoupled sum of
`treeDefectTerm ρ ft` over `admissibleTreeDefects (m - 1) n`. -/
theorem highWeightPart_le_treeDefectSum {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    highWeightPart m n ρ ≤
      (treeOvercountConst m : ℝ) *
        ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft := by
  classical
  have hpow_pos : (0 : ℝ) < (n.factorial : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m
  let Trees := Finset.univ.filter fun e : Fin (m - 1) ↪ Sym2 (Fin m) ↦
    (⊤ : SimpleGraph (Fin m)).IsSpanningTree (Finset.univ.map e)
  let Compat (e : Fin (m - 1) ↪ Sym2 (Fin m)) :=
    Finset.univ.filter fun π : Fin m → Equiv.Perm (Fin n) ↦
      Antitone (fun j ↦ layerEdgeWeight π (e j)) ∧
        smallWeightK0 n < layerEdgeWeight π (e ⟨0, by omega⟩) ∧
        totalWeight π ≤ ∑ j : Fin (m - 1), (j.val + 1) * layerEdgeWeight π (e j)
  have hcover :
      Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π) ⊆
        Trees.biUnion Compat := by
    intro π hπ
    have hK0 : smallWeightK0 n < maxPairWeight π := (Finset.mem_filter.mp hπ).2
    obtain ⟨e, hST, hanti, htop, htot⟩ := exists_kruskalTree_for_stacking hm π
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hST⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ π, hanti, htop.symm ▸ hK0, htot⟩⟩
  have hsum_le :
      ∑ π ∈ Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π),
        Real.exp ((totalWeight π : ℝ) / ρ) ≤
      (treeOvercountConst m : ℝ) *
        ((n.factorial : ℝ) ^ m *
          ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft) := by
    calc
      ∑ π ∈ Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π),
          Real.exp ((totalWeight π : ℝ) / ρ)
        ≤ ∑ π ∈ Trees.biUnion Compat, Real.exp ((totalWeight π : ℝ) / ρ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ Real.exp_nonneg _
      _ ≤ ∑ e ∈ Trees, ∑ π ∈ Compat e, Real.exp ((totalWeight π : ℝ) / ρ) :=
          sum_biUnion_le_sum_of_nonneg Trees Compat fun _ ↦ Real.exp_nonneg _
      _ ≤ ∑ _e ∈ Trees, (n.factorial : ℝ) ^ m *
            ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft :=
          Finset.sum_le_sum fun e he ↦
            sum_compat_le_pow_mul_treeDefectSum hm hρ (Finset.mem_filter.mp he).2
      _ = (treeOvercountConst m : ℝ) *
            ((n.factorial : ℝ) ^ m *
              ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← treeOvercountConst_def]
  rw [highWeightPart_def]
  calc
    ((n.factorial : ℝ) ^ m)⁻¹ *
        ∑ π ∈ Finset.univ.filter
          (fun π : Fin m → Equiv.Perm (Fin n) ↦ smallWeightK0 n < maxPairWeight π),
          Real.exp ((totalWeight π : ℝ) / ρ)
      ≤ ((n.factorial : ℝ) ^ m)⁻¹ *
          ((treeOvercountConst m : ℝ) *
            ((n.factorial : ℝ) ^ m *
              ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpow_pos.le)
    _ = (treeOvercountConst m : ℝ) *
          ∑ ft ∈ admissibleTreeDefects (m - 1) n, treeDefectTerm ρ ft := by
        have hne : ((n.factorial : ℝ) ^ m) ≠ 0 := hpow_pos.ne'
        field_simp

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity witness on the `[Nontrivial]` space `Fin 2 → ℕ × ℕ` ($m = 3$ layers, $n = 4$
vertices): the all-fixed profile `fun _ ↦ (4, 0)` belongs to `admissibleTreeDefects 2 4`. -/
theorem exists_mem_admissibleTreeDefects :
    ∃ ft : Fin 2 → ℕ × ℕ, ft ∈ admissibleTreeDefects 2 4 := by
  refine ⟨fun _ ↦ (4, 0), ?_⟩
  rw [mem_admissibleTreeDefects_iff]
  refine ⟨fun _ ↦ by decide, fun _ _ _ ↦ le_rfl, fun _ ↦ ?_⟩
  have hlog4 : Real.log (4 : ℝ) < 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rwa [← Real.exp_add, one_add_one_eq_two] at hsq
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
  have hx0 : smallWeightX0 4 ≤ 2 := Nat.ceil_le.mpr hlog4.le
  have hK0 : smallWeightK0 4 ≤ 1 := by
    rw [smallWeightK0_def]
    exact (Nat.choose_le_choose 2 hx0).trans (by decide)
  have hwt : treeDefectWeight (fun _ : Fin 2 ↦ (4, 0)) ⟨0, by decide⟩ = 6 := by decide
  omega

/-- Non-tautology witness on the `[Nontrivial]` space `Fin 2 → ℕ × ℕ`: the zero-defect profile
`fun _ ↦ (0, 0)` does not belong to `admissibleTreeDefects 2 4`. -/
theorem exists_notMem_admissibleTreeDefects :
    ∃ ft : Fin 2 → ℕ × ℕ, ft ∉ admissibleTreeDefects 2 4 := by
  refine ⟨fun _ ↦ (0, 0), ?_⟩
  rw [mem_admissibleTreeDefects_iff]
  rintro ⟨-, -, hpos⟩
  have hlt := hpos (by decide)
  rw [treeDefectWeight_apply] at hlt
  exact Nat.not_lt_zero _ hlt

end TreeDefectOvercount

end Papers.arxiv_2606_31376

end
