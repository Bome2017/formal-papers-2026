module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2608_06872.SecondProof

/-!
# Main Lower-Bound Theorems: Theorem 2.1 and Theorem 1.2

This module formalizes the central binomial asymptotic bounds, Theorem 2.1, Theorem 1.2, and
intended-domain non-vacuity checks for Moses Charikar, Prasanna
Ramakrishnan, and Kangning Wang, *Pessimal Elections for Approximately Dominating Sets*
(`arXiv:2608.06872v1`):

1. **Central binomial Wallis bounds and $\Theta(1/\sqrt{k})$ asymptotics (`rho_two_mul_lower`,
   `rho_two_mul_upper`, `delta`, `delta_lower`, `delta_upper_of_pos`,
   `tendsto_delta_div_asymptotic`, `delta_isEquivalent`)**:
   Using the sharp two-sided Wallis bounds from
   `PaperLib.Combinatorics.Enumerative.CentralBinomial`, we establish
   $$\sqrt{\frac{2}{\pi(k + 1)}} < \rho_k < \sqrt{\frac{2}{\pi k}} \qquad (k = 2m \ge 2)$$
   and define $\delta_k := \frac{1}{8}\,\mathrm{Real.centralBinomHalf}\;\lfloor (k + 1) / 2\rfloor$
   for all $k \in \mathbb{N}$ (so $\delta_k = \rho_k / 8 = 2^{-(k+3)} \binom{k}{k/2}$ for even $k$),
   proving the non-asymptotic sandwich
   $$\frac{1}{4\sqrt{2\pi(k + 2)}} < \delta_k < \frac{1}{4\sqrt{2\pi k}} \qquad (k \ge 1)$$
   and the exact asymptotic equivalence $\delta_k \sim \frac{1}{4\sqrt{2\pi k}}$ as $k \to \infty$.
2. **Theorem 2.1 (`pessimalCommitteeElection`, `pessimalCommitteeElection_exists_beater`,
   `thm_committee_lower_bound`)**: For every $k \ge 1$, there exists a finite election such that for
   every committee $S$ of $k$ candidates (or at most $k$ candidates), there exists a candidate
   $a \notin S$ beating every $b \in S$ with vote fraction
   $$\frac{1}{n}|a \succ b| \ge \frac{1}{2} + \delta_k, \qquad
     \delta_k \sim \frac{1}{4\sqrt{2\pi k}}.$$
3. **Theorem 1.2 (`\label{thm:main}`, `pessimalElection`,
   `card_gt_of_isApproxDominatingSet_pessimalElection`, `thm_main`, `thm_main_eventually`)**:
   For every $\varepsilon > 0$, in `pessimalElection ε` every $(\frac{1}{2} - \varepsilon)$-
   dominating set $S$ satisfies
   $$|S| > \frac{1}{32\pi \varepsilon^2} - 2 =
     (1 + \mathrm{mainError}(\varepsilon))\,\frac{1}{32\pi \varepsilon^2}$$
   with $\lim_{\varepsilon \to 0^+} \mathrm{mainError}(\varepsilon) = 0$, proving that all
   $(\frac{1}{2} - \varepsilon)$-dominating sets in `pessimalElection ε` have size at least
   $(1 + o(1))\frac{1}{32\pi \varepsilon^2}$.
4. **Intended-domain non-vacuity (`card_pessimalCommitteeCandidate_gt`,
   `card_pessimalCandidate_ge`)**: verifies that `PessimalCommitteeCandidate k` always contains
   strictly more than `k` candidates (guaranteeing $k$-candidate committees $S$ exist) and that
   `PessimalCandidate ε` always has at least two distinct candidates and strictly more than
   `pessimalEvenK ε` candidates.

## Main declarations

- `Papers.arxiv_2608_06872.inv_sqrt_pi_mul_add_half_lt_centralBinomHalf`,
  `Papers.arxiv_2608_06872.centralBinomHalf_lt_inv_sqrt_pi_mul`,
  `Papers.arxiv_2608_06872.rho_two_mul_lower`, `Papers.arxiv_2608_06872.rho_two_mul_upper`
- `Papers.arxiv_2608_06872.delta`, `Papers.arxiv_2608_06872.delta_two_mul`,
  `Papers.arxiv_2608_06872.delta_lower`, `Papers.arxiv_2608_06872.delta_upper_of_pos`,
  `Papers.arxiv_2608_06872.tendsto_delta_div_asymptotic`,
  `Papers.arxiv_2608_06872.delta_isEquivalent`,
  `Papers.arxiv_2608_06872.rho_two_mul_isEquivalent`,
  `Papers.arxiv_2608_06872.firstProofMargin_isEquivalent`
- `Papers.arxiv_2608_06872.pessimalCommitteeElection`,
  `Papers.arxiv_2608_06872.pessimalCommitteeElection_exists_beater`,
  `Papers.arxiv_2608_06872.thm_committee_lower_bound`
- `Papers.arxiv_2608_06872.pessimalElection`,
  `Papers.arxiv_2608_06872.card_gt_of_isApproxDominatingSet_pessimalElection`,
  `Papers.arxiv_2608_06872.mainError`, `Papers.arxiv_2608_06872.tendsto_mainError_nhds_zero`,
  `Papers.arxiv_2608_06872.thm_main`, `Papers.arxiv_2608_06872.thm_main_eventually`
- `Papers.arxiv_2608_06872.card_pessimalCommitteeCandidate_gt`,
  `Papers.arxiv_2608_06872.card_pessimalCandidate_ge`

## Source correspondence

- `main.tex` (`arXiv:2608.06872v1`):
  - Section 1, Theorem 1.2 (`\label{thm:main}`, lines 119–121):
    `pessimalElection`, `card_gt_of_isApproxDominatingSet_pessimalElection`,
    `thm_main`, `thm_main_eventually`.
  - Section 2, Theorem 2.1 (lines 197–201):
    `delta`, `delta_isEquivalent`, `pessimalCommitteeElection`,
    `pessimalCommitteeElection_exists_beater`, `thm_committee_lower_bound`.
  - Section 3 & Section 4, central binomial asymptotics (lines 291–293, 297, 349, 369):
    `inv_sqrt_pi_mul_add_half_lt_centralBinomHalf`, `centralBinomHalf_lt_inv_sqrt_pi_mul`,
    `rho_two_mul_lower`, `rho_two_mul_upper`, `rho_two_mul_isEquivalent`,
    `firstProofMargin_isEquivalent`, `tendsto_delta_div_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_06872

open Filter
open scoped Topology Asymptotics

/-! ### 1. Sharp Two-Sided Wallis Bounds and Asymptotics for $\rho_k$ and $\delta_k$ -/

/-- Sharp Wallis lower bound on `Real.centralBinomHalf`:
$$\frac{1}{\sqrt{\pi(m + 1/2)}} < \frac{\binom{2m}{m}}{4^m} \qquad (m \in \mathbb{N}).$$ -/
theorem inv_sqrt_pi_mul_add_half_lt_centralBinomHalf (m : ℕ) :
    1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) < Real.centralBinomHalf m := by
  rw [Real.centralBinomHalf_def]
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) h4]
  have hw := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom m
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hw
  linarith

/-- Sharp Wallis upper bound on `Real.centralBinomHalf`:
$$\frac{\binom{2m}{m}}{4^m} < \frac{1}{\sqrt{\pi m}} \qquad (m \ge 1).$$ -/
theorem centralBinomHalf_lt_inv_sqrt_pi_mul {m : ℕ} (hm : 1 ≤ m) :
    Real.centralBinomHalf m < 1 / Real.sqrt (Real.pi * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hsqrt : 0 < Real.sqrt (Real.pi * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.centralBinomHalf_def, div_lt_div_iff₀ h4 hsqrt]
  have hw := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm
  rw [lt_div_iff₀ hsqrt] at hw
  linarith

/-- Sharp lower bound on $\rho_{2m}$ (Section 4, line 349 of `arXiv:2608.06872v1`):
$$\sqrt{\frac{2}{\pi(2m + 1)}} < \rho_{2m} \qquad (m \in \mathbb{N}).$$ -/
theorem rho_two_mul_lower (m : ℕ) :
    Real.sqrt (2 / (Real.pi * (2 * (m : ℝ) + 1))) < rho (2 * m) := by
  rw [rho_two_mul]
  have heq :
      Real.sqrt (2 / (Real.pi * (2 * (m : ℝ) + 1))) =
        1 / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) := by
    have harg :
        2 / (Real.pi * (2 * (m : ℝ) + 1)) = (Real.pi * ((m : ℝ) + 1 / 2))⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hm12 : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
      field_simp [hpi, h2m1, hm12]
    rw [harg, Real.sqrt_inv, inv_eq_one_div]
  rw [heq]
  exact inv_sqrt_pi_mul_add_half_lt_centralBinomHalf m

/-- Sharp upper bound on $\rho_{2m}$ (Section 4, line 349 of `arXiv:2608.06872v1`):
$$\rho_{2m} < \sqrt{\frac{2}{\pi(2m)}} \qquad (m \ge 1).$$ -/
theorem rho_two_mul_upper {m : ℕ} (hm : 1 ≤ m) :
    rho (2 * m) < Real.sqrt (2 / (Real.pi * (2 * (m : ℝ)))) := by
  rw [rho_two_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have heq :
      Real.sqrt (2 / (Real.pi * (2 * (m : ℝ)))) =
        1 / Real.sqrt (Real.pi * (m : ℝ)) := by
    have harg : 2 / (Real.pi * (2 * (m : ℝ))) = (Real.pi * (m : ℝ))⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hm_pos.ne']
    rw [harg, Real.sqrt_inv, inv_eq_one_div]
  rw [heq]
  exact centralBinomHalf_lt_inv_sqrt_pi_mul hm

/-- The pairwise margin sequence $\delta_k := \frac{1}{8}\,\mathrm{Real.centralBinomHalf}\;\lfloor
(k + 1) / 2\rfloor$ of Theorem 2.1 (Section 2, lines 199–200 of `arXiv:2608.06872v1`). -/
def delta (k : ℕ) : ℝ :=
  Real.centralBinomHalf ((k + 1) / 2) / 8

/-- Definitional unfolding of `delta`. -/
theorem delta_def (k : ℕ) : delta k = Real.centralBinomHalf ((k + 1) / 2) / 8 :=
  rfl

/-- For every $k \in \mathbb{N}$, `0 < delta k`. -/
theorem delta_pos (k : ℕ) : 0 < delta k := by
  rw [delta_def]
  exact div_pos (Real.centralBinomHalf_pos _) (by norm_num)

/-- For even $k = 2m$, $\delta_{2m} = \rho_{2m} / 8 = \mathrm{Real.centralBinomHalf}\;m / 8$. -/
theorem delta_two_mul (m : ℕ) :
    delta (2 * m) = rho (2 * m) / 8 := by
  rw [delta_def, rho_two_mul]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv]

/-- Sharp Wallis lower bound on $\delta_{2m}$ for every $m \in \mathbb{N}$:
$$\frac{1}{4\sqrt{2\pi(2m + 1)}} < \delta_{2m}.$$ -/
theorem delta_two_mul_gt (m : ℕ) :
    1 / (4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1))) < delta (2 * m) := by
  rw [delta_two_mul]
  have h1 := inv_sqrt_pi_mul_add_half_lt_centralBinomHalf m
  rw [← rho_two_mul] at h1
  have hden :
      8 * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) =
        4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1)) := by
    have h8 : (8 : ℝ) = 4 * Real.sqrt 4 := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith
    rw [h8, mul_assoc (4 : ℝ), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 2
    ring
  have hlt : 1 / (8 * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) < rho (2 * m) / 8 := by
    rw [mul_comm (8 : ℝ), ← div_div]
    exact div_lt_div_of_pos_right h1 (by norm_num : (0 : ℝ) < 8)
  rwa [hden] at hlt

/-- Sharp two-sided lower bound on $\delta_k$ for all $k \in \mathbb{N}$:
$$\frac{1}{4\sqrt{2\pi(k + 2)}} < \delta_k.$$ -/
theorem delta_lower (k : ℕ) :
    1 / (4 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 2))) < delta k := by
  let m := (k + 1) / 2
  have hm_le : 2 * m ≤ k + 1 := Nat.mul_div_le (k + 1) 2
  have h1 : 1 / (4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1))) < delta k := by
    have hdm : delta (2 * m) = delta k := by
      rw [delta_def, delta_def]
      congr 2
      omega
    rw [← hdm]
    exact delta_two_mul_gt m
  refine lt_of_le_of_lt ?_ h1
  have hle_real : 2 * (m : ℝ) + 1 ≤ (k : ℝ) + 2 := by
    have : (2 * m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm_le
    linarith
  have hpos : 0 < 4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  exact one_div_le_one_div_of_le hpos
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle_real (by positivity)))
      (by norm_num))

/-- Sharp upper bound on $\delta_k$ for all $k \ge 1$:
$$\delta_k < \frac{1}{4\sqrt{2\pi k}}.$$ -/
theorem delta_upper_of_pos {k : ℕ} (hk : 1 ≤ k) :
    delta k < 1 / (4 * Real.sqrt (2 * Real.pi * (k : ℝ))) := by
  let m := (k + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hkm : k ≤ 2 * m := by omega
  have h1 : Real.centralBinomHalf m < 1 / Real.sqrt (Real.pi * (m : ℝ)) :=
    centralBinomHalf_lt_inv_sqrt_pi_mul hm1
  have h2 : delta k < 1 / (8 * Real.sqrt (Real.pi * (m : ℝ))) := by
    rw [delta_def, mul_comm (8 : ℝ), ← div_div]
    exact div_lt_div_of_pos_right h1 (by norm_num : (0 : ℝ) < 8)
  refine lt_of_lt_of_le h2 ?_
  have hden :
      4 * Real.sqrt (2 * Real.pi * (k : ℝ)) ≤ 8 * Real.sqrt (Real.pi * (m : ℝ)) := by
    have h8 : (8 : ℝ) = 4 * Real.sqrt 4 := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith
    rw [h8, mul_assoc (4 : ℝ), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    have hkm_real : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  have hpos : 0 < 4 * Real.sqrt (2 * Real.pi * (k : ℝ)) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  exact one_div_le_one_div_of_le hpos hden

/-- The asymptotic model sequence $k \mapsto \frac{1}{4\sqrt{2\pi k}}$ for $\delta_k$ in Theorem 2.1
(line 200 of `arXiv:2608.06872v1`). -/
def deltaAsymptotic (k : ℕ) : ℝ :=
  1 / (4 * Real.sqrt (2 * Real.pi * (k : ℝ)))

/-- Definitional unfolding of `deltaAsymptotic`. -/
theorem deltaAsymptotic_def (k : ℕ) :
    deltaAsymptotic k = 1 / (4 * Real.sqrt (2 * Real.pi * (k : ℝ))) :=
  rfl

/-- As $k \to \infty$, the ratio $\delta_k / \frac{1}{4\sqrt{2\pi k}}$ tends to $1$. -/
theorem tendsto_delta_div_asymptotic :
    Tendsto (fun k : ℕ ↦ delta k / deltaAsymptotic k) atTop (𝓝 1) := by
  have hlow_tendsto :
      Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 1) := by
    have hrat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + 2 / (k : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 2 / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at h1
      have hinv := h1.inv₀ one_ne_zero
      rw [inv_one] at hinv
      simpa only [one_div] using hinv
    have hcongr :
        (fun k : ℕ ↦ (1 : ℝ) / (1 + 2 / (k : ℝ))) =ᶠ[atTop]
          fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 2) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hk_ne, hk2_ne]
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp (hrat.congr' hcongr)
    simpa only [Function.comp_def, Real.sqrt_one] using hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ha_pos : 0 < deltaAsymptotic k := by
      rw [deltaAsymptotic_def]
      exact div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
    have hlt := div_lt_div_of_pos_right (delta_lower k) ha_pos
    have hrat_eq :
        Real.sqrt ((k : ℝ) / ((k : ℝ) + 2)) =
          (1 / (4 * Real.sqrt (2 * Real.pi * ((k : ℝ) + 2)))) / deltaAsymptotic k := by
      rw [deltaAsymptotic_def]
      have h1 : (0 : ℝ) < Real.sqrt (2 * Real.pi * (k : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi * ((k : ℝ) + 2)) :=
        Real.sqrt_pos.mpr (by positivity)
      have h3 : (2 * Real.pi) ≠ 0 := by positivity
      have hdiv :
          (k : ℝ) / ((k : ℝ) + 2) =
            (2 * Real.pi * (k : ℝ)) / (2 * Real.pi * ((k : ℝ) + 2)) := by
        rw [mul_div_mul_left _ _ h3]
      rw [hdiv, Real.sqrt_div (by positivity)]
      field_simp [h1.ne', h2.ne']
    rw [hrat_eq]
    exact hlt.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ha_pos : 0 < deltaAsymptotic k := by
      rw [deltaAsymptotic_def]
      exact div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
    exact (div_le_one ha_pos).mpr (delta_upper_of_pos hk).le

/-- **Asymptotic equivalence $\delta_k \sim \frac{1}{4\sqrt{2\pi k}}$ as $k \to \infty$ (Section 2,
line 200 of `arXiv:2608.06872v1`)**. -/
theorem delta_isEquivalent : delta ~[atTop] deltaAsymptotic := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact tendsto_delta_div_asymptotic
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [deltaAsymptotic_def]
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))).ne'

/-- **Asymptotic equivalence $\rho_{2m} = \frac{1}{2^{2m}} \binom{2m}{m} \sim
\sqrt{\frac{2}{\pi(2m)}}$ as $m \to \infty$ (Section 3 line 291 & Section 4 line 349 of
`arXiv:2608.06872v1`)**. -/
theorem rho_two_mul_isEquivalent :
    (fun m : ℕ ↦ rho (2 * m)) ~[atTop]
      fun m : ℕ ↦ 1 / Real.sqrt (Real.pi * (m : ℝ)) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hcomp := tendsto_delta_div_asymptotic.comp h2m
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [delta_two_mul, deltaAsymptotic_def, Nat.cast_mul, Nat.cast_ofNat]
    have h4 : (4 : ℝ) * Real.sqrt (2 * Real.pi * (2 * (m : ℝ))) =
        8 * Real.sqrt (Real.pi * (m : ℝ)) := by
      have h8 : (8 : ℝ) = 4 * Real.sqrt 4 := by
        have hs4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        linarith
      rw [h8, mul_assoc (4 : ℝ), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 2
      ring
    rw [h4]
    have hsqrt : (Real.sqrt (Real.pi * (m : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))).ne'

/-- **Asymptotic equivalence for the first-proof pairwise margin
$\frac{1}{2^{k+3}} \binom{k-1}{(k-1)/2} = \frac{\mathrm{Real.centralBinomHalf}\;m}{16} \sim
\frac{1}{8\sqrt{2\pi(2m)}}$ as $m \to \infty$ (Section 3, line 297 of `arXiv:2608.06872v1`)**. -/
theorem firstProofMargin_isEquivalent :
    (fun m : ℕ ↦ Real.centralBinomHalf m / 16) ~[atTop]
      fun m : ℕ ↦ 1 / (8 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ)))) := by
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have hcomp := tendsto_delta_div_asymptotic.comp h2m
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [delta_two_mul, rho_two_mul, deltaAsymptotic_def, Nat.cast_mul, Nat.cast_ofNat]
    have hsqrt : (Real.sqrt (2 * Real.pi * (2 * (m : ℝ)))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt]
    ring
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))).ne'

/-! ### 2. Theorem 2.1: Committee Lower Bound Parameterized by $k$ (Section 2, lines 197–201) -/

/-- Even committee parameter $k_{\mathrm{even}} = 2\,\lfloor (k + 1) / 2\rfloor$ associated to any
$k \in \mathbb{N}$. -/
def evenCommitteeSize (k : ℕ) : ℕ :=
  2 * ((k + 1) / 2)

/-- Hypercube dimension $N(k) = (k_{\mathrm{even}} + 1)^2 + 1 > (k_{\mathrm{even}} + 1)^2$ for the
second-proof construction at committee size $k$. -/
def pessimalCommitteeDim (k : ℕ) : ℕ :=
  (evenCommitteeSize k + 1) ^ 2 + 1

/-- Candidate type for `pessimalCommitteeElection k`. -/
abbrev PessimalCommitteeCandidate (k : ℕ) : Type :=
  SecondProofCandidate (pessimalCommitteeDim k) (evenCommitteeSize k)

/-- Voter type for `pessimalCommitteeElection k`. -/
abbrev PessimalCommitteeVoter (k : ℕ) : Type :=
  (Fin (pessimalCommitteeDim k) → Bool) × Bool

instance instNonemptyPessimalCommitteeCandidate (k : ℕ) :
    Nonempty (PessimalCommitteeCandidate k) := by
  apply nonempty_secondProofCandidate
  dsimp [pessimalCommitteeDim, evenCommitteeSize]
  nlinarith

instance instNonemptyPessimalCommitteeVoter (k : ℕ) :
    Nonempty (PessimalCommitteeVoter k) :=
  ⟨(fun _ ↦ false, false)⟩

/-- The explicit pessimal election for committee size $k \in \mathbb{N}$, defined via the
streamlined construction of Section 4 at even committee size $2\,\lfloor (k + 1) / 2\rfloor$. -/
def pessimalCommitteeElection (k : ℕ) :
    Election (PessimalCommitteeCandidate k) (PessimalCommitteeVoter k) :=
  secondProofElection (pessimalCommitteeDim k) (evenCommitteeSize k)

/-- In `pessimalCommitteeElection k`, against any committee `S` of size `S.card ≤ k`, there exists
a candidate `a ∉ S` that beats every `b ∈ S` with vote fraction equal to `1 / 2 + delta k`. -/
theorem pessimalCommitteeElection_exists_beater (k : ℕ)
    (S : Finset (PessimalCommitteeCandidate k)) (hS : S.card ≤ k) :
    ∃ a : PessimalCommitteeCandidate k, a ∉ S ∧
      ∀ b ∈ S,
        (pessimalCommitteeElection k).voteFraction a b = 1 / 2 + delta k := by
  let m := (k + 1) / 2
  have hk_even : evenCommitteeSize k = 2 * m := rfl
  have hS_even : S.card ≤ evenCommitteeSize k := by
    dsimp [evenCommitteeSize]
    omega
  have hN : evenCommitteeSize k * (evenCommitteeSize k + 1) < pessimalCommitteeDim k := by
    dsimp [pessimalCommitteeDim]
    nlinarith
  obtain ⟨a, haS, hbeat⟩ := second_proof_committee_lower_bound hk_even hN S hS_even
  refine ⟨a, haS, fun b hb ↦ ?_⟩
  change (secondProofElection (pessimalCommitteeDim k) (evenCommitteeSize k)).voteFraction a b =
    1 / 2 + delta k
  rw [hbeat b hb, hk_even, rho_two_mul, delta_def]

/-- **Theorem 2.1 (Section 2, lines 197–201 of `arXiv:2608.06872v1`)**:
For all $k \ge 1$, there exists a finite election $E$ such that for all committees $S$ of $k$
candidates (`S.card = k`, and more generally `S.card ≤ k`), there exists a candidate $a \notin S$
such that for all $b \in S$,
$$\frac{1}{n}|a \succ b| \ge \frac{1}{2} + \delta_k,$$
where $\delta_k \sim \frac{1}{4\sqrt{2\pi k}}$ as $k \to \infty$. -/
theorem thm_committee_lower_bound :
    delta ~[atTop] deltaAsymptotic ∧
      ∀ k : ℕ, 1 ≤ k →
        ∀ S : Finset (PessimalCommitteeCandidate k), S.card ≤ k →
          ∃ a : PessimalCommitteeCandidate k, a ∉ S ∧
            ∀ b ∈ S, 1 / 2 + delta k ≤ (pessimalCommitteeElection k).voteFraction a b :=
  ⟨delta_isEquivalent, fun k _ S hS ↦ by
    obtain ⟨a, haS, hbeat⟩ := pessimalCommitteeElection_exists_beater k S hS
    exact ⟨a, haS, fun b hb ↦ (hbeat b hb).ge⟩⟩

/-! ### 3. Theorem 1.2: $\Omega(1/\varepsilon^2)$ Lower Bound -/

/-- Half-committee parameter $m(\varepsilon) = \lfloor \frac{1}{64\pi \varepsilon^2} -
\frac{1}{2}\rfloor_+$ chosen so that $2m(\varepsilon) + 1 \le \frac{1}{32\pi \varepsilon^2}$
whenever $32\pi \varepsilon^2 \le 1$. -/
def pessimalHalfK (ε : ℝ) : ℕ :=
  ⌊1 / (64 * Real.pi * ε ^ 2) - 1 / 2⌋₊

/-- Even committee size $k(\varepsilon) = 2\,m(\varepsilon)$ for `pessimalElection ε`. -/
def pessimalEvenK (ε : ℝ) : ℕ :=
  2 * pessimalHalfK ε

/-- Hypercube dimension $N(\varepsilon) = (k(\varepsilon) + 1)^2 + 1$ for `pessimalElection ε`. -/
def pessimalDim (ε : ℝ) : ℕ :=
  (pessimalEvenK ε + 1) ^ 2 + 1

/-- Candidate type for `pessimalElection ε`. -/
abbrev PessimalCandidate (ε : ℝ) : Type :=
  SecondProofCandidate (pessimalDim ε) (pessimalEvenK ε)

/-- Voter type for `pessimalElection ε`. -/
abbrev PessimalVoter (ε : ℝ) : Type :=
  (Fin (pessimalDim ε) → Bool) × Bool

instance instNonemptyPessimalCandidate (ε : ℝ) : Nonempty (PessimalCandidate ε) := by
  apply nonempty_secondProofCandidate
  dsimp [pessimalDim, pessimalEvenK]
  nlinarith

instance instNonemptyPessimalVoter (ε : ℝ) : Nonempty (PessimalVoter ε) :=
  ⟨(fun _ ↦ false, false)⟩

/-- The concrete pessimal election for margin relaxation $\varepsilon > 0$ (Theorem 1.2, lines
119–121 of `arXiv:2608.06872v1`). -/
def pessimalElection (ε : ℝ) : Election (PessimalCandidate ε) (PessimalVoter ε) :=
  secondProofElection (pessimalDim ε) (pessimalEvenK ε)

/-- When $32\pi (2m + 1) \varepsilon^2 \le 1$ and $\varepsilon > 0$, the margin parameter
$\delta_{2m}$ strictly exceeds $\varepsilon$: $\varepsilon < \delta_{2m}$. -/
theorem eps_lt_delta_two_mul_of_le {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hle : 2 * (m : ℝ) + 1 ≤ 1 / (32 * Real.pi * ε ^ 2)) :
    ε < delta (2 * m) := by
  refine lt_of_le_of_lt ?_ (delta_two_mul_gt m)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2m1 : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hden_pos : 0 < 32 * Real.pi * ε ^ 2 := by positivity
  have hmul : (2 * (m : ℝ) + 1) * (32 * Real.pi * ε ^ 2) ≤ 1 :=
    (le_div_iff₀ hden_pos).mp hle
  have hsq : (ε * (4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1)))) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hprod_pos : 0 ≤ 4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1)) := by positivity
  have hprod_le : ε * (4 * Real.sqrt (2 * Real.pi * (2 * (m : ℝ) + 1))) ≤ 1 := by
    nlinarith [mul_nonneg hε.le hprod_pos]
  exact (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))).mpr hprod_le

/-- In `pessimalElection ε`, no committee `S` of size `S.card ≤ pessimalEvenK ε` is a
`(1 / 2 - ε)`-dominating set when `0 < ε` and `32 * π * ε ^ 2 ≤ 1`. -/
theorem not_isApproxDominatingSet_pessimalElection_of_card_le {ε : ℝ} (hε : 0 < ε)
    (hsmall : 32 * Real.pi * ε ^ 2 ≤ 1) (S : Finset (PessimalCandidate ε))
    (hS : S.card ≤ pessimalEvenK ε) :
    ¬ (pessimalElection ε).IsApproxDominatingSet ε S := by
  let m := pessimalHalfK ε
  have hk : pessimalEvenK ε = 2 * m := rfl
  have hN : pessimalEvenK ε * (pessimalEvenK ε + 1) < pessimalDim ε := by
    dsimp [pessimalDim]
    nlinarith
  obtain ⟨a, haS, hbeat⟩ := second_proof_committee_lower_bound hk hN S hS
  apply (pessimalElection ε).not_isApproxDominatingSet_of_exists_beater
  refine ⟨a, haS, fun b hb ↦ ?_⟩
  change 1 / 2 + ε < (secondProofElection (pessimalDim ε) (pessimalEvenK ε)).voteFraction a b
  rw [hbeat b hb, hk, ← delta_two_mul]
  have hnonneg : 0 ≤ 1 / (64 * Real.pi * ε ^ 2) - 1 / 2 := by
    have hden : 0 < 64 * Real.pi * ε ^ 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ zero_lt_two hden]
    linarith
  have hm_le : (m : ℝ) ≤ 1 / (64 * Real.pi * ε ^ 2) - 1 / 2 :=
    Nat.floor_le hnonneg
  have h2m1_le : 2 * (m : ℝ) + 1 ≤ 1 / (32 * Real.pi * ε ^ 2) := by
    have hden : (64 * Real.pi * ε ^ 2) ≠ 0 := by positivity
    have hden32 : (32 * Real.pi * ε ^ 2) ≠ 0 := by positivity
    have h2 : 2 * (1 / (64 * Real.pi * ε ^ 2) - 1 / 2) + 1 = 1 / (32 * Real.pi * ε ^ 2) := by
      field_simp [hden, hden32]
      ring
    linarith
  linarith [eps_lt_delta_two_mul_of_le hε h2m1_le]

/-- **Explicit non-asymptotic lower bound for `pessimalElection ε` (Theorem 1.2)**:
For every $\varepsilon > 0$ and every $(\frac{1}{2} - \varepsilon)$-dominating set $S$ in
`pessimalElection ε`,
$$1 \le S.\mathrm{card} \qquad \text{and} \qquad
  \frac{1}{32\pi \varepsilon^2} - 2 < (S.\mathrm{card} : \mathbb{R}).$$ -/
theorem card_gt_of_isApproxDominatingSet_pessimalElection {ε : ℝ} (hε : 0 < ε)
    {S : Finset (PessimalCandidate ε)}
    (hS : (pessimalElection ε).IsApproxDominatingSet ε S) :
    1 ≤ S.card ∧ 1 / (32 * Real.pi * ε ^ 2) - 2 < (S.card : ℝ) := by
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS.nonempty
  refine ⟨h1, ?_⟩
  rcases le_or_gt (32 * Real.pi * ε ^ 2) 1 with hsmall | hlarge
  · have hgt_nat : pessimalEvenK ε < S.card := by
      by_contra hle
      push Not at hle
      exact not_isApproxDominatingSet_pessimalElection_of_card_le hε hsmall S hle hS
    have hge_nat : 2 * pessimalHalfK ε + 1 ≤ S.card := hgt_nat
    have hge_real : 2 * (pessimalHalfK ε : ℝ) + 1 ≤ (S.card : ℝ) := by
      exact_mod_cast hge_nat
    have hlt_floor :
        1 / (64 * Real.pi * ε ^ 2) - 1 / 2 < (pessimalHalfK ε : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hden64 : (64 * Real.pi * ε ^ 2) ≠ 0 := by positivity
    have hden32 : (32 * Real.pi * ε ^ 2) ≠ 0 := by positivity
    have hhalf_eq :
        2 * (1 / (64 * Real.pi * ε ^ 2) - 1 / 2) = 1 / (32 * Real.pi * ε ^ 2) - 1 := by
      field_simp [hden64, hden32]
      ring
    linarith
  · have hdiv_lt : 1 / (32 * Real.pi * ε ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr hlarge
    have h1_real : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
    linarith

/-- Explicit $o(1)$ relative error function $\mathrm{mainError}(\varepsilon) = -64\pi \varepsilon^2$
for Theorem 1.2. -/
def mainError (ε : ℝ) : ℝ :=
  -64 * Real.pi * ε ^ 2

/-- Definitional unfolding of `mainError`. -/
theorem mainError_def (ε : ℝ) : mainError ε = -64 * Real.pi * ε ^ 2 :=
  rfl

/-- As $\varepsilon \to 0$, the relative error $\mathrm{mainError}(\varepsilon)$ tends to $0$. -/
theorem tendsto_mainError_nhds_zero : Tendsto mainError (𝓝 0) (𝓝 0) := by
  have hcont : Continuous mainError := by
    rw [show mainError = fun ε ↦ -64 * Real.pi * ε ^ 2 from funext mainError_def]
    fun_prop
  simpa [mainError_def] using hcont.tendsto 0

/-- As $\varepsilon \to 0^+$, the relative error $\mathrm{mainError}(\varepsilon)$ tends to $0$. -/
theorem tendsto_mainError_nhdsGT_zero : Tendsto mainError (𝓝[>] 0) (𝓝 0) :=
  tendsto_mainError_nhds_zero.mono_left nhdsWithin_le_nhds

/-- **Theorem 1.2 (`\label{thm:main}`, Section 1, lines 119–121 of `arXiv:2608.06872v1`)**:
There exists an $o(1)$ relative error function `mainError : ℝ → ℝ` with
$\lim_{\varepsilon \to 0^+} \mathrm{mainError}(\varepsilon) = 0$ such that for every
$\varepsilon > 0$, in the finite election `pessimalElection ε`, all
$(\frac{1}{2} - \varepsilon)$-dominating sets $S$ have size at least
$$(1 + \mathrm{mainError}(\varepsilon))\,\frac{1}{32\pi \varepsilon^2}.$$ -/
theorem thm_main :
    Tendsto mainError (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε →
        ∀ S : Finset (PessimalCandidate ε),
          (pessimalElection ε).IsApproxDominatingSet ε S →
            (1 + mainError ε) * (1 / (32 * Real.pi * ε ^ 2)) ≤ (S.card : ℝ) := by
  refine ⟨tendsto_mainError_nhdsGT_zero, fun ε hε S hS ↦ ?_⟩
  have hgt := (card_gt_of_isApproxDominatingSet_pessimalElection hε hS).2
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hid :
      (1 + mainError ε) * (1 / (32 * Real.pi * ε ^ 2)) =
        1 / (32 * Real.pi * ε ^ 2) - 2 := by
    rw [mainError_def]
    field_simp [hpi, hε_ne]
    ring
  linarith

/-- Eventual $(1 - \eta)\frac{1}{32\pi \varepsilon^2}$ formulation of Theorem 1.2: for every
$\eta > 0$, for all sufficiently small $\varepsilon > 0$, every
$(\frac{1}{2} - \varepsilon)$-dominating set $S$ in `pessimalElection ε` satisfies
$$(1 - \eta)\,\frac{1}{32\pi \varepsilon^2} \le (S.\mathrm{card} : \mathbb{R}).$$ -/
theorem thm_main_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ S : Finset (PessimalCandidate ε),
        (pessimalElection ε).IsApproxDominatingSet ε S →
          (1 - η) * (1 / (32 * Real.pi * ε ^ 2)) ≤ (S.card : ℝ) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, -η < mainError ε :=
    (tendsto_mainError_nhdsGT_zero.eventually (eventually_gt_nhds (neg_lt_zero.mpr hη)))
  filter_upwards [hev, self_mem_nhdsWithin] with ε herr hε S hS
  have hε_pos : 0 < ε := hε
  have hmain := thm_main.2 ε hε_pos S hS
  have hpos : 0 < 1 / (32 * Real.pi * ε ^ 2) := by positivity
  nlinarith

/-! ### 4. Intended-Domain Non-Vacuity Checks -/

private lemma le_card_secondProofCandidate {N k : ℕ} (hN : k + 1 ≤ N) :
    N ≤ Fintype.card (SecondProofCandidate N k) := by
  classical
  have hex : ∀ j : Fin N, ∃ A : Finset (Fin N), j ∈ A ∧ A.card = k + 1 := fun j ↦ by
    have hsub : ({j} : Finset (Fin N)).card ≤ k + 1 := by
      rw [Finset.card_singleton]
      omega
    obtain ⟨A, hjA, hAcard⟩ :=
      Finset.exists_superset_card_eq hsub (by simpa [Fintype.card_fin] using hN)
    exact ⟨A, hjA (Finset.mem_singleton_self j), hAcard⟩
  choose A hjA hAcard using hex
  let f : Fin N → SecondProofCandidate N k := fun j ↦ ⟨(A j, j), hAcard j, hjA j⟩
  have hf : Function.Injective f := fun j₁ j₂ h ↦
    congrArg SecondProofCandidate.coord h
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The candidate set of `pessimalCommitteeElection k` contains strictly more than `k`
candidates, guaranteeing the existence of `k`-candidate committees `S` (`S.card = k`). -/
theorem card_pessimalCommitteeCandidate_gt (k : ℕ) :
    k < Fintype.card (PessimalCommitteeCandidate k) ∧
      ∃ S : Finset (PessimalCommitteeCandidate k), S.card = k := by
  have hN : evenCommitteeSize k + 1 ≤ pessimalCommitteeDim k := by
    dsimp [pessimalCommitteeDim]
    nlinarith
  have hk_dim : k < pessimalCommitteeDim k := by
    have hk_even : k ≤ evenCommitteeSize k := by
      dsimp [evenCommitteeSize]
      omega
    omega
  have hcard_gt : k < Fintype.card (PessimalCommitteeCandidate k) :=
    hk_dim.trans_le (le_card_secondProofCandidate hN)
  obtain ⟨S, -, hScard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (PessimalCommitteeCandidate k)))
      (by simpa [Finset.card_univ] using hcard_gt.le)
  exact ⟨hcard_gt, S, hScard⟩

/-- For every `ε : ℝ`, `PessimalCandidate ε` has at least two distinct candidates (and strictly
more than `pessimalEvenK ε` candidates), guaranteeing `Nontrivial (PessimalCandidate ε)` and
non-vacuity of `thm_main`. -/
theorem card_pessimalCandidate_ge (ε : ℝ) :
    2 ≤ Fintype.card (PessimalCandidate ε) ∧
      pessimalEvenK ε < Fintype.card (PessimalCandidate ε) := by
  have hN : pessimalEvenK ε + 1 ≤ pessimalDim ε := by
    dsimp [pessimalDim]
    nlinarith
  have hcard := le_card_secondProofCandidate hN
  have h2 : 2 ≤ pessimalDim ε := by
    dsimp [pessimalDim]
    nlinarith
  have heven : pessimalEvenK ε < pessimalDim ε := by
    dsimp [pessimalDim]
    nlinarith
  exact ⟨h2.trans hcard, heven.trans_le hcard⟩

end Papers.arxiv_2608_06872
