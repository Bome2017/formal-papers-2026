module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, "Sharper Zarankiewicz and
   Diagonal Bipartite Ramsey Bounds", arXiv:2609.32937, https://arxiv.org/abs/2609.32937.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32937.CoarseCriterion
public import Papers.arxiv_2609_32937.LinkStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The One-Step Density Theorem and Biclique Potential Criterion

This module formalizes under standard Lean axioms the one-step density theorem, the balanced
biclique potential criterion, and its fixed-density specialization for bipartite graphs.

## Main declarations

- `Papers.arxiv_2609_32937.bipDensity_pos_of_potentialThreshold_lt`,
  `Papers.arxiv_2609_32937.bipDensity_lt_one_of_potentialThreshold_lt`,
  `Papers.arxiv_2609_32937.two_pow_39_lt_of_uncorrectedPotential_le`,
  `Papers.arxiv_2609_32937.densityWeight_gt_two_pow_40_div`: preliminary density and parameter
  bounds forced by `potentialThreshold k < potential k G` and
  `uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1)`.
- `Papers.arxiv_2609_32937.log_potential_residualLink_add_ge_of_le_half_one_add`,
  `Papers.arxiv_2609_32937.log_potential_residualLink_add_ge_of_half_one_add_lt`,
  `Papers.arxiv_2609_32937.log_potential_residualLink_add_ge`: pointwise logarithmic residual
  lower bounds across low-density and high-density full links.
- `Papers.arxiv_2609_32937.edgeExpectation_log_potential_residualLink_add_ge`,
  `Papers.arxiv_2609_32937.one_step_expected_reduction`,
  `Papers.arxiv_2609_32937.one_step_expected_gt_threshold`,
  `Papers.arxiv_2609_32937.exists_adj_potential_residualLink_gt`: logarithmic and arithmetic
  one-step density inequalities and existence of a threshold-preserving residual link.
- `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_potential_gt`,
  `Papers.arxiv_2609_32937.isContained_completeBipartiteGraph_of_fixed_density`: inductive
  biclique potential criterion and fixed-density balanced biclique containment theorem.

## Source correspondence

All declarations correspond to `bipartite_ramsey.tex`:

- Section 1 & Section 6.2: `isContained_completeBipartiteGraph_of_fixed_density`.
- Section 2.3: `one_step_expected_reduction`,
  `one_step_expected_gt_threshold`, `exists_adj_potential_residualLink_gt`.
- Section 6.1: preliminary parameter bounds, pointwise logarithmic bounds, and
  averaging proof.
- Section 6.2:
  `isContained_completeBipartiteGraph_of_potential_gt`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2609_32937

/-! ### 1. Preliminary Bounds from the Potential and Uncorrected Potential Hypotheses -/

section PreliminaryBounds

/-- Exceeding the inductive potential threshold forces positive bipartite edge density. -/
theorem bipDensity_pos_of_potentialThreshold_lt {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} {G : SimpleGraph (L ⊕ R)} (hP : potentialThreshold k < potential k G) :
    0 < bipDensity G := by
  have hpos : 0 < potential k G := (potentialThreshold_pos k).trans hP
  exact (bipDensity_pos_iff G).mpr (bipEdges_nonempty_of_potential_pos hpos)

/-- Exceeding the inductive potential threshold forces bipartite edge density strictly below `1`. -/
theorem bipDensity_lt_one_of_potentialThreshold_lt {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} {G : SimpleGraph (L ⊕ R)} (hP : potentialThreshold k < potential k G) :
    bipDensity G < 1 := by
  refine lt_of_le_of_ne (bipDensity_le_one G) fun h1 ↦ ?_
  have hpos : 0 < potential k G := (potentialThreshold_pos k).trans hP
  rw [potential_eq_zero_of_bipDensity_eq_one k h1] at hpos
  exact lt_irrefl 0 hpos

/-- Every inductive potential threshold `potentialThreshold k` is strictly less than `2 ^ 41`. -/
theorem potentialThreshold_lt_two_pow_41 (k : ℕ) : potentialThreshold k < (2 : ℝ) ^ 41 := by
  rw [potentialThreshold_def, potentialBase_def]
  exact threshold_exp_lt_two_pow_41 k

/-- The density weight `densityWeight ρ` is at most `1` whenever `0 ≤ ρ ≤ 1`. -/
theorem densityWeight_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : densityWeight ρ ≤ 1 := by
  rw [densityWeight_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr h1
  have hprod_nn : 0 ≤ ρ * (1 - ρ) := mul_nonneg h0 h1ρ
  have hprod_le : ρ * (1 - ρ) ≤ 1 := by nlinarith
  exact pow_le_one₀ hprod_nn hprod_le

/-- The corrected potential never exceeds the uncorrected potential. -/
theorem potential_le_uncorrectedPotential {L R : Type*} [Fintype L] [Fintype R]
    (k : ℕ) (G : SimpleGraph (L ⊕ R)) : potential k G ≤ uncorrectedPotential k G := by
  rw [potential_def]
  exact mul_le_of_le_one_right (uncorrectedPotential_nonneg k G)
    (densityWeight_le_one (bipDensity_nonneg G) (bipDensity_le_one G))

/-- Under `potentialThreshold k < potential k G` and `uncorrectedPotential k G ≤ 2 * (k - 1)`,
the parameter `k` satisfies `2 ^ 39 < k`. -/
theorem two_pow_39_lt_of_uncorrectedPotential_le {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hP : potentialThreshold k < potential k G) :
    (2 : ℝ) ^ 39 < (k : ℝ) := by
  have hbase : (2 : ℝ) ^ 40 ≤ potentialThreshold k := by
    simpa only [potentialBase_def] using potentialBase_le_potentialThreshold k
  have hle : potential k G ≤ uncorrectedPotential k G := potential_le_uncorrectedPotential k G
  have h2k : (2 : ℝ) ^ 40 < 2 * (k : ℝ) := by linarith
  have h2pow : (2 : ℝ) ^ 40 = 2 * (2 : ℝ) ^ 39 := by norm_num
  linarith

/-- Under `potentialThreshold k < potential k G` and `uncorrectedPotential k G ≤ 2 * (k - 1)`,
the parent density satisfies `2 ^ 40 / (2 * k) < (bipDensity G * (1 - bipDensity G)) ^ 20`. -/
theorem densityWeight_gt_two_pow_40_div {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hP : potentialThreshold k < potential k G) :
    (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (bipDensity G * (1 - bipDensity G)) ^ 20 := by
  have hk39 : (2 : ℝ) ^ 39 < (k : ℝ) := two_pow_39_lt_of_uncorrectedPotential_le hB hP
  have hkpos : 0 < 2 * (k : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 39 by norm_num]
  have hρ0 : 0 < bipDensity G := bipDensity_pos_of_potentialThreshold_lt hP
  have hρ1 : bipDensity G < 1 := bipDensity_lt_one_of_potentialThreshold_lt hP
  have hwpos : 0 < (bipDensity G * (1 - bipDensity G)) ^ 20 := by positivity
  have hbase : (2 : ℝ) ^ 40 ≤ potentialThreshold k := by
    simpa only [potentialBase_def] using potentialBase_le_potentialThreshold k
  have hB2k : uncorrectedPotential k G < 2 * (k : ℝ) := by linarith
  have hmul : potential k G < 2 * (k : ℝ) * (bipDensity G * (1 - bipDensity G)) ^ 20 := by
    rw [potential_def, densityWeight_def]
    exact mul_lt_mul_of_pos_right hB2k hwpos
  rw [div_lt_iff₀ hkpos, mul_comm _ (2 * (k : ℝ))]
  exact hbase.trans_lt (hP.trans hmul)

/-- For `2 ≤ k`, `potentialThreshold k < potential k G` ensures
`potentialThreshold (k - 1) < potential k G - potentialThreshold (k - 1) / k ^ 2`. -/
theorem potentialThreshold_sub_one_lt_sub {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (L ⊕ R)}
    (hP : potentialThreshold k < potential k G) :
    potentialThreshold (k - 1) < potential k G - potentialThreshold (k - 1) / (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiv : 0 < 1 / (k : ℝ) ^ 2 := by positivity
  have hexp : 1 + 1 / (k : ℝ) ^ 2 < Real.exp (1 / (k : ℝ) ^ 2) := by
    rw [add_comm]
    exact Real.add_one_lt_exp hdiv.ne'
  have hFprev : 0 < potentialThreshold (k - 1) := potentialThreshold_pos (k - 1)
  have hmul : potentialThreshold (k - 1) * (1 + 1 / (k : ℝ) ^ 2) < potentialThreshold k := by
    rw [potentialThreshold_succ hk]
    exact mul_lt_mul_of_pos_left hexp hFprev
  linarith [show potentialThreshold (k - 1) * (1 + 1 / (k : ℝ) ^ 2) =
    potentialThreshold (k - 1) + potentialThreshold (k - 1) / (k : ℝ) ^ 2 by ring]

end PreliminaryBounds

/-! ### 2. Residual Link Identities and Pointwise Logarithmic Lower Bound -/

section PointwiseLogBound

/-- Relating `uncorrectedPotential (k + 19)` and `uncorrectedPotential (k - 1)` on a residual
link when `1 ≤ k`. -/
theorem uncorrectedPotential_add_nineteen_residualLink {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    uncorrectedPotential (k + 19) (residualLink G x y) =
      uncorrectedPotential (k - 1) (residualLink G x y) * (residualLinkDensity G x y) ^ 20 := by
  rw [uncorrectedPotential_def, uncorrectedPotential_def, residualLinkDensity_def, mul_assoc,
    ← pow_add, show k - 1 + 20 = k + 19 by omega]

/-- Relating `potential (k - 1)` and `uncorrectedPotential (k + 19)` on a residual link when
`1 ≤ k`. -/
theorem potential_sub_one_residualLink_eq {L R : Type*} [Fintype L] [Fintype R]
    {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (L ⊕ R)) (x : L) (y : R) :
    potential (k - 1) (residualLink G x y) =
      uncorrectedPotential (k + 19) (residualLink G x y) *
        (1 - residualLinkDensity G x y) ^ 20 := by
  rw [potential_eq, uncorrectedPotential_def, residualLinkDensity_def,
    show k - 1 + 20 = k + 19 by omega]

/-- Low-density pointwise logarithmic residual bound for edges with
`fullLinkDensity G x y ≤ (1 + bipDensity G) / 2`. -/
theorem log_potential_residualLink_add_ge_of_le_half_one_add
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hP : potentialThreshold k < potential k G)
    {x : L} {y : R} (hxy : G.Adj (.inl x) (.inr y))
    (hq : fullLinkDensity G x y ≤ (1 + bipDensity G) / 2) :
    Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
        (fullLinkDensity G x y) ^ (k + 19) * (1 - bipDensity G) ^ 20) -
      20 / (1 - bipDensity G) * (fullLinkDensity G x y - bipDensity G) -
      40 / (1 - bipDensity G) ^ 2 * (fullLinkDensity G x y - bipDensity G) ^ 2 ≤
    Real.log (potential (k - 1) (residualLink G x y) +
      potentialThreshold (k - 1) / (k : ℝ) ^ 2) := by
  set ρ := bipDensity G
  set q := fullLinkDensity G x y
  set q' := residualLinkDensity G x y
  set H := harmonicMean (rightDeg G y) (leftDeg G x)
  set ε := potentialThreshold (k - 1) / (k : ℝ) ^ 2
  have hρ0 : 0 < ρ := bipDensity_pos_of_potentialThreshold_lt hP
  have hρ1 : ρ < 1 := bipDensity_lt_one_of_potentialThreshold_lt hP
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hk39 : (2 : ℝ) ^ 39 < (k : ℝ) := two_pow_39_lt_of_uncorrectedPotential_le hB hP
  have hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20 :=
    densityWeight_gt_two_pow_40_div hB hP
  have hF : (2 : ℝ) ^ 40 ≤ potentialThreshold (k - 1) := by
    simpa only [potentialBase_def] using potentialBase_le_potentialThreshold (k - 1)
  have hq0 : 0 < q := fullLinkDensity_pos_of_adj hxy
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hH : 0 < H :=
    harmonicMean_pos_iff.mpr
      ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hxy),
        Nat.cast_pos.mpr (leftDeg_pos_of_adj hxy)⟩
  have hdel : H * q ^ (k + 19) ≤
      uncorrectedPotential (k + 19) (residualLink G x y) +
        5 * ((k : ℝ) + 19) * q ^ (k + 18) := by
    have h := harmonicMean_mul_fullLinkDensity_pow_le hxy (by omega : 1 ≤ k + 19)
    have hcast : ((k + 19 : ℕ) : ℝ) = (k : ℝ) + 19 := by push_cast; ring
    have hpow : k + 19 - 1 = k + 18 := by omega
    rw [hcast, hpow] at h
    exact h.trans (add_le_add_right (min_le_right _ _) _)
  have hsml : 5 * ((k : ℝ) + 19) * q ^ (k + 18) ≤ ε :=
    small_deletion_bound hF hρ0 hρ1 hq0.le hq hρk hk39
  have hstep1 : H * q ^ (k + 19) ≤ uncorrectedPotential (k + 19) (residualLink G x y) + ε := by
    linarith
  have h1q20_nn : 0 ≤ (1 - q) ^ 20 := by positivity
  have h1q20_le1 : (1 - q) ^ 20 ≤ 1 := pow_le_one₀ h1q.le (by linarith)
  have h1q_le_q' : (1 - q) ^ 20 ≤ (1 - q') ^ 20 :=
    pow_le_pow_left₀ h1q.le (sub_le_sub_left (residualLinkDensity_le_fullLinkDensity hxy) 1) 20
  have hS_eq : potential (k - 1) (residualLink G x y) =
      uncorrectedPotential (k + 19) (residualLink G x y) * (1 - q') ^ 20 :=
    potential_sub_one_residualLink_eq (by omega : 1 ≤ k) G x y
  have hε_pos : 0 < ε := div_pos (potentialThreshold_pos (k - 1)) (by positivity)
  have hprod_le : H * q ^ (k + 19) * (1 - q) ^ 20 ≤
      potential (k - 1) (residualLink G x y) + ε := by
    have hmul := mul_le_mul_of_nonneg_right hstep1 h1q20_nn
    have hterm1 : uncorrectedPotential (k + 19) (residualLink G x y) * (1 - q) ^ 20 ≤
        potential (k - 1) (residualLink G x y) := by
      rw [hS_eq]
      exact mul_le_mul_of_nonneg_left h1q_le_q' (uncorrectedPotential_nonneg _ _)
    have hterm2 : ε * (1 - q) ^ 20 ≤ ε := mul_le_of_le_one_right hε_pos.le h1q20_le1
    linarith [show (uncorrectedPotential (k + 19) (residualLink G x y) + ε) * (1 - q) ^ 20 =
      uncorrectedPotential (k + 19) (residualLink G x y) * (1 - q) ^ 20 + ε * (1 - q) ^ 20 by
      ring]
  have hHq_pos : 0 < H * q ^ (k + 19) := mul_pos hH (pow_pos hq0 _)
  have hlog_cmp : Real.log (H * q ^ (k + 19) * (1 - q) ^ 20) ≤
      Real.log (potential (k - 1) (residualLink G x y) + ε) :=
    Real.log_le_log (mul_pos hHq_pos (pow_pos h1q 20)) hprod_le
  have hlog_q : Real.log (H * q ^ (k + 19) * (1 - q) ^ 20) =
      Real.log (H * q ^ (k + 19)) + 20 * Real.log (1 - q) := by
    rw [Real.log_mul hHq_pos.ne' (pow_pos h1q 20).ne', Real.log_pow]
    push_cast; ring
  have hlog_ρ : Real.log (H * q ^ (k + 19) * (1 - ρ) ^ 20) =
      Real.log (H * q ^ (k + 19)) + 20 * Real.log (1 - ρ) := by
    rw [Real.log_mul hHq_pos.ne' (pow_pos h1ρ 20).ne', Real.log_pow]
    push_cast; ring
  have htaylor := twenty_mul_log_one_sub_ge hρ1 hq
  have halg1 : 20 * (q - ρ) / (1 - ρ) = 20 / (1 - ρ) * (q - ρ) := by ring
  have halg2 : 40 * (q - ρ) ^ 2 / (1 - ρ) ^ 2 = 40 / (1 - ρ) ^ 2 * (q - ρ) ^ 2 := by ring
  linarith

/-- High-density pointwise logarithmic residual bound for edges with
`(1 + bipDensity G) / 2 < fullLinkDensity G x y`. -/
theorem log_potential_residualLink_add_ge_of_half_one_add_lt
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} {x : L} {y : R}
    (hBres_xy : uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G)
    (hxy : G.Adj (.inl x) (.inr y))
    (hq : (1 + bipDensity G) / 2 < fullLinkDensity G x y) :
    Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
        (fullLinkDensity G x y) ^ (k + 19) * (1 - bipDensity G) ^ 20) -
      12 * Real.log (2 * (k : ℝ)) / (1 - bipDensity G) ^ 2 *
        (fullLinkDensity G x y - bipDensity G) ^ 2 ≤
    Real.log (potential (k - 1) (residualLink G x y) +
      potentialThreshold (k - 1) / (k : ℝ) ^ 2) := by
  set ρ := bipDensity G
  set q := fullLinkDensity G x y
  set H := harmonicMean (rightDeg G y) (leftDeg G x)
  set ε := potentialThreshold (k - 1) / (k : ℝ) ^ 2
  have hρ0 : 0 < ρ := bipDensity_pos_of_potentialThreshold_lt hP
  have hρ1 : ρ < 1 := bipDensity_lt_one_of_potentialThreshold_lt hP
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hH : 0 < H :=
    harmonicMean_pos_iff.mpr
      ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hxy),
        Nat.cast_pos.mpr (leftDeg_pos_of_adj hxy)⟩
  have hq0 : 0 < q := fullLinkDensity_pos_of_adj hxy
  have hdel : H * q ^ (k + 19) ≤ uncorrectedPotential (k + 19) (residualLink G x y) + 2 :=
    (harmonicMean_mul_fullLinkDensity_pow_le hxy (by omega : 1 ≤ k + 19)).trans
      (add_le_add_right (min_le_left _ _) _)
  have hB19 : uncorrectedPotential (k + 19) (residualLink G x y) ≤
      uncorrectedPotential (k - 1) (residualLink G x y) := by
    rw [uncorrectedPotential_add_nineteen_residualLink (by omega : 1 ≤ k) G x y]
    exact mul_le_of_le_one_right (uncorrectedPotential_nonneg _ _)
      (pow_le_one₀ (residualLinkDensity_nonneg G x y) (residualLinkDensity_le_one G x y))
  have hnum_le : H * q ^ (k + 19) * (1 - ρ) ^ 20 ≤ 2 * (k : ℝ) := by
    have hHq_le : H * q ^ (k + 19) ≤ 2 * (k : ℝ) := by linarith
    have h1ρ20_le1 : (1 - ρ) ^ 20 ≤ 1 := pow_le_one₀ h1ρ.le (by linarith)
    exact (mul_le_of_le_one_right (by positivity) h1ρ20_le1).trans hHq_le
  have hF : (1 : ℝ) ≤ potentialThreshold (k - 1) := by
    have hbase : (2 : ℝ) ^ 40 ≤ potentialThreshold (k - 1) := by
      simpa only [potentialBase_def] using potentialBase_le_potentialThreshold (k - 1)
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
  have hε_ge : 1 / (k : ℝ) ^ 2 ≤ ε := div_le_div_of_nonneg_right hF (by positivity)
  have hden_ge : 1 / (k : ℝ) ^ 2 ≤ potential (k - 1) (residualLink G x y) + ε := by
    linarith [potential_nonneg (k - 1) (residualLink G x y)]
  have hlog_num : Real.log (H * q ^ (k + 19) * (1 - ρ) ^ 20) ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_le_log (by positivity) hnum_le
  have hlog_den : Real.log (1 / (k : ℝ) ^ 2) ≤
      Real.log (potential (k - 1) (residualLink G x y) + ε) :=
    Real.log_le_log (by positivity) hden_ge
  have hdiff_eq : Real.log (2 * (k : ℝ)) - Real.log (1 / (k : ℝ) ^ 2) =
      Real.log (2 * (k : ℝ) ^ 3) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have hcube : Real.log (2 * (k : ℝ) ^ 3) ≤
      12 * Real.log (2 * (k : ℝ)) / (1 - ρ) ^ 2 * (q - ρ) ^ 2 :=
    log_two_mul_cube_le_quad hρ1 (by omega : 1 ≤ k) hq
  linarith

/-- Unified pointwise logarithmic lower bound across all bipartite edges `(.inl x, .inr y)` of
`G`. -/
theorem log_potential_residualLink_add_ge
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hBres : ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G)
    {x : L} {y : R} (hxy : G.Adj (.inl x) (.inr y)) :
    Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
        (fullLinkDensity G x y) ^ (k + 19) * (1 - bipDensity G) ^ 20) -
      20 / (1 - bipDensity G) * (fullLinkDensity G x y - bipDensity G) -
      (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - bipDensity G) ^ 2 *
        (fullLinkDensity G x y - bipDensity G) ^ 2 ≤
    Real.log (potential (k - 1) (residualLink G x y) +
      potentialThreshold (k - 1) / (k : ℝ) ^ 2) := by
  have hρ1 : bipDensity G < 1 := bipDensity_lt_one_of_potentialThreshold_lt hP
  have h1ρ : 0 < 1 - bipDensity G := sub_pos.mpr hρ1
  have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hsplit_quad :
      (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - bipDensity G) ^ 2 *
          (fullLinkDensity G x y - bipDensity G) ^ 2 =
        40 / (1 - bipDensity G) ^ 2 * (fullLinkDensity G x y - bipDensity G) ^ 2 +
          12 * Real.log (2 * (k : ℝ)) / (1 - bipDensity G) ^ 2 *
            (fullLinkDensity G x y - bipDensity G) ^ 2 := by
    ring
  rcases le_or_gt (fullLinkDensity G x y) ((1 + bipDensity G) / 2) with hq | hq
  · have h1 := log_potential_residualLink_add_ge_of_le_half_one_add hk hB hP hxy hq
    have hnonneg : 0 ≤ 12 * Real.log (2 * (k : ℝ)) / (1 - bipDensity G) ^ 2 *
        (fullLinkDensity G x y - bipDensity G) ^ 2 := by positivity
    linarith
  · have h2 := log_potential_residualLink_add_ge_of_half_one_add_lt hk (hBres x y hxy) hP hxy hq
    have hq_sub : 0 ≤ fullLinkDensity G x y - bipDensity G := by linarith
    have hlin_nn : 0 ≤ 20 / (1 - bipDensity G) * (fullLinkDensity G x y - bipDensity G) := by
      positivity
    have hquad_nn : 0 ≤ 40 / (1 - bipDensity G) ^ 2 *
        (fullLinkDensity G x y - bipDensity G) ^ 2 := by
      positivity
    linarith

end PointwiseLogBound

/-! ### 3. The One-Step Density Theorem -/

section OneStepTheorem

/-- Averaged logarithmic potential lower bound on `edgeExpectation`. -/
theorem edgeExpectation_log_potential_residualLink_add_ge
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hBres : ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G) :
    Real.log (potential k G) ≤
      edgeExpectation G (fun x y ↦
        Real.log (potential (k - 1) (residualLink G x y) +
          potentialThreshold (k - 1) / (k : ℝ) ^ 2)) := by
  set ρ := bipDensity G
  set ε := potentialThreshold (k - 1) / (k : ℝ) ^ 2
  have hρ0 : 0 < ρ := bipDensity_pos_of_potentialThreshold_lt hP
  have hρ1 : ρ < 1 := bipDensity_lt_one_of_potentialThreshold_lt hP
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hne : (bipEdges G).Nonempty := (bipDensity_pos_iff G).mp hρ0
  have hk39 : (2 : ℝ) ^ 39 < (k : ℝ) := two_pow_39_lt_of_uncorrectedPotential_le hB hP
  have hρk : (2 : ℝ) ^ 40 / (2 * (k : ℝ)) < (ρ * (1 - ρ)) ^ 20 :=
    densityWeight_gt_two_pow_40_div hB hP
  have havg_point :
      edgeExpectation G (fun x y ↦
          Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
              (fullLinkDensity G x y) ^ (k + 19) * (1 - ρ) ^ 20) -
            20 / (1 - ρ) * (fullLinkDensity G x y - ρ) -
            (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 *
              (fullLinkDensity G x y - ρ) ^ 2) ≤
        edgeExpectation G (fun x y ↦
          Real.log (potential (k - 1) (residualLink G x y) + ε)) :=
    edgeExpectation_mono fun p hp ↦
      log_potential_residualLink_add_ge hk hB hBres hP ((mem_bipEdges_iff G p).mp hp)
  rw [edgeExpectation_sub, edgeExpectation_sub, edgeExpectation_mul_const,
    edgeExpectation_mul_const] at havg_point
  have hlog_split :
      edgeExpectation G (fun x y ↦
          Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
            (fullLinkDensity G x y) ^ (k + 19) * (1 - ρ) ^ 20)) =
        edgeExpectation G (fun x y ↦
          Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
            (fullLinkDensity G x y) ^ (k + 19))) +
          Real.log ((1 - ρ) ^ 20) := by
    rw [← edgeExpectation_const (G := G) hne (Real.log ((1 - ρ) ^ 20)), ← edgeExpectation_add,
      edgeExpectation_def, edgeExpectation_def]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadj := (mem_bipEdges_iff G p).mp hp
    have hH : 0 < harmonicMean (rightDeg G p.2) (leftDeg G p.1) :=
      harmonicMean_pos_iff.mpr
        ⟨Nat.cast_pos.mpr (rightDeg_pos_of_adj hadj),
          Nat.cast_pos.mpr (leftDeg_pos_of_adj hadj)⟩
    have hq : 0 < fullLinkDensity G p.1 p.2 := fullLinkDensity_pos_of_adj hadj
    exact Real.log_mul (mul_pos hH (pow_pos hq _)).ne' (pow_pos h1ρ 20).ne'
  have hfull := edgeExpectation_log_harmonicMean_mul_pow_ge hρ0 (k + 19)
  have hlog_P :
      Real.log (potential k G) =
        Real.log (harmonicMean (Fintype.card L) (Fintype.card R) * ρ ^ (k + 19 + 1)) +
          Real.log ((1 - ρ) ^ 20) := by
    obtain ⟨⟨x₀, y₀⟩, _⟩ := hne
    have hHLR : 0 < harmonicMean (Fintype.card L) (Fintype.card R) :=
      harmonicMean_pos_iff.mpr
        ⟨Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩),
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y₀⟩)⟩
    rw [potential_eq, show k + 19 + 1 = k + 20 by omega,
      Real.log_mul (mul_pos hHLR (pow_pos hρ0 _)).ne' (pow_pos h1ρ 20).ne']
  have hmain_lower :
      Real.log (potential k G) + ((k : ℝ) + 19) * logGain G ≤
        edgeExpectation G (fun x y ↦
          Real.log (harmonicMean (rightDeg G y) (leftDeg G x) *
            (fullLinkDensity G x y) ^ (k + 19) * (1 - ρ) ^ 20)) := by
    rw [hlog_split, hlog_P]
    have hcast : ((k + 19 : ℕ) : ℝ) = (k : ℝ) + 19 := by push_cast; ring
    rw [hcast] at hfull
    linarith
  have hdelta : 0 ≤ logGain G := logGain_nonneg hρ0
  have hlog2k : 0 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have herr_sum :
      20 / (1 - ρ) * edgeExpectation G (fun x y ↦ fullLinkDensity G x y - ρ) +
        (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 *
          edgeExpectation G (fun x y ↦ (fullLinkDensity G x y - ρ) ^ 2) ≤
      (k : ℝ) * logGain G := by
    have h1 := mul_le_mul_of_nonneg_left (edgeExpectation_fullLinkDensity_sub_le_div hρ0)
      (by positivity : 0 ≤ 20 / (1 - ρ))
    have h2 := mul_le_mul_of_nonneg_left (edgeExpectation_fullLinkDensity_sub_sq_le_div hρ0)
      (by positivity : 0 ≤ (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2)
    have hlin := error_linear_add_quad_le hρ0.le hρ1 (k := k)
    have hM_nn : 0 ≤ (10 : ℝ) ^ 4 * logGain G / ρ ^ 5 := by positivity
    have hmul_lin := mul_le_mul_of_nonneg_right hlin hM_nn
    have hcoeff := error_coeff_bound_div hρ0 hρ1 hρk hk39
    have hmul_coeff := mul_le_mul_of_nonneg_right hcoeff hdelta
    have halg_l :
        (20 / (1 - ρ) + (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2) *
            ((10 : ℝ) ^ 4 * logGain G / ρ ^ 5) =
          20 / (1 - ρ) * ((10 : ℝ) ^ 4 * logGain G / ρ ^ 5) +
            (40 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 *
              ((10 : ℝ) ^ 4 * logGain G / ρ ^ 5) := by
      ring
    have halg_r :
        (60 + 12 * Real.log (2 * (k : ℝ))) / (1 - ρ) ^ 2 * ((10 : ℝ) ^ 4 * logGain G / ρ ^ 5) =
          ((10 ^ 4 : ℝ) * (1 / ρ ^ 5) / (1 - ρ) ^ 2 *
            (60 + 12 * Real.log (2 * (k : ℝ)))) * logGain G := by
      ring
    linarith
  linarith

/-- One-step expected potential reduction: under the parent and residual uncorrected-potential
bounds and `potentialThreshold k < potential k G`, the average corrected residual potential is at
least `potential k G - potentialThreshold (k - 1) / k ^ 2`. -/
theorem one_step_expected_reduction
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hBres : ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G) :
    potential k G - potentialThreshold (k - 1) / (k : ℝ) ^ 2 ≤
      edgeExpectation G (fun x y ↦ potential (k - 1) (residualLink G x y)) := by
  set ε := potentialThreshold (k - 1) / (k : ℝ) ^ 2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε_pos : 0 < ε := div_pos (potentialThreshold_pos (k - 1)) (by positivity)
  have hne : (bipEdges G).Nonempty :=
    bipEdges_nonempty_of_potential_pos ((potentialThreshold_pos k).trans hP)
  have hpos_val : ∀ p ∈ bipEdges G, 0 < potential (k - 1) (residualLink G p.1 p.2) + ε :=
    fun p _ ↦ add_pos_of_nonneg_of_pos (potential_nonneg (k - 1) (residualLink G p.1 p.2)) hε_pos
  have hjensen :
      edgeExpectation G (fun x y ↦ Real.log (potential (k - 1) (residualLink G x y) + ε)) ≤
        Real.log (edgeExpectation G (fun x y ↦ potential (k - 1) (residualLink G x y) + ε)) :=
    avg_log_le_log_avg hne hpos_val
  rw [edgeExpectation_add, edgeExpectation_const hne] at hjensen
  have hlog := (edgeExpectation_log_potential_residualLink_add_ge hk hB hBres hP).trans hjensen
  have hP_pos : 0 < potential k G := (potentialThreshold_pos k).trans hP
  have havg_pos : 0 < edgeExpectation G (fun x y ↦ potential (k - 1) (residualLink G x y)) + ε := by
    rw [edgeExpectation_def]
    have hnn : 0 ≤ (∑ p ∈ bipEdges G, potential (k - 1) (residualLink G p.1 p.2)) /
        (#(bipEdges G) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ potential_nonneg _ _) (Nat.cast_nonneg _)
    linarith
  have hval := (Real.log_le_log_iff hP_pos havg_pos).mp hlog
  linarith

/-- Strict threshold preservation in expectation: under the hypotheses of the one-step density
theorem, the average corrected residual potential exceeds `potentialThreshold (k - 1)`. -/
theorem one_step_expected_gt_threshold
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hBres : ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G) :
    potentialThreshold (k - 1) <
      edgeExpectation G (fun x y ↦ potential (k - 1) (residualLink G x y)) :=
  (potentialThreshold_sub_one_lt_sub hk hP).trans_le
    (one_step_expected_reduction hk hB hBres hP)

/-- Under the hypotheses of the one-step density theorem, there exists a bipartite edge
`G.Adj (.inl x) (.inr y)` whose residual link satisfies
`potentialThreshold (k - 1) < potential (k - 1) (residualLink G x y)`. -/
theorem exists_adj_potential_residualLink_gt
    {k : ℕ} (hk : 2 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)}
    (hB : uncorrectedPotential k G ≤ 2 * ((k : ℝ) - 1))
    (hBres : ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
      uncorrectedPotential (k - 1) (residualLink G x y) ≤ 2 * ((k : ℝ) - 2))
    (hP : potentialThreshold k < potential k G) :
    ∃ (x : L) (y : R), G.Adj (.inl x) (.inr y) ∧
      potentialThreshold (k - 1) < potential (k - 1) (residualLink G x y) := by
  have hne : (bipEdges G).Nonempty :=
    bipEdges_nonempty_of_potential_pos ((potentialThreshold_pos k).trans hP)
  obtain ⟨⟨x, y⟩, hmem, hgt⟩ :=
    exists_mem_bipEdges_gt_of_lt_edgeExpectation hne (one_step_expected_gt_threshold hk hB hBres hP)
  exact ⟨x, y, (mk_mem_bipEdges_iff G x y).mp hmem, hgt⟩

end OneStepTheorem

/-! ### 4. Biclique Potential Criterion and General Fixed-Density Corollary -/

section BicliqueCriterion

/-- Potential density criterion for balanced bicliques: for every `k ≥ 1` and every graph
`G : SimpleGraph (L ⊕ R)`, if `potentialThreshold k < potential k G`, then
`completeBipartiteGraph (Fin k) (Fin k) ⊑ G`. -/
theorem isContained_completeBipartiteGraph_of_potential_gt
    {k : ℕ} (hk : 1 ≤ k) {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hP : potentialThreshold k < potential k G) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ G := by
  induction k generalizing L R with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hρ : 0 < bipDensity G := bipDensity_pos_of_potentialThreshold_lt hP
      obtain ⟨⟨x, y⟩, hmem⟩ := (bipDensity_pos_iff G).mp hρ
      exact isContained_completeBipartiteGraph_one_one_of_adj ((mk_mem_bipEdges_iff G x y).mp hmem)
    | succ m =>
      by_cases hB : 2 * (((m + 2 : ℕ) : ℝ) - 1) < uncorrectedPotential (m + 2) G
      · exact isContained_completeBipartiteGraph_of_uncorrectedPotential_gt hk hB
      · have hBle : uncorrectedPotential (m + 2) G ≤ 2 * (((m + 2 : ℕ) : ℝ) - 1) := by
          linarith
        by_cases hres :
            ∃ (x : L) (y : R), G.Adj (.inl x) (.inr y) ∧
              2 * (((m + 1 : ℕ) : ℝ) - 1) < uncorrectedPotential (m + 1) (residualLink G x y)
        · obtain ⟨x, y, hadj, hBres⟩ := hres
          exact isContained_completeBipartiteGraph_succ_of_residualLink hadj
            (isContained_completeBipartiteGraph_of_uncorrectedPotential_gt
              (by omega : 1 ≤ m + 1) hBres)
        · push Not at hres
          have hBres_le :
              ∀ (x : L) (y : R), G.Adj (.inl x) (.inr y) →
                uncorrectedPotential ((m + 2) - 1) (residualLink G x y) ≤
                  2 * (((m + 2 : ℕ) : ℝ) - 2) := by
            intro x y hadj
            have hle := hres x y hadj
            have hcast : ((m + 2 : ℕ) : ℝ) - 2 = ((m + 1 : ℕ) : ℝ) - 1 := by
              push_cast; ring
            rw [hcast]
            exact hle
          obtain ⟨x, y, hadj, hPres⟩ :=
            exists_adj_potential_residualLink_gt (by omega : 2 ≤ m + 2) hBle hBres_le hP
          exact isContained_completeBipartiteGraph_succ_of_residualLink hadj
            (ih (by omega : 1 ≤ m + 1) hPres)

/-- Balanced-part potential threshold guarantee from the fixed-density lower bound on `N`. -/
theorem potentialThreshold_lt_potential_of_fixed_density
    {t N : ℕ} {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {G : SimpleGraph (L ⊕ R)} (h0 : 0 < bipDensity G) (h1 : bipDensity G < 1)
    (hN : (2 : ℝ) ^ 41 * (bipDensity G * (1 - bipDensity G)) ^ (-20 : ℤ) *
      (bipDensity G) ^ (-(t : ℤ)) ≤ (N : ℝ)) :
    potentialThreshold t < potential t G := by
  set ρ := bipDensity G
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr h1
  have hpow_pos : 0 < ρ ^ t * (ρ * (1 - ρ)) ^ 20 := by positivity
  have hN_mul : (2 : ℝ) ^ 41 * (ρ * (1 - ρ)) ^ (-20 : ℤ) * ρ ^ (-(t : ℤ)) *
      (ρ ^ t * (ρ * (1 - ρ)) ^ 20) ≤ (N : ℝ) * (ρ ^ t * (ρ * (1 - ρ)) ^ 20) :=
    mul_le_mul_of_nonneg_right hN hpow_pos.le
  have hz20 : (ρ * (1 - ρ)) ^ (-20 : ℤ) * (ρ * (1 - ρ)) ^ 20 = 1 := by
    rw [show (-20 : ℤ) = -(20 : ℕ) from rfl, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity)]
  have hzt : ρ ^ (-(t : ℤ)) * ρ ^ t = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hLHS :
      (2 : ℝ) ^ 41 * (ρ * (1 - ρ)) ^ (-20 : ℤ) * ρ ^ (-(t : ℤ)) *
          (ρ ^ t * (ρ * (1 - ρ)) ^ 20) =
        (2 : ℝ) ^ 41 := by
    calc (2 : ℝ) ^ 41 * (ρ * (1 - ρ)) ^ (-20 : ℤ) * ρ ^ (-(t : ℤ)) *
            (ρ ^ t * (ρ * (1 - ρ)) ^ 20)
        = (2 : ℝ) ^ 41 * ((ρ * (1 - ρ)) ^ (-20 : ℤ) * (ρ * (1 - ρ)) ^ 20) *
            (ρ ^ (-(t : ℤ)) * ρ ^ t) := by ring
      _ = (2 : ℝ) ^ 41 := by rw [hz20, hzt, mul_one, mul_one]
  have hRHS : (N : ℝ) * (ρ ^ t * (ρ * (1 - ρ)) ^ 20) = potential t G := by
    rw [potential_def, uncorrectedPotential_def, densityWeight_def, hL, hR,
      harmonicMean_self (Nat.cast_nonneg N)]
    ring
  rw [hLHS, hRHS] at hN_mul
  exact (potentialThreshold_lt_two_pow_41 t).trans_le hN_mul

/-- Fixed-density balanced biclique containment theorem: any graph on `L ⊕ R` with
`|L| = |R| = N`, `0 < bipDensity G < 1`, and
`2 ^ 41 * (bipDensity G * (1 - bipDensity G)) ^ (-20) * (bipDensity G) ^ (-t) ≤ N` contains
`completeBipartiteGraph (Fin t) (Fin t)` for every `t ≥ 1`. -/
theorem isContained_completeBipartiteGraph_of_fixed_density
    {t N : ℕ} (ht : 1 ≤ t) {L R : Type*} [Fintype L] [Fintype R]
    (hL : Fintype.card L = N) (hR : Fintype.card R = N)
    {G : SimpleGraph (L ⊕ R)} (h0 : 0 < bipDensity G) (h1 : bipDensity G < 1)
    (hN : (2 : ℝ) ^ 41 * (bipDensity G * (1 - bipDensity G)) ^ (-20 : ℤ) *
      (bipDensity G) ^ (-(t : ℤ)) ≤ (N : ℝ)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G :=
  isContained_completeBipartiteGraph_of_potential_gt ht
    (potentialThreshold_lt_potential_of_fixed_density hL hR h0 h1 hN)

end BicliqueCriterion

end Papers.arxiv_2609_32937
