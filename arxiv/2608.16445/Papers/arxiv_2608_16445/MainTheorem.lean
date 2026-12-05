module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanna Horbaczewska, Radosław Opoka,
   Łukasz Pawelec, "Dimension of the accumulation set of any hair for the exponential map",
   arXiv:2608.16445, https://arxiv.org/abs/2608.16445. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16445.KoebeAndDynamics
public import Papers.arxiv_2608_16445.LevelNCovering

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Main Hausdorff Dimension Theorem and Corollary for Exponential Itineraries

This module combines the lower dimension bound (`one_le_dimH_itinerarySet` in
`KoebeAndDynamics.lean`), the zero-dimensional exceptional-set reduction
(`dimH_goodItinerarySet_eq` in `BranchAndStayZeroDim.lean`), and the inductive multi-level
covering estimates (`levelNCell_diam_le`, `goodItinerarySet_subset_iUnion_levelNCell`, and
`tsum_levelNCell_le` in `LevelNCovering.lean`) to prove the main theorem and
corollary (`final.tex`, lines 130--139) of `arXiv:2608.16445`:

* `exists_iterRealExp_large_for_covering`: for every $\delta > 0$, there exists $N_M \ge 4$ such
  that $M = \exp^{[N_M]}(0)$ satisfies the small-tail threshold `\eqref{ineq:<<1}`.
* `dimH_itinerarySet_le_one`: for every itinerary $\mathbf{c} : \mathbb{N} \to
  \mathbb{Z}$, $\dim_H(\Lambda_{\mathbf{c}}) \le 1$.
* `dimH_itinerarySet_eq_one_of_isExpBounded` and `dimH_itinerarySet_eq_one_of_nonempty`
  (Corollary, `lines 136--139`): whenever $\Lambda_{\mathbf{c}}$ is nonempty — equivalently,
  whenever $\mathbf{c}$ is exponentially bounded — $\dim_H(\Lambda_{\mathbf{c}}) = 1$.
* `isExpBounded_zeroItinerary` and `dimH_itinerarySet_zeroItinerary_eq_one`: joint non-vacuity
  witness showing the hypotheses hold on the concrete zero itinerary.

## Source correspondence

In `final.tex` (`arXiv:2608.16445`):

* `\eqref{ineq:<<1}` (`lines 186--189`, `898--899`): `exists_iterRealExp_large_for_covering`.
* `\label{thm1}` (`lines 130--134`, `177--184`, `1002--1006`): `dimH_itinerarySet_le_one`.
* Corollary (`lines 136--139`): `dimH_itinerarySet_eq_one_of_nonempty`,
  `dimH_itinerarySet_eq_one_of_isExpBounded`, together with `itinerarySet_nonempty_iff_isExpBounded`
  from `KoebeAndDynamics.lean`.
-/

public section

namespace Papers.arxiv_2608_16445

open Complex Metric Set Filter Topology
open scoped ENNReal NNReal

/-- For every $\delta > 0$, there exists $N_M \ge 4$ such that $M = \exp^{[N_M]}(0)$ satisfies
the covering tail condition `\eqref{ineq:<<1}` (`lines 186--189`, `898--899`). -/
theorem exists_iterRealExp_large_for_covering {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ N_M : ℕ, 4 ≤ N_M ∧
      max (max constC constCTilde) (constCHat δ) *
        (Real.exp (-(⌊iterRealExp N_M 0⌋ : ℝ) * δ) / (1 - Real.exp (-δ))) ≤ 1 / 3 := by
  let K : ℝ := max (max constC constCTilde) (constCHat δ)
  have hK_pos : 0 < K := lt_of_lt_of_le (constCHat_pos hδ0) (le_max_right _ _)
  let den : ℝ := 1 - Real.exp (-δ)
  have hden_pos : 0 < den := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C₀ : ℝ := 3 * K / den
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let N_M : ℕ := max 4 (Nat.ceil (C₀ / δ) + 1)
  refine ⟨N_M, le_max_left _ _, ?_⟩
  let M : ℝ := iterRealExp N_M 0
  have hN_M : 4 ≤ N_M := le_max_left _ _
  have hM_gt : Real.exp (N_M : ℝ) < M := exp_lt_iterRealExp_of_four_le hN_M
  have hN_lt_M : (N_M : ℝ) + 1 < M := (Real.add_one_le_exp (N_M : ℝ)).trans_lt hM_gt
  have hM_lt_fl : M < (⌊M⌋ : ℝ) + 1 := Int.lt_floor_add_one M
  have hN_lt_fl : (N_M : ℝ) < (⌊M⌋ : ℝ) := by linarith
  have hceil : C₀ / δ < (N_M : ℝ) := by
    have h1 : C₀ / δ ≤ (Nat.ceil (C₀ / δ) : ℝ) := Nat.le_ceil (C₀ / δ)
    have h2 : Nat.ceil (C₀ / δ) + 1 ≤ N_M := le_max_right _ _
    have h3 : (Nat.ceil (C₀ / δ) : ℝ) + 1 ≤ (N_M : ℝ) := by exact_mod_cast h2
    linarith
  have hC₀_lt : C₀ < (⌊M⌋ : ℝ) * δ := (div_lt_iff₀ hδ0).mp (hceil.trans hN_lt_fl)
  have hexp_ge : C₀ ≤ Real.exp ((⌊M⌋ : ℝ) * δ) := by
    have h1 : C₀ ≤ 1 + (⌊M⌋ : ℝ) * δ := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp ((⌊M⌋ : ℝ) * δ)])
  have hexp_neg : Real.exp (-(⌊M⌋ : ℝ) * δ) ≤ C₀⁻¹ := by
    rw [show -(⌊M⌋ : ℝ) * δ = -((⌊M⌋ : ℝ) * δ) by ring, Real.exp_neg]
    exact inv_anti₀ hC₀_pos hexp_ge
  have hmul : K * (Real.exp (-(⌊M⌋ : ℝ) * δ) / den) ≤ K * (C₀⁻¹ / den) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_neg hden_pos.le) hK_pos.le
  have heq : K * (C₀⁻¹ / den) = 1 / 3 := by
    dsimp [C₀]
    field_simp [hK_pos.ne', hden_pos.ne']
  exact hmul.trans_eq heq

private lemma dimH_itinerarySet_le_one_add {c : Itinerary} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    dimH (itinerarySet c) ≤ ENNReal.ofReal (1 + δ) := by
  obtain ⟨N_M, hN_M, hM_small⟩ := exists_iterRealExp_large_for_covering hδ0
  let M : ℝ := iterRealExp N_M 0
  rw [← dimH_goodItinerarySet_eq hN_M rfl c]
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hpow
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow1
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  have hdiam : ∀ (n : ℕ) (idx : levelNIndex M (n + 1) c),
      Metric.ediam (levelNCell M (n + 1) c idx) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n idx
    have hne_top : Metric.ediam (levelNCell M (n + 1) c idx) ≠ ⊤ :=
      Metric.isBounded_iff_ediam_ne_top.mp (levelNCell_isBounded hN_M rfl (n + 1) c idx)
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal (levelNCell_diam_le hN_M rfl (by omega) c idx)
  have hcov : ∀ n : ℕ, goodItinerarySet c M ⊆ ⋃ idx : levelNIndex M (n + 1) c,
      levelNCell M (n + 1) c idx := fun n ↦
    goodItinerarySet_subset_iUnion_levelNCell hN_M rfl (n + 1) c
  have hsum : ∀ n : ℕ, (∑' idx : levelNIndex M (n + 1) c,
      Metric.ediam (levelNCell M (n + 1) c idx) ^ (1 + δ)) ≤ (1 : ℝ≥0∞) := by
    intro n
    have hs := tsum_levelNCell_le hN_M rfl hδ0 hδ1 hM_small (n + 1) c
    have heq : (fun idx : levelNIndex M (n + 1) c ↦
        Metric.ediam (levelNCell M (n + 1) c idx) ^ (1 + δ)) =
        fun idx ↦ ENNReal.ofReal ((Metric.diam (levelNCell M (n + 1) c idx)) ^ (1 + δ)) := by
      ext idx
      have hne_top :=
        Metric.isBounded_iff_ediam_ne_top.mp (levelNCell_isBounded hN_M rfl (n + 1) c idx)
      conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg (by linarith)
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) hs.1]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs.2
  exact Dynamics.dimH_le_of_forall_ediam_le_tsum (by linarith) hr
    (fun n idx ↦ levelNCell M (n + 1) c idx) ENNReal.one_ne_top hdiam hcov hsum

/-- **Main Theorem** (`\label{thm1}`, `final.tex:130--134`): for $\lambda = 1$ and for every
itinerary $\mathbf{c} : \mathbb{N} \to \mathbb{Z}$, $\dim_H(\Lambda_{\mathbf{c}}) \le 1$. -/
theorem dimH_itinerarySet_le_one (c : Itinerary) :
    dimH (itinerarySet c) ≤ 1 := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  let δ : ℝ := min (1 / 2 : ℝ) ((ε : ℝ) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hεR)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 : 1 + δ ≤ 1 + (ε : ℝ) := by linarith [min_le_right (1 / 2 : ℝ) ((ε : ℝ) / 2)]
  have hofReal : ENNReal.ofReal (1 + δ) ≤ 1 + (ε : ℝ≥0∞) := by
    calc ENNReal.ofReal (1 + δ) ≤ ENNReal.ofReal (1 + (ε : ℝ)) := ENNReal.ofReal_le_ofReal h1
      _ = 1 + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one hεR.le, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  exact (dimH_itinerarySet_le_one_add hδ0 hδ1).trans hofReal

/-- **Corollary** (`final.tex:136--139`): for $f(z) = e^z$, whenever $\mathbf{c}$ is
exponentially bounded, $\dim_H(\Lambda_{\mathbf{c}}) = 1$. -/
theorem dimH_itinerarySet_eq_one_of_isExpBounded {c : Itinerary} (hc : IsExpBounded c) :
    dimH (itinerarySet c) = 1 :=
  le_antisymm (dimH_itinerarySet_le_one c) (one_le_dimH_itinerarySet hc)

/-- **Corollary** (`final.tex:136--139`): for $f(z) = e^z$, whenever $\Lambda_{\mathbf{c}}$ is
nonempty, $\dim_H(\Lambda_{\mathbf{c}}) = 1$. -/
theorem dimH_itinerarySet_eq_one_of_nonempty {c : Itinerary} (hc : (itinerarySet c).Nonempty) :
    dimH (itinerarySet c) = 1 :=
  dimH_itinerarySet_eq_one_of_isExpBounded ((itinerarySet_nonempty_iff_isExpBounded c).mp hc)

/-- The zero itinerary `zeroItinerary` is exponentially bounded, hence $\Lambda_{\mathbf{0}}$ is
nonempty and satisfies $\dim_H(\Lambda_{\mathbf{0}}) = 1$. -/
theorem isExpBounded_zeroItinerary : IsExpBounded zeroItinerary := by
  rw [isExpBounded_iff_isDevaneyKrychBounded]
  refine ⟨0, fun n ↦ ?_⟩
  simp only [zeroItinerary_apply, Int.cast_zero, abs_zero, mul_zero]
  exact self_le_iterRealExp 0 n

/-- Joint non-vacuity witness: $\Lambda_{\mathbf{0}}$ is nonempty and satisfies
$\dim_H(\Lambda_{\mathbf{0}}) = 1$. -/
theorem dimH_itinerarySet_zeroItinerary_eq_one :
    (itinerarySet zeroItinerary).Nonempty ∧ dimH (itinerarySet zeroItinerary) = 1 :=
  ⟨(itinerarySet_nonempty_iff_isExpBounded zeroItinerary).mpr isExpBounded_zeroItinerary,
    dimH_itinerarySet_eq_one_of_isExpBounded isExpBounded_zeroItinerary⟩

end Papers.arxiv_2608_16445
