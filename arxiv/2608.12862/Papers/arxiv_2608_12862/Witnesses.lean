module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12862.FiniteDimShadowing
public import Papers.arxiv_2608_12862.NormalOperators
public import Papers.arxiv_2608_12862.UniformlyExpansiveShadowing
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Intended-Domain Witnesses and Proof Counterexamples for Topological Shadowing

This module provides concrete intended-domain witnesses for the operator classes and dynamical
properties studied in `Papers.arxiv_2608_12862`, together with explicit counterexamples to two
claims occurring inside the source proofs (`\label{viva}` and `\label{l1}`).

## Main declarations

- `Papers.arxiv_2608_12862.lemma_viva_log_unbounded_counterexample`: bounded positive continuous
  function `h x = (1 + x ^ 2)⁻¹` on `ℝ` whose logarithm `Real.log ∘ h` is unbounded.
- `Papers.arxiv_2608_12862.lemma_l1_chain_counterexample`: linear isometry (`bilateralShift`
  on `ℓ²(ℤ)`), unit basis vector `x₀`, and positive continuous function `δ` admitting no finite
  `δ`-chain from `0` to `x₀`.
- `Papers.arxiv_2608_12862.exists_nontrivial_hyperbolic_and_uniformlyExpansive_not_shadowing`:
  nontrivial hyperbolic and uniformly expansive operator on `ℂ × ℂ` failing topological shadowing.
- `Papers.arxiv_2608_12862.exists_nontrivial_normal_isometry_not_shadowing`:
  normal linear isometry (`bilateralShift` on `ℓ²(ℤ)`) failing topological bounded shadowing and
  topological shadowing.
- `Papers.arxiv_2608_12862.exists_nontrivial_scaling_hasTopologicalShadowing`:
  nontrivial normal uniformly expansive hyperbolic scaling operator on `ℂ` with spectrum `{2}`
  outside the closed unit disk and topological shadowing.
- `Papers.arxiv_2608_12862.exists_fin2_normal_uniformlyExpansive_hasTopologicalShadowing`:
  two-dimensional normal uniformly expansive hyperbolic diagonal operator `diag(2, 3)` on
  `EuclideanSpace ℂ (Fin 2)` with spectrum `{2, 3}`, topological shadowing, and nonwandering set
  `{0}`.

## Source correspondence

Corresponds to intended-domain examples and remarks in Sections 1–2 (including lines 584–586) of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`).

## Formalization Notes

Provides counterexamples for the two intermediate proof-step notes documented in
`README.md#formalization-notes` (`\label{viva}` line 269 and `\label{l1}` lines 330–332).
-/

public section

namespace Papers.arxiv_2608_12862

open Dynamics Filter Metric Set Topology

/-! ### 1. Counterexample to boundedness of `log ∘ h` in the proof of `\label{viva}` -/

/-- A bounded positive continuous function `h : PositiveContinuousMap ℝ` given by
`h x = (1 + x ^ 2)⁻¹` whose composition with `Real.log` is unbounded. -/
theorem lemma_viva_log_unbounded_counterexample :
    ∃ h : PositiveContinuousMap ℝ,
      (∀ x : ℝ, h x = (1 + x ^ 2)⁻¹) ∧
      Bornology.IsBounded (Set.range h) ∧
      ¬ Bornology.IsBounded (Set.range (fun x : ℝ ↦ Real.log (h x))) := by
  let h : PositiveContinuousMap ℝ :=
    { toContinuousMap := ⟨fun x : ℝ ↦ (1 + x ^ 2)⁻¹, Continuous.inv₀ (by fun_prop) fun _ ↦ by
        positivity⟩
      pos' := fun _ ↦ by positivity }
  refine ⟨h, fun _ ↦ rfl, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, h,
      PositiveContinuousMap.coe_mk, ContinuousMap.coe_mk]
    rw [abs_of_pos (by positivity), inv_le_one_iff₀]
    exact Or.inr (by linarith [sq_nonneg x])
  · intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbdd
    rcases hbdd with ⟨R, hR⟩
    let x : ℝ := Real.exp (max R 0 + 1)
    have hxball := hR ⟨x, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, h,
      PositiveContinuousMap.coe_mk, ContinuousMap.coe_mk, Real.log_inv] at hxball
    have hgt1 : 1 < x := (Real.one_lt_exp_iff).mpr (by linarith [le_max_right R 0])
    have hlog : max R 0 + 1 < Real.log (1 + x ^ 2) := by
      have h1 : Real.log x < Real.log (1 + x ^ 2) :=
        Real.log_lt_log (by positivity) (by nlinarith)
      linarith [Real.log_exp (max R 0 + 1)]
    rw [abs_neg, abs_of_pos (by linarith [le_max_right R 0])] at hxball
    linarith [le_max_left R 0]

/-! ### 2. Counterexample to finite `δ`-chains on `ℓ²(ℤ)` in the proof of `\label{l1}` -/

noncomputable section

private abbrev l2Int := lp (fun _ : ℤ ↦ ℂ) 2

private lemma nontrivial_l2Int : Nontrivial l2Int :=
  ⟨0, lp.single 2 (0 : ℤ) (1 : ℂ), fun h ↦ by
    have h0 := congrArg (fun f : l2Int ↦ (f : ℤ → ℂ) 0) h
    simp [lp.single_apply] at h0⟩

private def chainTerm (k : ℕ) (y : l2Int) : ℝ :=
  (4 : ℝ) ^ k * max 0 (‖(y : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖ - 1 / 4)

private lemma chainTerm_nonneg (k : ℕ) (y : l2Int) : 0 ≤ chainTerm k y := by
  unfold chainTerm; positivity

private lemma continuous_eval_l2Int (n : ℤ) : Continuous (fun y : l2Int ↦ (y : ℤ → ℂ) n) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num) (y - y₀) n) hy

private lemma continuous_chainTerm (k : ℕ) : Continuous (chainTerm k) := by
  unfold chainTerm
  exact continuous_const.mul (continuous_const.max
    (((continuous_eval_l2Int (-((k + 1 : ℕ) : ℤ))).norm).sub continuous_const))

private lemma tendsto_neg_succ_norm_zero (y₀ : l2Int) :
    Tendsto (fun k : ℕ ↦ ‖(y₀ : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℤ ↦ ‖(y₀ : ℤ → ℂ) n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp y₀).summable (by norm_num)
  have hinj : Function.Injective (fun k : ℕ ↦ (-((k + 1 : ℕ) : ℤ))) := fun a b hab ↦
    Nat.succ.inj (Int.ofNat.inj (neg_inj.mp hab))
  have hcof : Tendsto (fun k : ℕ ↦ ‖(y₀ : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖ ^ (2 : ℝ))
      atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero.comp hinj.tendsto_cofinite
  have hsq := hcof.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
  rw [show (0 : ℝ) ^ (1 / 2 : ℝ) = 0 by norm_num] at hsq
  exact hsq.congr fun k ↦ by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num

private lemma eventually_chainTerm_ball_zero (y₀ : l2Int) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ y ∈ Metric.ball y₀ (1 / 8), chainTerm k y = 0 := by
  have ht := (tendsto_neg_succ_norm_zero y₀).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  rcases Filter.eventually_atTop.mp ht with ⟨N, hN⟩
  refine ⟨N, fun k hk y hy ↦ ?_⟩
  have hy0 : ‖(y₀ : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖ < 1 / 8 := hN k hk
  have hdiff :
      ‖(y : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ)) - (y₀ : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖ < 1 / 8 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num) (y - y₀) _) hy
  have htri := norm_sub_norm_le ((y : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ)))
    ((y₀ : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ)))
  unfold chainTerm
  rw [max_eq_left (by linarith), mul_zero]

private lemma summable_chainTerm (y : l2Int) : Summable (fun k : ℕ ↦ chainTerm k y) := by
  rcases eventually_chainTerm_ball_zero y with ⟨N, hN⟩
  exact summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
    hN k (not_lt.mp (Finset.mem_range.not.mp hk)) y (Metric.mem_ball_self (by norm_num))

private lemma continuous_tsum_chainTerm :
    Continuous (fun y : l2Int ↦ ∑' k : ℕ, chainTerm k y) := by
  have hcont : ∀ M : ℕ, Continuous (fun y : l2Int ↦ ∑ k ∈ Finset.range M, chainTerm k y) := by
    intro M
    induction M with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ n ih => simp only [Finset.sum_range_succ]; exact ih.add (continuous_chainTerm n)
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  rcases eventually_chainTerm_ball_zero y₀ with ⟨N, hN⟩
  refine (hcont N).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y₀ (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
  exact tsum_eq_sum fun k hk ↦ hN k (not_lt.mp (Finset.mem_range.not.mp hk)) y hy

private def chainDelta : PositiveContinuousMap l2Int where
  toContinuousMap :=
    ⟨fun y : l2Int ↦
        (16 * (1 + ∑' k : ℕ, (4 : ℝ) ^ k *
          max 0 (‖(y : ℤ → ℂ) (-((k + 1 : ℕ) : ℤ))‖ - 1 / 4)))⁻¹,
      by
        have hc : Continuous (fun y : l2Int ↦ 16 * (1 + ∑' k : ℕ, chainTerm k y)) :=
          continuous_const.mul (continuous_const.add continuous_tsum_chainTerm)
        refine hc.inv₀ fun y ↦ ?_
        have hnn : 0 ≤ ∑' k : ℕ, chainTerm k y := tsum_nonneg fun k ↦ chainTerm_nonneg k y
        linarith⟩
  pos' y := by
    change 0 < (16 * (1 + ∑' k : ℕ, chainTerm k y))⁻¹
    have hnn : 0 ≤ ∑' k : ℕ, chainTerm k y := tsum_nonneg fun k ↦ chainTerm_nonneg k y
    exact inv_pos.mpr (by linarith)

private lemma chainDelta_le_one_sixteenth (y : l2Int) : chainDelta y ≤ 1 / 16 := by
  change (16 * (1 + ∑' k : ℕ, chainTerm k y))⁻¹ ≤ 1 / 16
  have hnn : 0 ≤ ∑' k : ℕ, chainTerm k y := tsum_nonneg fun k ↦ chainTerm_nonneg k y
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

private lemma bilateralShift_pow_apply (n : ℕ) (ψ : l2Int) (m : ℤ) :
    ((JacobiOperator.bilateralShift.toContinuousLinearEquiv ^ n) ψ : ℤ → ℂ) m =
      (ψ : ℤ → ℂ) (m + n) := by
  induction n generalizing ψ m with
  | zero => rw [pow_zero, Nat.cast_zero, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ]
    change (((JacobiOperator.bilateralShift.toContinuousLinearEquiv ^ n)
      (JacobiOperator.bilateralShift ψ) : l2Int) : ℤ → ℂ) m = _
    rw [ih, JacobiOperator.bilateralShift_apply]
    exact congrArg (ψ : ℤ → ℂ) (by push_cast; ring)

private lemma chainDelta_shift_le_of_half_le (y : l2Int) (i : ℕ)
    (hy : 1 / 2 ≤ ‖(y : ℤ → ℂ) 0‖) :
    chainDelta ((JacobiOperator.bilateralShift.toContinuousLinearEquiv ^ (i + 1)) y) ≤
      (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := by
  let z := (JacobiOperator.bilateralShift.toContinuousLinearEquiv ^ (i + 1)) y
  change (16 * (1 + ∑' k : ℕ, chainTerm k z))⁻¹ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i
  have hzi : (z : ℤ → ℂ) (-((i + 1 : ℕ) : ℤ)) = (y : ℤ → ℂ) 0 := by
    rw [bilateralShift_pow_apply (i + 1) y (-((i + 1 : ℕ) : ℤ)), neg_add_cancel]
  have hterm : (4 : ℝ) ^ i * (1 / 4 : ℝ) ≤ chainTerm i z := by
    unfold chainTerm; rw [hzi]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right 0 _)) (by positivity)
  have hle_tsum : chainTerm i z ≤ ∑' k : ℕ, chainTerm k z :=
    (summable_chainTerm z).le_tsum i fun k _ ↦ chainTerm_nonneg k z
  have hinv_eq : ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i) = (4 * (4 : ℝ) ^ i)⁻¹ := by
    rw [mul_inv, one_div, inv_pow]
  rw [hinv_eq]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Counterexample on `ℓ²(ℤ)` to the existence of finite `δ`-chains along linear-isometry orbits:
for the unitary bilateral shift `L`, unit basis vector `x₀ = e₀`, and positive continuous function
`δ = chainDelta`, no finite sequence `q₀ = 0, …, qᵣ = x₀` satisfies
`‖q (i + 1) - q i‖ ≤ δ ((L ^ (i + 1)) (q i))` for all `i < r`. -/
theorem lemma_l1_chain_counterexample :
    ∃ (L : lp (fun _ : ℤ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
      (x₀ : lp (fun _ : ℤ ↦ ℂ) 2)
      (δ : PositiveContinuousMap (lp (fun _ : ℤ ↦ ℂ) 2)),
      Isometry (L : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2) ∧
        ¬ ∃ (r : ℕ) (q : ℕ → lp (fun _ : ℤ ↦ ℂ) 2),
          q 0 = 0 ∧ q r = x₀ ∧
            ∀ i : ℕ, i < r → ‖q (i + 1) - q i‖ ≤ δ ((L ^ (i + 1)) (q i)) := by
  let L : l2Int ≃L[ℂ] l2Int := JacobiOperator.bilateralShift.toContinuousLinearEquiv
  let x₀ : l2Int := lp.single 2 (0 : ℤ) (1 : ℂ)
  refine ⟨L, x₀, chainDelta, JacobiOperator.bilateralShift.isometry, ?_⟩
  rintro ⟨r, q, hq0, hqr, hstep⟩
  have hqr_norm : ‖(q r : ℤ → ℂ) 0‖ = 1 := by simp [hqr, x₀, lp.single_apply]
  have hq0_norm : ‖(q 0 : ℤ → ℂ) 0‖ = 0 := by simp [hq0]
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun m ↦ ‖(q m : ℤ → ℂ) 0‖ < 1 / 2
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos r), by rw [hq0_norm]; norm_num⟩
  let m₀ : ℕ := S.max' ⟨0, h0S⟩
  have hm₀_mem : m₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hm₀_le_r : m₀ ≤ r :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1)
  have hm₀_norm : ‖(q m₀ : ℤ → ℂ) 0‖ < 1 / 2 := (Finset.mem_filter.mp hm₀_mem).2
  have hm₀_lt_r : m₀ < r := by
    rcases eq_or_lt_of_le hm₀_le_r with h_eq | hlt
    · exfalso; rw [h_eq] at hm₀_norm; linarith
    · exact hlt
  have hstep_m0 : ‖(q (m₀ + 1) : ℤ → ℂ) 0 - (q m₀ : ℤ → ℂ) 0‖ ≤ 1 / 16 :=
    le_trans (lp.norm_apply_le_norm (by norm_num) (q (m₀ + 1) - q m₀) 0)
      (le_trans (hstep m₀ hm₀_lt_r) (chainDelta_le_one_sixteenth ((L ^ (m₀ + 1)) (q m₀))))
  have hqm0_succ : ‖(q (m₀ + 1) : ℤ → ℂ) 0‖ < 9 / 16 := by
    have htri := norm_add_le ((q m₀ : ℤ → ℂ) 0) ((q (m₀ + 1) : ℤ → ℂ) 0 - (q m₀ : ℤ → ℂ) 0)
    rw [add_sub_cancel] at htri; linarith
  have hge_half : ∀ i : ℕ, m₀ + 1 ≤ i → i ≤ r → 1 / 2 ≤ ‖(q i : ℤ → ℂ) 0‖ := by
    intro i hlo hhi
    by_contra hlt; push Not at hlt
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
    have := Finset.le_max' S i hiS; omega
  let K : ℕ := r - (m₀ + 1)
  have hr_eq : m₀ + 1 + K = r := by omega
  have htel : ∀ n : ℕ, ‖(q (m₀ + 1 + n) : ℤ → ℂ) 0‖ - ‖(q (m₀ + 1) : ℤ → ℂ) 0‖ ≤
      ∑ j ∈ Finset.range n, ‖(q (m₀ + 1 + j + 1) : ℤ → ℂ) 0 - (q (m₀ + 1 + j) : ℤ → ℂ) 0‖ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show m₀ + 1 + (n + 1) = m₀ + 1 + n + 1 by omega]
      linarith [norm_sub_norm_le ((q (m₀ + 1 + n + 1) : ℤ → ℂ) 0) ((q (m₀ + 1 + n) : ℤ → ℂ) 0)]
  have htelK := hr_eq ▸ htel K
  have hsum_le :
      ∑ j ∈ Finset.range K, ‖(q (m₀ + 1 + j + 1) : ℤ → ℂ) 0 - (q (m₀ + 1 + j) : ℤ → ℂ) 0‖ ≤
        ∑ j ∈ Finset.range K, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have h1 := lp.norm_apply_le_norm (by norm_num) (q (m₀ + 1 + j + 1) - q (m₀ + 1 + j)) 0
    have h2 := hstep (m₀ + 1 + j) (by omega)
    have h3 := chainDelta_shift_le_of_half_le (q (m₀ + 1 + j)) (m₀ + 1 + j)
      (hge_half (m₀ + 1 + j) (by omega) (by omega))
    have hpow_le : (1 / 4 : ℝ) ^ (m₀ + 1 + j) ≤ (1 / 4 : ℝ) ^ j := by
      rw [add_comm, pow_add]
      have hle1 : (1 / 4 : ℝ) ^ (m₀ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [show 0 ≤ (1 / 4 : ℝ) ^ j by positivity]
    exact le_trans h1 (le_trans h2 (le_trans h3 (by nlinarith)))
  have hgeom : ∑ j ∈ Finset.range K, (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ j ≤ 1 / 3 := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have heq : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1)) =
        (1 - (1 / 4 : ℝ) ^ K) / 3 := by ring
    linarith [show 0 ≤ (1 / 4 : ℝ) ^ K by positivity]
  linarith [hqr_norm, hqm0_succ, htelK, hsum_le, hgeom]

/-! ### 3. Intended-domain nontrivial witnesses -/

private def scaleEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)

private lemma scaleEquiv_apply (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    scaleEquiv c hc z = c * z := by simp [scaleEquiv, Units.smul_def]

private lemma scaleEquiv_symm_apply (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (scaleEquiv c hc).symm z = c⁻¹ * z := by
  have h1 : scaleEquiv c hc ((scaleEquiv c hc).symm z) = z := (scaleEquiv c hc).apply_symm_apply z
  rw [scaleEquiv_apply] at h1
  calc
    (scaleEquiv c hc).symm z = c⁻¹ * (c * (scaleEquiv c hc).symm z) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = c⁻¹ * z := by rw [h1]

private lemma spectrum_scaleEquiv (c : ℂ) (hc : c ≠ 0) :
    spectrum ℂ (scaleEquiv c hc : ℂ →L[ℂ] ℂ) = {c} := by
  ext μ
  rw [Set.mem_singleton_iff, spectrum.mem_iff]
  constructor
  · intro hnot
    by_contra hne; apply hnot
    have hinv : μ - c ≠ 0 := sub_ne_zero.mpr hne
    let A : ℂ →L[ℂ] ℂ := (algebraMap ℂ (ℂ →L[ℂ] ℂ)) μ - (scaleEquiv c hc : ℂ →L[ℂ] ℂ)
    let B : ℂ →L[ℂ] ℂ := (μ - c)⁻¹ • ContinuousLinearMap.id ℂ ℂ
    have hA : ∀ w : ℂ, A w = (μ - c) * w := fun w ↦ by
      dsimp [A]; simp [Algebra.algebraMap_eq_smul_one, scaleEquiv_apply, sub_mul]
    have hB : ∀ w : ℂ, B w = (μ - c)⁻¹ * w := fun w ↦ by dsimp [B]; simp
    refine ⟨⟨A, B, ContinuousLinearMap.ext fun w ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩, rfl⟩
    · change A (B w) = w; rw [hB, hA, ← mul_assoc, mul_inv_cancel₀ hinv, one_mul]
    · change B (A w) = w; rw [hA, hB, ← mul_assoc, inv_mul_cancel₀ hinv, one_mul]
  · rintro h_eq ⟨u, hu⟩; subst h_eq
    have hval := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hu
    have h0 : ((algebraMap ℂ (ℂ →L[ℂ] ℂ)) μ - (scaleEquiv μ hc : ℂ →L[ℂ] ℂ)) 1 = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, scaleEquiv_apply]
    have hu0 : (u.val : ℂ →L[ℂ] ℂ) 1 = 0 := by simpa using hval.trans h0
    have h1 : (u.inv * u.val) 1 = 1 := by rw [u.inv_val]; rfl
    have h2 : (u.inv * u.val) 1 = u.inv (u.val 1) := rfl
    rw [hu0, map_zero] at h2
    exact one_ne_zero (h1.symm.trans h2)

private lemma isStarNormal_scaleEquiv_two :
    IsStarNormal (scaleEquiv 2 (by norm_num) : ℂ →L[ℂ] ℂ) := by
  let T : ℂ →L[ℂ] ℂ := scaleEquiv 2 (by norm_num)
  have hself : ContinuousLinearMap.adjoint T = T := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
    change inner ℂ (scaleEquiv 2 (by norm_num) x) y = inner ℂ x (scaleEquiv 2 (by norm_num) y)
    simp only [scaleEquiv_apply, RCLike.inner_apply, map_mul, RCLike.conj_ofNat]; ring
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint, hself]
  exact fun _ ↦ rfl

private def saddleEquiv : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  (scaleEquiv 2 (by norm_num)).prodCongr (scaleEquiv (2⁻¹ : ℂ) (by norm_num))

private lemma saddleEquiv_apply (p : ℂ × ℂ) : saddleEquiv p = (2 * p.1, (2⁻¹ : ℂ) * p.2) := by
  simp [saddleEquiv, scaleEquiv_apply]

private lemma saddleEquiv_symm_apply (p : ℂ × ℂ) :
    saddleEquiv.symm p = ((2⁻¹ : ℂ) * p.1, 2 * p.2) := by
  ext <;> simp [saddleEquiv, scaleEquiv_symm_apply]

private lemma spectrum_saddleEquiv :
    spectrum ℂ (saddleEquiv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = {(2 : ℂ), (2⁻¹ : ℂ)} := by
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, spectrum.mem_iff]
  constructor
  · intro hnot
    by_contra hne; push Not at hne; rcases hne with ⟨hne2, hnehalf⟩; apply hnot
    have h1 : μ - 2 ≠ 0 := sub_ne_zero.mpr hne2
    have h2 : μ - (2⁻¹ : ℂ) ≠ 0 := sub_ne_zero.mpr hnehalf
    let invOp : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      ((scaleEquiv (μ - 2)⁻¹ (inv_ne_zero h1)).prodCongr
        (scaleEquiv (μ - (2⁻¹ : ℂ))⁻¹ (inv_ne_zero h2)) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ))
    let A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) μ - (saddleEquiv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    have hA : ∀ p : ℂ × ℂ, A p = ((μ - 2) * p.1, (μ - 2⁻¹) * p.2) := by
      rintro ⟨u, v⟩; dsimp [A]
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearEquiv.coe_coe, saddleEquiv_apply]
      ext <;> simp [sub_mul]
    have hinvOp : ∀ p : ℂ × ℂ, invOp p = ((μ - 2)⁻¹ * p.1, (μ - 2⁻¹)⁻¹ * p.2) := by
      rintro ⟨u, v⟩; simp [invOp, scaleEquiv_apply]
    refine ⟨⟨A, invOp, ContinuousLinearMap.ext fun p ↦ ?_,
      ContinuousLinearMap.ext fun p ↦ ?_⟩, rfl⟩
    · change A (invOp p) = p; rw [hinvOp, hA]
      ext <;> simp [← mul_assoc, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
    · change invOp (A p) = p; rw [hA, hinvOp]
      ext <;> simp [← mul_assoc, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]
  · rintro (rfl | rfl) ⟨u, hu⟩
    · have hval := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ T (1, 0)) hu
      have h0 : ((algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) 2 -
          (saddleEquiv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) (1, 0) = 0 := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one, saddleEquiv_apply]
      have hu0 : u.val (1, 0) = 0 := by simpa using hval.trans h0
      have h1 : (u.inv * u.val) (1, 0) = (1, 0) := by rw [u.inv_val]; rfl
      have h2 : (u.inv * u.val) (1, 0) = u.inv (u.val (1, 0)) := rfl
      rw [hu0, map_zero] at h2
      exact one_ne_zero (congrArg Prod.fst (h1.symm.trans h2))
    · have hval := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ T (0, 1)) hu
      have h0 : ((algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) (2⁻¹ : ℂ) -
          (saddleEquiv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) (0, 1) = 0 := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one, saddleEquiv_apply]
      have hu0 : u.val (0, 1) = 0 := by simpa using hval.trans h0
      have h1 : (u.inv * u.val) (0, 1) = (0, 1) := by rw [u.inv_val]; rfl
      have h2 : (u.inv * u.val) (0, 1) = u.inv (u.val (0, 1)) := rfl
      rw [hu0, map_zero] at h2
      exact one_ne_zero (congrArg Prod.snd (h1.symm.trans h2))

/-- Nontrivial witness on `ℂ × ℂ`: the diagonal saddle `L (u, v) = (2 * u, 2⁻¹ * v)` is both
hyperbolic and uniformly expansive, yet does not have the topological shadowing property. -/
theorem exists_nontrivial_hyperbolic_and_uniformlyExpansive_not_shadowing :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      (∀ u v : ℂ, L (u, v) = (2 * u, (2⁻¹ : ℂ) * v)) ∧
      IsHyperbolicCLM L ∧
      IsUniformlyExpansiveCLM L ∧
      ¬ HasTopologicalShadowing L.toEquiv := by
  have hhyp : IsHyperbolicCLM saddleEquiv := by
    rw [isHyperbolicCLM_iff_forall_norm_ne_one, spectrum_saddleEquiv]
    rintro z (rfl | rfl) <;> norm_num
  refine ⟨saddleEquiv, fun u v ↦ saddleEquiv_apply (u, v), hhyp, ?_, ?_⟩
  · rw [isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one]
    refine ⟨1, fun p hp ↦ ?_⟩
    rw [Prod.norm_def] at hp; rw [pow_one, pow_one]
    rcases max_choice ‖p.1‖ ‖p.2‖ with hmax | hmax
    · left; rw [hmax] at hp; rw [saddleEquiv_apply, Prod.norm_def]
      exact le_trans (by simp [hp]) (le_max_left _ _)
    · right; rw [hmax] at hp; rw [saddleEquiv_symm_apply, Prod.norm_def]
      exact le_trans (by simp [hp]) (le_max_right _ _)
  · intro hs
    rcases spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM hhyp hs with hball | hcompl
    · have h2 := hball (by rw [spectrum_saddleEquiv]; exact Set.mem_insert _ _)
      rw [Metric.mem_ball, dist_zero_right] at h2; norm_num at h2
    · have hhalf := hcompl
        (by rw [spectrum_saddleEquiv]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hhalf; norm_num at hhalf

/-- Nontrivial Hilbert-space witness on `ℓ²(ℤ)`: the unitary bilateral shift is a normal linear
isometry failing both topological bounded shadowing and topological shadowing. -/
theorem exists_nontrivial_normal_isometry_not_shadowing :
    ∃ L : lp (fun _ : ℤ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
      IsStarNormal (L : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) ∧
      Isometry (L : lp (fun _ : ℤ ↦ ℂ) 2 → lp (fun _ : ℤ ↦ ℂ) 2) ∧
      ¬ HasTopologicalBoundedShadowing L.toEquiv ∧
      ¬ HasTopologicalShadowing L.toEquiv := by
  have : Nontrivial l2Int := nontrivial_l2Int
  let L : l2Int ≃L[ℂ] l2Int := JacobiOperator.bilateralShift.toContinuousLinearEquiv
  have hiso : Isometry (L : l2Int → l2Int) := JacobiOperator.bilateralShift.isometry
  have hnot_bdd : ¬ HasTopologicalBoundedShadowing L.toEquiv :=
    not_hasTopologicalBoundedShadowing_of_isometry hiso
  refine ⟨L, ?_, hiso, hnot_bdd, fun hs ↦
    hnot_bdd (HasTopologicalShadowing.hasTopologicalBoundedShadowing hs)⟩
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
  intro v
  have hcoe : (L : l2Int →L[ℂ] l2Int) =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap := rfl
  rw [hcoe, JacobiOperator.adjoint_bilateralShift]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.norm_map]

/-- Nontrivial witness on `ℂ`: scaling `L z = 2 * z` (`ContinuousLinearEquiv.smulLeft`) is normal,
uniformly expansive, and hyperbolic with spectrum `{2}` outside the closed unit disk, possesses the
topological shadowing property, and has nonwandering set `{0}`. -/
theorem exists_nontrivial_scaling_hasTopologicalShadowing :
    ∃ L : ℂ ≃L[ℂ] ℂ,
      (∀ z : ℂ, L z = 2 * z) ∧
      IsStarNormal (L : ℂ →L[ℂ] ℂ) ∧
      IsUniformlyExpansiveCLM L ∧
      IsHyperbolicCLM L ∧
      spectrum ℂ (L : ℂ →L[ℂ] ℂ) = {(2 : ℂ)} ∧
      spectrum ℂ (L : ℂ →L[ℂ] ℂ) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      HasTopologicalShadowing L.toEquiv ∧
      nonwanderingSet (L : ℂ → ℂ) = {0} := by
  let L : ℂ ≃L[ℂ] ℂ := scaleEquiv 2 (by norm_num)
  have hspec : spectrum ℂ (L : ℂ →L[ℂ] ℂ) = {(2 : ℂ)} := spectrum_scaleEquiv 2 (by norm_num)
  have hcompl : spectrum ℂ (L : ℂ →L[ℂ] ℂ) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [hspec]; rintro z rfl
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; norm_num
  have hts : HasTopologicalShadowing L.toEquiv :=
    (finiteDimensional_hasTopologicalShadowing_iff L).mpr (Or.inr hcompl)
  have hnorm : IsStarNormal (L : ℂ →L[ℂ] ℂ) := isStarNormal_scaleEquiv_two
  refine ⟨L, scaleEquiv_apply 2 (by norm_num), hnorm, ?_, ?_, hspec, hcompl, hts,
    normal_nonwanderingSet_eq_singleton_zero L hts⟩
  · rw [isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one]
    refine ⟨1, fun z hz ↦ Or.inl ?_⟩
    rw [pow_one]; dsimp [L]; rw [scaleEquiv_apply, norm_mul, hz]; norm_num
  · rw [isHyperbolicCLM_iff_forall_norm_ne_one, hspec]; rintro z rfl; norm_num

private abbrev E2 := EuclideanSpace ℂ (Fin 2)

private def diag23Fun (v : E2) : E2 :=
  WithLp.toLp 2 ![2 * v 0, 3 * v 1]

private def diag23InvFun (v : E2) : E2 :=
  WithLp.toLp 2 ![(2⁻¹ : ℂ) * v 0, (3⁻¹ : ℂ) * v 1]

private def diag23Equiv : E2 ≃L[ℂ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := diag23Fun
      invFun := diag23InvFun
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [diag23Fun, diag23InvFun]
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp [diag23Fun, diag23InvFun]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [diag23Fun, mul_add]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> (simp [diag23Fun]; ring) }

private lemma diag23Equiv_apply_zero (v : E2) : diag23Equiv v 0 = 2 * v 0 := by
  simp [diag23Equiv, diag23Fun]

private lemma diag23Equiv_apply_one (v : E2) : diag23Equiv v 1 = 3 * v 1 := by
  simp [diag23Equiv, diag23Fun]

private lemma spectrum_diag23Equiv :
    spectrum ℂ (diag23Equiv : E2 →L[ℂ] E2) = {(2 : ℂ), (3 : ℂ)} := by
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, spectrum.mem_iff]
  constructor
  · intro hnot
    by_contra hne; push Not at hne; rcases hne with ⟨hne2, hne3⟩; apply hnot
    have h1 : μ - 2 ≠ 0 := sub_ne_zero.mpr hne2
    have h2 : μ - 3 ≠ 0 := sub_ne_zero.mpr hne3
    let A : E2 →L[ℂ] E2 :=
      (algebraMap ℂ (E2 →L[ℂ] E2)) μ - (diag23Equiv : E2 →L[ℂ] E2)
    let B : E2 →L[ℂ] E2 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![(μ - 2)⁻¹ * v 0, (μ - 3)⁻¹ * v 1]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> (simp; ring) }
    have hA0 : ∀ v : E2, A v 0 = (μ - 2) * v 0 := fun v ↦ by
      dsimp [A]
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearEquiv.coe_coe]
      simp [diag23Equiv_apply_zero, sub_mul]
    have hA1 : ∀ v : E2, A v 1 = (μ - 3) * v 1 := fun v ↦ by
      dsimp [A]
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearEquiv.coe_coe]
      simp [diag23Equiv_apply_one, sub_mul]
    have hB0 : ∀ v : E2, B v 0 = (μ - 2)⁻¹ * v 0 := fun v ↦ by simp [B]
    have hB1 : ∀ v : E2, B v 1 = (μ - 3)⁻¹ * v 1 := fun v ↦ by simp [B]
    refine ⟨⟨A, B, ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩, rfl⟩
    · ext i; fin_cases i
      · change A (B v) 0 = v 0; rw [hA0, hB0, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      · change A (B v) 1 = v 1; rw [hA1, hB1, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    · ext i; fin_cases i
      · change B (A v) 0 = v 0; rw [hB0, hA0, ← mul_assoc, inv_mul_cancel₀ h1, one_mul]
      · change B (A v) 1 = v 1; rw [hB1, hA1, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · rintro (rfl | rfl) ⟨u, hu⟩
    · let e0 : E2 := WithLp.toLp 2 ![(1 : ℂ), 0]
      have hval := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e0) hu
      have h0 : ((algebraMap ℂ (E2 →L[ℂ] E2)) 2 - (diag23Equiv : E2 →L[ℂ] E2)) e0 = 0 := by
        ext i; fin_cases i <;>
          simp [e0, Algebra.algebraMap_eq_smul_one, diag23Equiv_apply_zero, diag23Equiv_apply_one]
      have hu0 : u.val e0 = 0 := by simpa using hval.trans h0
      have h1 : (u.inv * u.val) e0 = e0 := by rw [u.inv_val]; rfl
      have h2 : (u.inv * u.val) e0 = u.inv (u.val e0) := rfl
      rw [hu0, map_zero] at h2
      have hcoord := congrArg (fun v : E2 ↦ v 0) (h1.symm.trans h2)
      simp [e0] at hcoord
    · let e1 : E2 := WithLp.toLp 2 ![(0 : ℂ), 1]
      have hval := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e1) hu
      have h0 : ((algebraMap ℂ (E2 →L[ℂ] E2)) 3 - (diag23Equiv : E2 →L[ℂ] E2)) e1 = 0 := by
        ext i; fin_cases i <;>
          simp [e1, Algebra.algebraMap_eq_smul_one, diag23Equiv_apply_zero, diag23Equiv_apply_one]
      have hu0 : u.val e1 = 0 := by simpa using hval.trans h0
      have h1 : (u.inv * u.val) e1 = e1 := by rw [u.inv_val]; rfl
      have h2 : (u.inv * u.val) e1 = u.inv (u.val e1) := rfl
      rw [hu0, map_zero] at h2
      have hcoord := congrArg (fun v : E2 ↦ v 1) (h1.symm.trans h2)
      simp [e1] at hcoord

private lemma isStarNormal_diag23Equiv :
    IsStarNormal (diag23Equiv : E2 →L[ℂ] E2) := by
  let T : E2 →L[ℂ] E2 := (diag23Equiv : E2 →L[ℂ] E2)
  have hself : ContinuousLinearMap.adjoint T = T := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
    change inner ℂ (diag23Equiv x) y = inner ℂ x (diag23Equiv y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      diag23Equiv_apply_zero, diag23Equiv_apply_one, map_mul, RCLike.conj_ofNat]
    ring
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint, hself]
  exact fun _ ↦ rfl

/-- Two-dimensional positive witness on `EuclideanSpace ℂ (Fin 2)`: the non-scalar diagonal
operator `diag(2, 3)` is normal, uniformly expansive, and hyperbolic with two-point spectrum
`{2, 3} ⊆ (Metric.closedBall 0 1)ᶜ`, possesses the topological shadowing property, and has
nonwandering set `{0}`. -/
theorem exists_fin2_normal_uniformlyExpansive_hasTopologicalShadowing :
    ∃ L : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ v : EuclideanSpace ℂ (Fin 2), L v 0 = 2 * v 0 ∧ L v 1 = 3 * v 1) ∧
      IsStarNormal (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      IsUniformlyExpansiveCLM L ∧
      IsHyperbolicCLM L ∧
      spectrum ℂ (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = {(2 : ℂ), 3} ∧
      spectrum ℂ (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ⊆
        (Metric.closedBall (0 : ℂ) 1)ᶜ ∧
      HasTopologicalShadowing L.toEquiv ∧
      nonwanderingSet (L : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) = {0} := by
  have hspec : spectrum ℂ (diag23Equiv : E2 →L[ℂ] E2) = {(2 : ℂ), 3} := spectrum_diag23Equiv
  have hcompl : spectrum ℂ (diag23Equiv : E2 →L[ℂ] E2) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [hspec]; rintro z (rfl | rfl) <;>
      (rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]; norm_num)
  have hts : HasTopologicalShadowing diag23Equiv.toEquiv :=
    (finiteDimensional_hasTopologicalShadowing_iff diag23Equiv).mpr (Or.inr hcompl)
  have hnorm : IsStarNormal (diag23Equiv : E2 →L[ℂ] E2) := isStarNormal_diag23Equiv
  refine ⟨diag23Equiv, fun v ↦ ⟨diag23Equiv_apply_zero v, diag23Equiv_apply_one v⟩, hnorm,
    ?_, ?_, hspec, hcompl, hts, normal_nonwanderingSet_eq_singleton_zero diag23Equiv hts⟩
  · rw [isUniformlyExpansiveCLM_iff_exists_forall_norm_eq_one]
    refine ⟨1, fun v hv ↦ Or.inl ?_⟩
    rw [pow_one]
    have hsq : 4 * ‖v‖ ^ 2 ≤ ‖diag23Equiv v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        diag23Equiv_apply_zero, diag23Equiv_apply_one, norm_mul, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h2, h3]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
    rw [hv, one_pow, mul_one] at hsq
    nlinarith [norm_nonneg (diag23Equiv v)]
  · rw [isHyperbolicCLM_iff_forall_norm_ne_one, hspec]
    rintro z (rfl | rfl) <;> norm_num

end

end Papers.arxiv_2608_12862
