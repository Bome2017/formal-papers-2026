/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import Papers.arxiv_2601_06970.NumericalModel
public import Papers.arxiv_2601_06970.StochasticMethod

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria

/-!
# Counterexample Witnesses for Compiled-Source Discrepancies (`arXiv:2601.06970`)

This module provides compiling, machine-checked counterexamples on genuine Euclidean and real
carriers satisfying all standing paper assumptions for every discrepancy recorded in
`README.md#formalization-notes`
against the compiled source `BLT-2026.tex`:

1. **Example 2.1(i) (`\label{exam2.2}`, line 297)**: `g(x) = -x^2 - x` on `[0, r]` fails
   prox-convexity with `α = 1` whenever `β < r / (r + 1)` (`erratum_exam22_part_i_alpha_one`),
   and for `r = 1, β = 1 / 4` fails prox-convexity on `[0, 1]` for **every** `α > 0`
   (`erratum_exam22_part_i_any_alpha`).
2. **Lemma 2.1 (`\label{Lem2.1}`, lines 308–310)**: omitting a common modulus `α > 0` makes
   separable-sum preservation false even for smooth prox-convex components on compact convex
   intervals at `β = 1` (`erratum_lem21_missing_common_alpha`), witnessed by
   `g₀(x₀) = -(x₀^2 + x₀) / 3` on `[0, 1]` and `g₁(x₁) = x₁^2` on `[0, 4]`.
3. **Method 1 / Method 2 initial point & Method 2 filtration (`\label{permuted method}`, lines
424, 569, 583, 650)**:
   - Without `x₀ ∈ K`, `N = 1`, `K = {0, 2}`, `f₀ ≡ 0` (`L = 0`, `α = 1`) at `x₀ = 11 / 10`
     violates `\eqref{equa9}`, `\eqref{eq:permuted-rate}`, and `\eqref{bound:sto}`
     (`erratum_infeasible_x0`).
   - Under the paper's unshifted filtration `ℱ_k^raw := σ(r₀, …, r_k)`, `r₀` is
     `ℱ_0^raw`-measurable (refuting independence from `ℱ_0^raw`, line 596), and `\eqref{bound:sto}`
     fails with probability `1 / 2` on `N = 2`, `K = ℝ`, `f₀(y) = y`, `f₁(y) = -y`, `x₀ = 0`,
     `β₀ = 1`, `x = 10` (`erratum_method2_raw_filtration`).
4. **Section 4 (`\label{sec:04}`, line 700)**: `f₁(x) = -x₀^2 - x₀ + uᵀ A u` fails
   prox-convexity on `section4Box 1` for `β = 1 / 4` (both with `α = 1` and for all `α > 0`,
   `erratum_section4_small_beta`).

## Main declarations

- `Papers.arxiv_2601_06970.erratum_exam22_part_i_alpha_one`
- `Papers.arxiv_2601_06970.erratum_exam22_part_i_any_alpha`
- `Papers.arxiv_2601_06970.erratum_lem21_missing_common_alpha`
- `Papers.arxiv_2601_06970.erratum_infeasible_x0`
- `Papers.arxiv_2601_06970.erratum_method2_raw_filtration`
- `Papers.arxiv_2601_06970.erratum_section4_small_beta`
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology VariationalAnalysis
  PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace Matrix

section Example21Counterexample

/-- **Erratum 1a (Example 2.1(i))**: for `r > 0` and `0 < β < r / (r + 1)`,
`g(x) = -x ^ 2 - x` fails `IsProxConvexAtOn 1 β _ (Set.Icc 0 r) (Set.Icc 0 r)`. -/
theorem erratum_exam22_part_i_alpha_one {r : ℝ} (hr : 0 < r) {β : ℝ≥0}
    (hβ_pos : 0 < β) (hβ_lt : (β : ℝ) < r / (r + 1)) :
    ¬ IsProxConvexAtOn 1 β (fun x : ℝ ↦ ((-x ^ 2 - x : ℝ) : EReal))
      (Set.Icc 0 r) (Set.Icc 0 r) :=
  (exam22_part_i_repaired hr.le hβ_pos).not.mpr (not_le_of_gt hβ_lt)

/-- **Erratum 1b (Example 2.1(i))**: at `r = 1` and `β = 1 / 4`,
`g(x) = -x ^ 2 - x` fails `IsProxConvexOn (1 / 4) _ (Set.Icc 0 1)` for **every** `α > 0`
(testing `z = 0`, `x̄ = 1 / 2` against `x = 0` and `x = 1`). -/
theorem erratum_exam22_part_i_any_alpha :
    ¬ IsProxConvexOn (1 / 4 : ℝ≥0) (fun x : ℝ ↦ ((-x ^ 2 - x : ℝ) : EReal)) (Set.Icc 0 1) := by
  intro hpc
  obtain ⟨_, _, _, α, hα, hat⟩ := isProxConvexOn_iff.mp hpc
  set K : Set ℝ := Set.Icc 0 1
  set β : ℝ≥0 := 1 / 4
  have hβ_pos : 0 < β := by positivity
  have hβ_val : (β : ℝ) = 1 / 4 := by simp [β]
  have hmin : (1 / 2 : ℝ) ∈ proxSetOn (fun x : ℝ ↦ ((-x ^ 2 - x : ℝ) : EReal)) K β 0 := by
    rw [mem_proxSetOn_iff_isMinOn hβ_pos, isMinOn_univ_iff]
    intro y
    by_cases hyK : y ∈ K
    · rw [charIndicator_of_mem (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ K),
        charIndicator_of_mem hyK, add_zero, add_zero, dist_zero_left, dist_zero_left,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, hβ_val]
      have hid :
          (-y ^ 2 - y + y ^ 2 / (2 * (1 / 4 : ℝ))) -
            (-(1 / 2 : ℝ) ^ 2 - 1 / 2 + (1 / 2 : ℝ) ^ 2 / (2 * (1 / 4 : ℝ))) =
            (y - 1 / 2) ^ 2 := by ring
      linarith [sq_nonneg (y - 1 / 2)]
    · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hzK : (0 : ℝ) ∈ K := ⟨le_rfl, by norm_num⟩
  have hat' := isProxConvexAtOn_iff.mp hat
  have h0 := (hat'.2.2 hzK).2 hmin (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ K)
  have h1 := (hat'.2.2 hzK).2 hmin (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ K)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h0 h1
  simp only [hβ_val, RCLike.inner_apply, conj_trivial] at h0 h1
  linarith

end Example21Counterexample

section Lemma21Counterexample

/-- **Erratum 2 (Lemma 2.1)**: on `C₀ = [0, 1]` and `C₁ = [0, 4]` at common
parameter `β = 1`, `g₀(x) = -(x^2 + x) / 3` (`IsProxConvexOn 1` with `α = 2 / 3`) and
`g₁(x) = x^2` (`IsProxConvexOn 1` with `α = 1`) are both prox-convex, yet their separable sum
on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` over `C₀ × C₁` fails `IsProxConvexOn 1` for every `α > 0`. -/
theorem erratum_lem21_missing_common_alpha :
    let C₀ : Set ℝ := Set.Icc 0 1
    let C₁ : Set ℝ := Set.Icc 0 4
    let g₀ : ℝ → EReal := fun x ↦ ((-((x ^ 2 + x) / 3) : ℝ) : EReal)
    let g₁ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let C : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :=
      WithLp.ofLp ⁻¹' Set.univ.pi ![C₀, C₁]
    IsProxConvexOn 1 g₀ C₀ ∧
      IsProxConvexOn 1 g₁ C₁ ∧
      ¬ IsProxConvexOn 1 (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ g₀ (x 0) + g₁ (x 1)) C := by
  let C₀ : Set ℝ := Set.Icc 0 1
  let C₁ : Set ℝ := Set.Icc 0 4
  let g₀ : ℝ → EReal := fun x ↦ ((-((x ^ 2 + x) / 3) : ℝ) : EReal)
  let g₁ : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let C : Set (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) := WithLp.ofLp ⁻¹' Set.univ.pi ![C₀, C₁]
  have hdom_g₀ : ∃ y₀ ∈ C₀, g₀ y₀ ≠ ⊤ := ⟨0, ⟨le_rfl, by norm_num⟩, EReal.coe_ne_top _⟩
  have hg₀_at : IsProxConvexAtOn (2 / 3) 1 g₀ C₀ C₀ := by
    refine isProxConvexAtOn_iff.mpr ⟨by norm_num, one_pos, fun z hz ↦ ?_⟩
    have hmin1 : (1 : ℝ) ∈ proxSetOn g₀ C₀ 1 z := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      intro y
      by_cases hy : y ∈ C₀
      · rw [charIndicator_of_mem (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ C₀),
          charIndicator_of_mem hy, add_zero, add_zero, dist_eq_norm, dist_eq_norm,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        have hdiff :
            (-((y ^ 2 + y) / 3) + (z - y) ^ 2 / (2 * (1 : ℝ≥0))) -
              (-((1 ^ 2 + 1) / 3) + (z - 1) ^ 2 / (2 * (1 : ℝ≥0))) =
              (1 - y) * ((1 - y) / 6 + z) := by norm_num; ring
        have hmul := mul_nonneg (sub_nonneg.mpr hy.2)
          (by linarith [hz.1, hy.2] : 0 ≤ (1 - y) / 6 + z)
        linarith
      · rw [charIndicator_of_notMem hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    refine ⟨⟨1, hmin1⟩, fun xbar hxbar x hx ↦ ?_⟩
    have hmin_eq := apply_add_le_apply_add_of_mem_proxSetOn one_pos (fun _ ↦ EReal.coe_ne_bot _)
      hdom_g₀ hxbar (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ C₀)
    have hxbarC₀ : xbar ∈ C₀ := mem_of_mem_proxSetOn one_pos (fun _ ↦ EReal.coe_ne_bot _)
      hdom_g₀ hxbar
    simp only [dist_eq_norm, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_eq
    have hxbar1 : xbar = 1 := by
      have hfactor :
          (-((xbar ^ 2 + xbar) / 3) + (z - xbar) ^ 2 / 2) -
            (-((1 ^ 2 + 1) / 3) + (z - 1) ^ 2 / 2) =
            (1 - xbar) * ((1 - xbar) / 6 + z) := by ring
      by_contra hne
      have h1x : 0 < 1 - xbar := sub_pos.mpr (lt_of_le_of_ne hxbarC₀.2 hne)
      have hpos_fac : 0 < (1 - xbar) / 6 + z := by linarith [hz.1]
      have hstrict := mul_pos h1x hpos_fac
      linarith
    rw [hxbar1, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [NNReal.coe_one, div_one, RCLike.inner_apply, conj_trivial]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hfac : 2 / 3 * (1 - z) ≤ (x + 2) / 3 := by linarith [hx.1, hz.1]
    nlinarith
  have hg₀ : IsProxConvexOn 1 g₀ C₀ :=
    isProxConvexOn_iff.mpr ⟨isClosed_Icc, fun _ ↦ EReal.coe_ne_bot _, hdom_g₀,
      2 / 3, by norm_num, hg₀_at⟩
  have hg₁_conv : ConvexOn ℝ C₁ (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_Icc 0 4, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 = (a * x + b * y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 := by rw [hab, one_mul]
        _ = (a * x + b * y) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    linarith [hsq]
  have hg₁_cont : Continuous (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have hg₁ : IsProxConvexOn 1 g₁ C₁ :=
    isProxConvexOn_coe_of_convexOn ⟨0, ⟨le_rfl, by norm_num⟩⟩ isClosed_Icc (convex_Icc 0 4)
      hg₁_conv (hg₁_cont.lowerSemicontinuous.lowerSemicontinuousOn C₁) one_pos
  have hnot :
      ¬ IsProxConvexOn 1 (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ g₀ (x 0) + g₁ (x 1)) C := by
    intro hpc
    obtain ⟨_, _, _, α, hα, hat⟩ := isProxConvexOn_iff.mp hpc
    set z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, 3]
    set p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 1]
    set x_a : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, 1]
    set x_b : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 3 / 4]
    have hzC : z ∈ C := fun i _ ↦ by fin_cases i <;> simp [z, C₀, C₁]; norm_num
    have hpC : p ∈ C := fun i _ ↦ by fin_cases i <;> simp [p, C₀, C₁]
    have hxaC : x_a ∈ C := fun i _ ↦ by fin_cases i <;> simp [x_a, C₀, C₁]
    have hxbC : x_b ∈ C := fun i _ ↦ by fin_cases i <;> simp [x_b, C₀, C₁]; norm_num
    have hp_mem : p ∈ proxSetOn
        (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ g₀ (x 0) + g₁ (x 1)) C 1 z := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      intro y
      by_cases hyC : y ∈ C
      · rw [charIndicator_of_mem hpC, charIndicator_of_mem hyC, add_zero, add_zero]
        have hy0 : y 0 ∈ C₀ := hyC 0 (mem_univ 0)
        have hdist_p : dist z p ^ 2 / (2 * (1 : ℝ≥0)) = 5 / 2 := by
          rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [z, p]
          norm_num
        have hdist_y : dist z y ^ 2 / (2 * (1 : ℝ≥0)) =
            ((0 - y 0) ^ 2 + (3 - y 1) ^ 2) / 2 := by
          rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [z]
        rw [hdist_p, hdist_y]
        simp only [g₀, g₁, p, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        have h0_part : -((1 ^ 2 + 1) / 3) + (0 - 1) ^ 2 / 2 ≤ -((y 0 ^ 2 + y 0) / 3) +
            (0 - y 0) ^ 2 / 2 := by
          have hfac :
              (-((y 0 ^ 2 + y 0) / 3) + (0 - y 0) ^ 2 / 2) -
                (-((1 ^ 2 + 1) / 3) + (0 - 1) ^ 2 / 2) =
                (1 - y 0) ^ 2 / 6 := by ring
          have hpos : 0 ≤ (1 - y 0) ^ 2 / 6 := by positivity
          linarith
        have h1_part : (1 : ℝ) ^ 2 + (3 - 1) ^ 2 / 2 ≤ y 1 ^ 2 + (3 - y 1) ^ 2 / 2 := by
          nlinarith [sq_nonneg (y 1 - 1)]
        linarith
      · rw [charIndicator_of_notMem hyC]
        have hsum_bot : g₀ (y 0) + g₁ (y 1) ≠ ⊥ :=
          EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
        rw [EReal.add_top_of_ne_bot hsum_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hat' := isProxConvexAtOn_iff.mp hat
    have ha_ineq := (hat'.2.2 hzC).2 hp_mem hxaC
    have hb_ineq := (hat'.2.2 hzC).2 hp_mem hxbC
    dsimp only [g₀, g₁] at ha_ineq hb_ineq
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at ha_ineq hb_ineq
    rw [PiLp.inner_apply, Fin.sum_univ_two] at ha_ineq hb_ineq
    simp only [p, z, x_a, x_b, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, NNReal.coe_one, div_one, RCLike.inner_apply, conj_trivial]
      at ha_ineq hb_ineq
    linarith
  exact ⟨hg₀, hg₁, hnot⟩

end Lemma21Counterexample

section MethodAndSection4Counterexamples

/-- **Erratum 3a (Method 1 / Prop 3.1 / Method 2, lines 424, 436, 569)**: without requiring
`x₀ ∈ K`, `N = 1`, `K = ({0, 2} : Set ℝ)`, `f₀ ≡ 0` (`L = 0`, `IsProxConvexOn β f₀ K` for all
`β > 0`), `β₀ = 1`, `x₀ = 11 / 10 ∉ K`, and `x = 0 ∈ K` yield `x₁ = 2`, violating
`\eqref{equa9}`, `\eqref{eq:permuted-rate}`, and `\eqref{bound:sto}`. -/
theorem erratum_infeasible_x0 :
    let K : Set ℝ := {0, 2}
    let f₀ : ℝ → EReal := fun _ ↦ (0 : EReal)
    let x₀ : ℝ := 11 / 10
    let x₁ : ℝ := proxOn f₀ K 1 x₀
    IsClosed K ∧ IsProxConvexOn 1 f₀ K ∧
      x₁ = 2 ∧
      ¬ (‖x₁ - x₀‖ ≤ 2 * (1 : ℝ) * 0) ∧
      ¬ (‖x₁ - 0‖ ^ 2 ≤ ‖x₀ - 0‖ ^ 2 - (2 * 1 / 1) * ((0 : ℝ) - 0) + 0) := by
  let K : Set ℝ := {0, 2}
  let f₀ : ℝ → EReal := fun _ ↦ (0 : EReal)
  let x₀ : ℝ := 11 / 10
  have hK_closed : IsClosed K := isClosed_singleton.union isClosed_singleton
  have hf₀_at : IsProxConvexAtOn 1 1 f₀ K K := by
    refine isProxConvexAtOn_iff.mpr ⟨one_pos, one_pos, fun z hzK ↦ ?_⟩
    have hz_mem : z ∈ proxSetOn f₀ K 1 z := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      intro y
      by_cases hyK : y ∈ K
      · simp only [charIndicator_of_mem hzK, charIndicator_of_mem hyK, add_zero, dist_self]
        simp only [f₀, zero_add, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
        exact EReal.coe_le_coe_iff.mpr (by positivity)
      · rw [charIndicator_of_notMem hyK]
        simp only [f₀, EReal.add_top_of_ne_bot EReal.zero_ne_bot,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
    refine ⟨⟨z, hz_mem⟩, fun xbar hxbar x _ ↦ ?_⟩
    have hmin := apply_add_le_apply_add_of_mem_proxSetOn one_pos (fun _ ↦ EReal.coe_ne_bot _)
      ⟨z, hzK, EReal.coe_ne_top _⟩ hxbar hzK
    simp only [zero_add, dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero,
      NNReal.coe_one, mul_one] at hmin
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hmin
    have hdz : dist z xbar = 0 := by
      have hsq0 : dist z xbar ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg (dist z xbar), dist_nonneg (x := z) (y := xbar)]
    have hxbar_eq : xbar = z := (dist_eq_zero.mp hdz).symm
    rw [hxbar_eq, sub_self, inner_zero_left, mul_zero, EReal.coe_zero, add_zero]
  have hf₀ : IsProxConvexOn 1 f₀ K :=
    isProxConvexOn_iff.mpr ⟨hK_closed, fun _ ↦ EReal.coe_ne_bot _,
      ⟨0, Or.inl rfl, EReal.coe_ne_top _⟩, 1, one_pos, hf₀_at⟩
  have h2K : (2 : ℝ) ∈ K := Or.inr (Set.mem_singleton 2)
  have hx₁_single : proxSetOn f₀ K 1 x₀ = {2} := by
    ext y
    rw [mem_singleton_iff, mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
    constructor
    · intro hmin
      have h2 := hmin 2
      rw [charIndicator_of_mem h2K, add_zero] at h2
      by_cases hyK : y ∈ K
      · rw [charIndicator_of_mem hyK, add_zero] at h2
        rcases hyK with rfl | rfl
        · simp only [f₀, zero_add, dist_eq_norm, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one,
            EReal.coe_le_coe_iff, x₀] at h2
          norm_num at h2
        · rfl
      · rw [charIndicator_of_notMem hyK] at h2
        simp only [f₀, EReal.add_top_of_ne_bot EReal.zero_ne_bot,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at h2
        exact absurd h2 (EReal.coe_ne_top _)
    · rintro rfl w
      by_cases hwK : w ∈ K
      · simp only [charIndicator_of_mem h2K, charIndicator_of_mem hwK, add_zero]
        rcases hwK with rfl | rfl
        · simp only [f₀, zero_add, dist_eq_norm, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one,
            EReal.coe_le_coe_iff, x₀]
          norm_num
        · exact le_rfl
      · rw [charIndicator_of_notMem hwK]
        simp only [f₀, EReal.add_top_of_ne_bot EReal.zero_ne_bot,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
  have hx₁_eq : proxOn f₀ K 1 x₀ = 2 := proxOn_eq_of_proxSetOn_eq_singleton hx₁_single
  refine ⟨hK_closed, hf₀, hx₁_eq, ?_, ?_⟩
  · rw [hx₁_eq]; simp only [Real.norm_eq_abs]; norm_num [x₀]
  · rw [hx₁_eq]; simp only [sub_zero, Real.norm_eq_abs, sq_abs]; norm_num [x₀]

/-- **Erratum 3b (Method 2 unshifted filtration `ℱ_k^raw = σ(r₀, …, r_k)`, lines 583, 596, 650)**:
on `N = 2`, `K = ℝ`, `f₀(y) = y`, `f₁(y) = -y` (`1`-Lipschitz, convex hence `1`-prox-convex),
`x₀ = 0`, `β₀ = 1`, `x = 10`: under `ℱ₀^raw := σ(r₀)`, `r₀` is NOT independent of `ℱ₀^raw`,
and `\eqref{bound:sto}` fails on the event `{r₀ = 0}` of probability `1 / 2`. -/
theorem erratum_method2_raw_filtration :
    let ℱ₀_raw : MeasurableSpace (ℕ → Fin 2) :=
      MeasurableSpace.comap (bernoulliCoord (N := 2) 0) inferInstance
    let f : Fin 2 → ℝ → EReal := ![fun y ↦ (y : EReal), fun y ↦ ((-y : ℝ) : EReal)]
    let x₁ : (ℕ → Fin 2) → ℝ := stochasticOrbit f Set.univ (fun _ ↦ 1) 0 1
    (∀ i : Fin 2, IsProxConvexOn 1 (f i) Set.univ) ∧
      ¬ ProbabilityTheory.Indep (MeasurableSpace.comap (bernoulliCoord (N := 2) 0) inferInstance)
        ℱ₀_raw (bernoulliSeqMeasure 2) ∧
      ¬ ((bernoulliSeqMeasure 2)[fun ω ↦ ‖x₁ ω - 10‖ ^ 2 | ℱ₀_raw] ≤ᵐ[bernoulliSeqMeasure 2]
          fun _ ↦ ‖(0 : ℝ) - 10‖ ^ 2 - (2 * 1 / (1 * 2)) * (0 - 0) + 4 * 1 ^ 2 * 1 ^ 2 / 1) := by
  let ℱ₀_raw : MeasurableSpace (ℕ → Fin 2) :=
    MeasurableSpace.comap (bernoulliCoord (N := 2) 0) inferInstance
  let f : Fin 2 → ℝ → EReal := ![fun y ↦ (y : EReal), fun y ↦ ((-y : ℝ) : EReal)]
  let x₁ : (ℕ → Fin 2) → ℝ := stochasticOrbit f Set.univ (fun _ ↦ 1) 0 1
  have hpc : ∀ i : Fin 2, IsProxConvexOn 1 (f i) Set.univ := fun i ↦ by
    fin_cases i
    · exact isProxConvexOn_coe_of_convexOn ⟨0, mem_univ 0⟩ isClosed_univ convex_univ
        (convexOn_id convex_univ)
        (continuous_id.lowerSemicontinuous.lowerSemicontinuousOn _) one_pos
    · exact isProxConvexOn_coe_of_convexOn ⟨0, mem_univ 0⟩ isClosed_univ convex_univ
        (concaveOn_id convex_univ).neg
        (continuous_neg.lowerSemicontinuous.lowerSemicontinuousOn _) one_pos
  have hp0 : proxOn (f 0) Set.univ 1 0 = -1 := by
    have hs : proxSetOn (f 0) Set.univ 1 0 = {-1} := by
      ext y
      rw [mem_singleton_iff, mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      simp only [f, Matrix.cons_val_zero, charIndicator_univ, Pi.zero_apply, add_zero,
        dist_zero_left, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      constructor
      · intro hy
        have h := hy (-1)
        nlinarith [sq_nonneg (y + 1)]
      · rintro rfl w
        nlinarith [sq_nonneg (w + 1)]
    exact proxOn_eq_of_proxSetOn_eq_singleton hs
  have hp1 : proxOn (f 1) Set.univ 1 0 = 1 := by
    have hs : proxSetOn (f 1) Set.univ 1 0 = {1} := by
      ext y
      rw [mem_singleton_iff, mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      have hf1 : ∀ t : ℝ, f 1 t = ((-t : ℝ) : EReal) := fun _ ↦ rfl
      simp_rw [hf1]
      simp only [charIndicator_univ, Pi.zero_apply, add_zero, dist_zero_left, Real.norm_eq_abs,
        sq_abs, NNReal.coe_one, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
      constructor
      · intro hy
        have h := hy 1
        nlinarith [sq_nonneg (y - 1)]
      · rintro rfl w
        nlinarith [sq_nonneg (w - 1)]
    exact proxOn_eq_of_proxSetOn_eq_singleton hs
  have hnot_indep :
      ¬ ProbabilityTheory.Indep (MeasurableSpace.comap (bernoulliCoord (N := 2) 0) inferInstance)
        ℱ₀_raw (bernoulliSeqMeasure 2) := by
    intro hind
    let A : Set (ℕ → Fin 2) := {ω | ω 0 = 0}
    have hA : MeasurableSet[ℱ₀_raw] A :=
      ⟨{0}, measurableSet_singleton 0, by ext ω; simp [A]⟩
    have hprob : bernoulliSeqMeasure 2 A = (1 / 2 : ℝ≥0∞) := by
      have hcyl := bernoulliSeqMeasure_cylinder 2 {0} (fun _ ↦ 0)
      simpa [A] using hcyl
    have hind_A := (ProbabilityTheory.Indep_iff _ _ (bernoulliSeqMeasure 2)).mp hind A A hA hA
    rw [Set.inter_self, hprob] at hind_A
    have hmul : (1 / 2 : ℝ≥0∞) ≠ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
      intro heq
      have hr := congrArg ENNReal.toReal heq
      norm_num at hr
    exact hmul hind_A
  have hnot_sto :
      ¬ ((bernoulliSeqMeasure 2)[fun ω ↦ ‖x₁ ω - 10‖ ^ 2 | ℱ₀_raw] ≤ᵐ[bernoulliSeqMeasure 2]
          fun _ ↦ ‖(0 : ℝ) - 10‖ ^ 2 - (2 * 1 / (1 * 2)) * (0 - 0) + 4 * 1 ^ 2 * 1 ^ 2 / 1) := by
    intro hle
    have hle_m : ℱ₀_raw ≤ MeasurableSpace.pi :=
      (measurable_bernoulliCoord (N := 2) 0).comap_le
    have hx₁_eq : (fun ω ↦ ‖x₁ ω - 10‖ ^ 2) = fun ω ↦ if ω 0 = 0 then (121 : ℝ) else 81 := by
      ext ω
      simp only [x₁, stochasticOrbit_succ, stochasticOrbit_zero]
      rcases eq_or_ne (ω 0) 0 with h0 | h0
      · rw [h0, hp0]; norm_num
      · have h1 : ω 0 = 1 := Fin.ext (by have := (ω 0).isLt; have := Fin.val_ne_of_ne h0; omega)
        rw [h1, hp1]
        norm_num [h0]
    have hmeas : StronglyMeasurable[ℱ₀_raw] (fun ω ↦ ‖x₁ ω - 10‖ ^ 2) := by
      rw [hx₁_eq]
      refine StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const
      exact ⟨{0}, measurableSet_singleton 0, by ext ω; simp⟩
    have hint : Integrable (fun ω ↦ ‖x₁ ω - 10‖ ^ 2) (bernoulliSeqMeasure 2) := by
      refine (integrable_const (121 : ℝ)).mono' (hmeas.mono hle_m).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [congrFun hx₁_eq ω]
      split_ifs <;> norm_num
    have hcond_self :
        (bernoulliSeqMeasure 2)[fun ω ↦ ‖x₁ ω - 10‖ ^ 2 | ℱ₀_raw] = fun ω ↦ ‖x₁ ω - 10‖ ^ 2 :=
      condExp_of_stronglyMeasurable hle_m hmeas hint
    rw [hcond_self, hx₁_eq] at hle
    let A : Set (ℕ → Fin 2) := {ω | ω 0 = 0}
    have hA_pos : bernoulliSeqMeasure 2 A ≠ 0 := by
      have hcyl := bernoulliSeqMeasure_cylinder 2 {0} (fun _ ↦ 0)
      have hA_eq : A = {ω : ℕ → Fin 2 | ∀ i ∈ ({0} : Finset ℕ), ω i = 0} := by ext; simp [A]
      rw [hA_eq, hcyl]
      norm_num
    have hAe : ∃ ω ∈ A, (if ω 0 = 0 then (121 : ℝ) else 81) ≤
        ‖(0 : ℝ) - 10‖ ^ 2 - (2 * 1 / (1 * 2)) * (0 - 0) + 4 * 1 ^ 2 * 1 ^ 2 / 1 := by
      by_contra! hcontra
      have hzero : bernoulliSeqMeasure 2 A = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hle)
        exact not_le.mpr (hcontra ω hω)
      exact hA_pos hzero
    obtain ⟨ω, hωA, hineq⟩ := hAe
    have hω0 : ω 0 = 0 := hωA
    simp [hω0] at hineq
    norm_num at hineq
  exact ⟨hpc, hnot_indep, hnot_sto⟩

/-- **Erratum 4 (Section 4, line 700)**: for `m = 1`, `A = 0` (PSD), and
`β = 1 / 4`, the Section 4 component `section4F1 A` fails `IsProxConvexOn (1 / 4)` on
`section4Box 1` for every `α > 0`. -/
theorem erratum_section4_small_beta :
    ¬ IsProxConvexOn (1 / 4 : ℝ≥0)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (section4F1 (0 : Matrix (Fin 1) (Fin 1) ℝ) x : EReal))
      (section4Box 1) := by
  intro hpc
  obtain ⟨_, _, _, α, hα, hat⟩ := isProxConvexOn_iff.mp hpc
  set K : Set (EuclideanSpace ℝ (Fin 2)) := section4Box 1
  set β : ℝ≥0 := 1 / 4
  have hβ_pos : 0 < β := by positivity
  have hβ_val : (β : ℝ) = 1 / 4 := by simp [β]
  set p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  set x₀ : EuclideanSpace ℝ (Fin 2) := 0
  set x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hpK : p ∈ K := mem_section4Box_iff.mpr fun i ↦ by fin_cases i <;> simp [p] <;> norm_num
  have hx₀K : x₀ ∈ K := zero_mem_section4Box 1
  have hx₁K : x₁ ∈ K := mem_section4Box_iff.mpr fun i ↦ by
    fin_cases i
    · simp [x₁]
    · simp [x₁]; norm_num
  have hmin : p ∈ proxSetOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (section4F1 (0 : Matrix (Fin 1) (Fin 1) ℝ) x : EReal))
      K β x₀ := by
    rw [mem_proxSetOn_iff_isMinOn hβ_pos, isMinOn_univ_iff]
    intro y
    by_cases hyK : y ∈ K
    · rw [charIndicator_of_mem hpK, charIndicator_of_mem hyK, add_zero, add_zero, dist_zero_left,
        dist_zero_left, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Fin.sum_univ_two, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hβ_val]
      simp only [section4F1_apply, Matrix.zero_mulVec, dotProduct_zero, add_zero, p,
        PiLp.single_apply, Fin.isValue, Real.norm_eq_abs, sq_abs, ↓reduceIte, one_ne_zero]
      have hdiff :
          (-(y 0) ^ 2 - y 0 + (y 0 ^ 2 + y 1 ^ 2) / (2 * (1 / 4 : ℝ))) -
            (-(1 / 2 : ℝ) ^ 2 - 1 / 2 + ((1 / 2 : ℝ) ^ 2 + 0 ^ 2) / (2 * (1 / 4 : ℝ))) =
            (y 0 - 1 / 2) ^ 2 + 2 * y 1 ^ 2 := by ring
      linarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1)]
    · rw [charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hat' := isProxConvexAtOn_iff.mp hat
  have h0 := (hat'.2.2 hx₀K).2 hmin hx₀K
  have h1 := (hat'.2.2 hx₀K).2 hmin hx₁K
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h0 h1
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h0 h1
  simp only [section4F1_apply, Matrix.zero_mulVec, dotProduct_zero, add_zero, p, x₀, x₁,
    PiLp.sub_apply, PiLp.zero_apply, PiLp.single_apply, Fin.isValue, hβ_val, RCLike.inner_apply,
    conj_trivial] at h0 h1
  norm_num at h0 h1
  linarith

end MethodAndSection4Counterexamples

end Papers.arxiv_2601_06970
