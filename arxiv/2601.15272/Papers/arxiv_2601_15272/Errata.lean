module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Lucas-Pantograph
   Type Exponential, Trigonometric, and Hyperbolic Functions", arXiv:2601.15272,
   https://arxiv.org/abs/2601.15272. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15272.Hyperbolic
public import Papers.arxiv_2601_15272.TrigonometricPythagorean

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp

/-!
# Counterexamples for Source Discrepancies (`arXiv:2601.15272v1`)

This file provides compiling counterexamples over `ℂ` and `ℝ` satisfying all standing assumptions
of Ronald Orozco López, *Lucas-Pantograph Type Exponential, Trigonometric, and Hyperbolic
Functions* (`arXiv:2601.15272v1`, 2026-01-21) (`s ≠ 0`, `t ≠ 0`, nonzero deformation parameters,
convergent series, and nonvanishing denominators) for each of the thirteen compiled-source items
documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2601_15272.errata_sec2_3_eq19_not_summable`: Section 2.3, Eq. (19)
  (`\label{int1}`, line 247)
* `Papers.arxiv_2601_15272.errata_thm1_item2_lhs_degree`: Section 3.1, Theorem 1(2)
  (`\label{theo_bin_neg}`, line 317)
* `Papers.arxiv_2601_15272.errata_thm2_item3_uniform_power`: Section 3.1, Theorem 2(3)
  (`\label{theo_propi_uvFbinom}`, line 336)
* `Papers.arxiv_2601_15272.errata_sec3_2_eq30_singleton`: Section 3.2, Definition Eq. (30)
  (line 422)
* `Papers.arxiv_2601_15272.errata_prop1_eq44_swapped_params`: Section 4, Proposition 1 Eq. (44)
  (line 500)
* `Papers.arxiv_2601_15272.errata_thm6_item2_eq50_prefactor`: Section 4, Theorem 6(2) Eq. (50)
  (`\label{prop_exp_prod}`, lines 539–542)
* `Papers.arxiv_2601_15272.errata_sec5_1_cos_neg_t_param`: Section 5.1, Definition of
  `Cos_{s,t}` (line 632)
* `Papers.arxiv_2601_15272.errata_sec5_1_q_trig_specializations`: Section 5.1, Eqs. (53)–(56)
  (`\label{eqn_sin_ext}`–`\label{eqn_cos_fit}`, lines 640–647)
* `Papers.arxiv_2601_15272.errata_sec5_2_cos_euler_sign`: Section 5.2, real-parameter cosine
  Euler inversion (line 796)
* `Papers.arxiv_2601_15272.errata_prop3_cot_neg_sign`: Section 5.3, Proposition 3
  (`\label{prop_sym_trigo}`, line 820)
* `Papers.arxiv_2601_15272.errata_thm16_item4_missing_x`: Section 5.4, Theorem 16(4)
  (`\label{theo_add_sincos_nm}`, line 965)
* `Papers.arxiv_2601_15272.errata_cor5_items1_2_missing_sign`: Section 5.8, Corollary 5(1)–(2)
  (lines 1082–1083)
* `Papers.arxiv_2601_15272.errata_sec6_sech_csch_quotient`: Section 6, Definition of
  `sech_{s,t}` and `csch_{s,t}` (line 1108)
-/

public section

namespace Papers.arxiv_2601_15272

open LinearRecurrence

/-! ### 1. Shared Analytic & Characteristic-Root Helpers at `(s, t) = (3, -2)` -/

section Helpers

private lemma lucasRootPlus_three_neg_two : lucasRootPlus 3 (-2) = 2 := by
  rw [lucasRootPlus_def]
  have h1 : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 := by norm_num
  rw [h1, Complex.sqrt_one]
  norm_num

private lemma lucasRootMinus_three_neg_two : lucasRootMinus 3 (-2) = 1 := by
  rw [lucasRootMinus_def]
  have h1 : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 := by norm_num
  rw [h1, Complex.sqrt_one]
  norm_num

private lemma norm_lucasRoots_three_neg_two :
    ‖lucasRootMinus 3 (-2)‖ < ‖lucasRootPlus 3 (-2)‖ := by
  rw [lucasRootMinus_three_neg_two, lucasRootPlus_three_neg_two]
  norm_num

/-- Local congruence of `lucasDerivST 3 (-2)` near `0`. -/
private lemma eventuallyEq_lucasDerivST_three_neg_two {F G : ℂ → ℂ} (h : F =ᶠ[nhds 0] G) :
    lucasDerivST 3 (-2) F =ᶠ[nhds 0] lucasDerivST 3 (-2) G := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < δ / 3 by positivity)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  by_cases hx0 : x = 0
  · subst hx0
    simp only [lucasDerivST_zero]
    exact h.deriv_eq
  · rw [lucasDerivST_of_ne_zero 3 (-2) F hx0, lucasDerivST_of_ne_zero 3 (-2) G hx0,
      lucasRootPlus_three_neg_two, lucasRootMinus_three_neg_two]
    have h2x : dist ((2 : ℂ) * x) 0 < δ := by
      rw [dist_zero_right, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      linarith
    have h1x : dist ((1 : ℂ) * x) 0 < δ := by
      rw [dist_zero_right, one_mul]
      linarith [norm_nonneg x]
    rw [hball h2x, hball h1x]

/-- Nonzero witness `z : ℂ` where both `lucasSin 3 (-2) 1 z ≠ 0` and `lucasCos 3 (-2) 1 z ≠ 0`. -/
private lemma exists_lucasSin_lucasCos_ne_zero :
    ∃ z : ℂ, lucasSin 3 (-2) 1 z ≠ 0 ∧ lucasCos 3 (-2) 1 z ≠ 0 := by
  have hcos_cont : ContinuousAt (lucasCos 3 (-2) 1) 0 :=
    (differentiable_lucasCos (φ := 2) (ϕ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).continuousAt
  have hcos_ev : ∀ᶠ z in nhds (0 : ℂ), lucasCos 3 (-2) 1 z ≠ 0 :=
    hcos_cont.eventually_ne (by simp)
  obtain ⟨δ, hδ, hcos_ball⟩ := Metric.eventually_nhds_iff.mp hcos_ev
  by_contra! hnone
  have hsin_ev : lucasSin 3 (-2) 1 =ᶠ[nhds 0] fun _ : ℂ ↦ 0 := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    by_contra hsin_ne
    exact hcos_ball hy (hnone y hsin_ne)
  have hder0 : deriv (lucasSin 3 (-2) 1) 0 = 0 := by
    rw [hsin_ev.deriv_eq]
    simp
  have hder1 : deriv (lucasSin 3 (-2) 1) 0 = 1 := by
    rw [← lucasDerivST_zero 3 (-2),
      lucasDerivST_lucasSin (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0]
    simp
  exact zero_ne_one (hder0.symm.trans hder1)

/-- Positivity of `lucasU (3 : ℝ) 2 (m + 1)` on `ℝ`. -/
private lemma lucasU_three_two_real_pos (m : ℕ) : 0 < lucasU (3 : ℝ) 2 (m + 1) := by
  have heq := lucasU_eq_sum_pow_mul_pow (2 : ℝ) 1 (m + 1)
  norm_num at heq
  rw [heq]
  exact Finset.sum_pos' (fun j _ ↦ by positivity)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by positivity⟩

/-- Positivity of `lucasFactorial (3 : ℝ) 2 n` on `ℝ`. -/
private lemma lucasFactorial_three_two_real_pos (n : ℕ) : 0 < lucasFactorial (3 : ℝ) 2 n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [lucasFactorial_succ]
    exact mul_pos ih (lucasU_three_two_real_pos k)

private lemma ofReal_lucasU (p q : ℝ) (n : ℕ) :
    ((lucasU p q n : ℝ) : ℂ) = lucasU (p : ℂ) (q : ℂ) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [lucasU_add_two, lucasU_add_two, ← ih0, ← ih1]
    push_cast
    rfl

private lemma ofReal_lucasFactorial (p q : ℝ) (n : ℕ) :
    ((lucasFactorial p q n : ℝ) : ℂ) = lucasFactorial (p : ℂ) (q : ℂ) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [lucasFactorial_succ, lucasFactorial_succ, ← ih, ← ofReal_lucasU]
    push_cast
    rfl

private lemma lucasFactorial_real_mono {p q : ℝ} (hU : ∀ m : ℕ, 1 ≤ lucasU p q (m + 1))
    {a b : ℕ} (hab : a ≤ b) :
    lucasFactorial p q a ≤ lucasFactorial p q b := by
  have hge1 : ∀ m : ℕ, 1 ≤ lucasFactorial p q m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [lucasFactorial_succ]
      nlinarith [hU k]
  induction hab with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [lucasFactorial_succ]
    have hm1 := hge1 m
    have hUm := hU m
    nlinarith

private lemma lucasDerivST_linear {s t : ℂ} {f g : ℂ → ℂ} (c₁ c₂ : ℂ)
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) :
    lucasDerivST s t (fun w : ℂ ↦ c₁ * f w + c₂ * g w) =
      fun w : ℂ ↦ c₁ * lucasDerivST s t f w + c₂ * lucasDerivST s t g w := by
  funext w
  rw [lucasDerivST_def, lucasDeriv_add _ _ (hf.const_mul c₁) (hg.const_mul c₂),
    lucasDeriv_const_mul, lucasDeriv_const_mul, ← lucasDerivST_def, ← lucasDerivST_def]

end Helpers

/-! ### 2. Counterexamples for Each Compiled-Source Discrepancy -/

section Counterexamples

/-- Counterexample to the `|ϕ / φ| > 1` convergence condition in the Lucas integral:
for `s = -1, t = 2` with defined characteristic roots `φ = lucasRootPlus (-1) 2 = 1` and
`ϕ = lucasRootMinus (-1) 2 = -2` (so `|ϕ / φ| = 2 > 1`), `a = 1`, and constant integrand
`f = 1`, the defining series `∑_k (ϕ^k / φ^{k+1}) f((ϕ^k / φ^{k+1}) a)` diverges. -/
theorem errata_sec2_3_eq19_not_summable :
    let s : ℂ := -1
    let t : ℂ := 2
    let φ : ℂ := lucasRootPlus s t
    let ϕ : ℂ := lucasRootMinus s t
    let a : ℂ := 1
    let f : ℂ → ℂ := fun _ ↦ 1
    s ≠ 0 ∧ t ≠ 0 ∧ φ + ϕ = s ∧ φ * ϕ = -t ∧ 1 < ‖ϕ / φ‖ ∧
      ¬ Summable (fun k : ℕ ↦ (ϕ ^ k / φ ^ (k + 1)) * f ((ϕ ^ k / φ ^ (k + 1)) * a)) := by
  dsimp only
  have hdisc : (-1 : ℂ) ^ 2 + 4 * (2 : ℂ) = (3 : ℂ) ^ 2 := by norm_num
  have hsqrt9 : Complex.sqrt ((-1 : ℂ) ^ 2 + 4 * (2 : ℂ)) = 3 := by
    rw [hdisc]
    have hmul : (Complex.sqrt ((3 : ℂ) ^ 2) - 3) * (Complex.sqrt ((3 : ℂ) ^ 2) + 3) = 0 := by
      linear_combination Complex.sq_sqrt ((3 : ℂ) ^ 2)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hneg : Complex.sqrt ((3 : ℂ) ^ 2) = -3 := by linear_combination h2
      have hnn := Complex.sqrt_re_nonneg ((3 : ℂ) ^ 2)
      rw [hneg] at hnn
      norm_num at hnn
  have hφ : lucasRootPlus (-1) 2 = 1 := by
    rw [lucasRootPlus_def, hsqrt9]
    norm_num
  have hϕ : lucasRootMinus (-1) 2 = -2 := by
    rw [lucasRootMinus_def, hsqrt9]
    norm_num
  rw [hφ, hϕ]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro hs
  have ht := hs.norm.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  have hlt : ‖(((-2 : ℂ) ^ N / (1 : ℂ) ^ (N + 1)) * (1 : ℂ))‖ < 1 := hN N (le_refl N)
  simp only [one_pow, div_one, mul_one, norm_pow, norm_neg, Complex.norm_ofNat] at hlt
  have hge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  linarith

/-- Counterexample showing `(x ⊕_{-u,-v} y)_{s,t}^{(2n+1)} = (-1)^n (x ⊕_{u,v} y)_{s,t}^{(n)}`
fails when the right-hand degree is written as `n` instead of `2n + 1`: at `(s, t) = (3, -2)`,
`(u, v) = (1, 1)`, `(x, y) = (2, 0)`, and `n = 1`, the two sides evaluate to `-8` and `-2`. -/
theorem errata_thm1_item2_lhs_degree :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    let v : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      lucasBinomAdd s t (-u) (-v) 2 0 (2 * 1 + 1) ≠
        (-1 : ℂ) ^ (1 : ℕ) * lucasBinomAdd s t u v 2 0 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two, ?_⟩
  have hreg3 : lucasFactorial (3 : ℂ) (-(-2 : ℂ)) 3 ≠ 0 := by
    norm_num [lucasFactorial_succ, lucasFactorial_zero, lucasU_add_two, lucasU_zero, lucasU_one]
  have hreg1 : lucasFactorial (3 : ℂ) (-(-2 : ℂ)) 1 ≠ 0 := by simp
  rw [lucasBinomAdd_zero_right hreg3, lucasBinomAdd_zero_right hreg1]
  norm_num

/-- Counterexample showing uniform-power scaling
`(x ⊕_{au,av} y)_{s,t}^{(n)} = a^{\binom{n}{2}} (x ⊕_{u,v} y)_{s,t}^{(n)}` without rescaling
`(s, t)` fails at `(s, t) = (3, -2)`, `(u, v) = (1, 1)`, `a = 2`, `(x, y) = (1, 1)`, `n = 2`
(`7 ≠ 10`). -/
theorem errata_thm2_item3_uniform_power :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    let v : ℂ := 1
    let a : ℂ := 2
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      lucasBinomAdd s t (a * u) (a * v) 1 1 2 ≠
        a ^ ((2 : ℕ).choose 2) * lucasBinomAdd s t u v 1 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two, ?_⟩
  rw [lucasBinomAdd_two (by norm_num), lucasBinomAdd_two (by norm_num)]
  norm_num [lucasU_add_two, lucasU_zero, lucasU_one]

/-- Counterexample showing `\overline{1}_{(u_1,u_2)}^{(n)} = (1 ⊕_{u_1,u_2} 0)_{s,t}^{(n)} =`
`(0 ⊕_{u_1,u_2} 1)_{s,t}^{(n)} = 1` fails for `n = 2` at `(s, t) = (3, -2)` and nonzero
`u₁ = 1/2`, `u₂ = 3/2` (`1/2`, `3/2`, and `1` are pairwise distinct). -/
theorem errata_sec3_2_eq30_singleton :
    let s : ℂ := 3
    let t : ℂ := -2
    let u₁ : ℂ := 1 / 2
    let u₂ : ℂ := 3 / 2
    s ≠ 0 ∧ t ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      lucasMultinom s t [u₁] 2 ≠ 1 ∧
      lucasBinomAdd s t u₁ u₂ 1 0 2 ≠ lucasBinomAdd s t u₁ u₂ 0 1 2 ∧
      lucasBinomAdd s t u₁ u₂ 1 0 2 ≠ 1 ∧
      lucasBinomAdd s t u₁ u₂ 0 1 2 ≠ 1 := by
  have hreg2 : lucasFactorial (3 : ℂ) (-(-2 : ℂ)) 2 ≠ 0 := by
    norm_num [lucasFactorial_succ, lucasFactorial_zero, lucasU_add_two, lucasU_zero, lucasU_one]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    ?_, ?_, ?_, ?_⟩
  · rw [lucasMultinom_singleton hreg2]
    norm_num
  · rw [lucasBinomAdd_zero_right hreg2, lucasBinomAdd_zero_left hreg2]
    norm_num
  · rw [lucasBinomAdd_zero_right hreg2]
    norm_num
  · rw [lucasBinomAdd_zero_left hreg2]
    norm_num

/-- Counterexample showing the swapped-parameter quotient
`exp_{s,t}(-x, u) = exp_{s,t}(\overline{0}_{u,v} x) / exp_{s,t}(x, v)` fails at
`(s, t) = (3, -2)`, `u = 1`, `v = 1 / 2` (`u ≠ 0, v ≠ 0, ‖u‖ < ‖φ‖, ‖v‖ < ‖φ‖`): there exists
`x : ℂ` with `exp_{3,-2}(x, 1/2) ≠ 0` where the two sides disagree. -/
theorem errata_prop1_eq44_swapped_params :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    let v : ℂ := 1 / 2
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧ ‖v‖ < ‖lucasRootPlus s t‖ ∧
      ∃ x : ℂ, lucasExp s t v x ≠ 0 ∧
        lucasExp s t u (-x) ≠ lucasExpBinomZero s t u v x / lucasExp s t v x := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ?_⟩
  by_contra! hnone
  have hv_cont : ContinuousAt (lucasExp 3 (-2) (1 / 2)) 0 :=
    (differentiable_lucasExp (φ := 2) (ϕ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0).continuousAt
  have hv_ne : ∀ᶠ x in nhds (0 : ℂ), lucasExp 3 (-2) (1 / 2) x ≠ 0 :=
    hv_cont.eventually_ne (by simp)
  set F : ℂ → ℂ := fun x ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (-1 * x) (1 * x)
  set G : ℂ → ℂ := fun x ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (1 * x) (-1 * x)
  have hFG : F =ᶠ[nhds 0] G := by
    filter_upwards [hv_ne] with x hx
    have heq := hnone x hx
    dsimp only [F, G]
    rw [lucasExpBinomAdd_eq_mul_of_norm_lt (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      lucasExpBinomAdd_eq_mul_of_norm_lt (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (-1 : ℂ) * x = -x by ring, one_mul, heq,
      lucasExpBinomZero_eq_mul
        (regularLucasParams_of_norm_lt (φ := 2) (ϕ := 1) (by norm_num) (by norm_num) (by norm_num))
        (summable_norm_lucasExp_entire (φ := 2) (ϕ := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (summable_norm_lucasExp_entire (φ := 2) (ϕ := 1)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      div_mul_cancel₀ _ hx]
  have hdiag : ∀ α β : ℂ,
      lucasDerivST 3 (-2) (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (β * w)) =
        fun w : ℂ ↦ α * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (2 * β * w) +
          β * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) ((1 / 2) * β * w) := by
    intro α β
    funext w
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      lucasDerivST_lucasExpBinomAdd_diag (s := 3) (t := -2) (φ := 2) (ϕ := 1) (u := 1) (v := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β w
  have hdiff : ∀ α β : ℂ,
      DifferentiableAt ℂ (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (β * w)) 0 := by
    intro α β
    have hmul : (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (β * w)) =
        fun w : ℂ ↦ lucasExp 3 (-2) 1 (α * w) * lucasExp 3 (-2) (1 / 2) (β * w) :=
      funext fun w ↦ lucasExpBinomAdd_eq_mul_of_norm_lt (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _
    rw [hmul]
    exact (((differentiable_lucasExp (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp
          (differentiable_id.const_mul α)).mul
      ((differentiable_lucasExp (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp
          (differentiable_id.const_mul β))) 0
  have hd_lin : ∀ c₁ c₂ α₁ β₁ α₂ β₂ : ℂ,
      lucasDerivST 3 (-2)
        (fun w : ℂ ↦ c₁ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₁ * w) (β₁ * w) +
          c₂ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₂ * w) (β₂ * w)) =
      fun w : ℂ ↦ c₁ * (α₁ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₁ * w) (2 * β₁ * w) +
          β₁ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₁ * w) ((1 / 2) * β₁ * w)) +
        c₂ * (α₂ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₂ * w) (2 * β₂ * w) +
          β₂ * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α₂ * w) ((1 / 2) * β₂ * w)) := by
    intro c₁ c₂ α₁ β₁ α₂ β₂
    rw [lucasDerivST_linear c₁ c₂ (hdiff α₁ β₁) (hdiff α₂ β₂)]
    funext w
    rw [congr_fun (hdiag α₁ β₁) w, congr_fun (hdiag α₂ β₂) w]
  have hd3_eq :
      lucasDerivST 3 (-2) (lucasDerivST 3 (-2) (lucasDerivST 3 (-2) F)) 0 =
        lucasDerivST 3 (-2) (lucasDerivST 3 (-2) (lucasDerivST 3 (-2) G)) 0 :=
    (eventuallyEq_lucasDerivST_three_neg_two
      (eventuallyEq_lucasDerivST_three_neg_two
        (eventuallyEq_lucasDerivST_three_neg_two hFG))).eq_of_nhds
  have hd2 : ∀ α β : ℂ,
      lucasDerivST 3 (-2) (lucasDerivST 3 (-2)
        (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (β * w))) =
      fun w : ℂ ↦
        (α * (α * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (2 * (2 * β) * w) +
          (2 * β) * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) ((1 / 2) * (2 * β) * w))) +
        (β * (α * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (2 * ((1 / 2) * β) * w) +
          ((1 / 2) * β) *
            lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) ((1 / 2) * ((1 / 2) * β) * w))) := by
    intro α β
    rw [hdiag α β, hd_lin α β α (2 * β) α ((1 / 2) * β)]
  have hd3_at_zero : ∀ α β : ℂ,
      lucasDerivST 3 (-2) (lucasDerivST 3 (-2) (lucasDerivST 3 (-2)
        (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (β * w)))) 0 =
      α * (α * (α + 4 * β) + 2 * β * (α + β)) +
        β * (α * (α + β) + (1 / 2) * β * (α + (1 / 4) * β)) := by
    intro α β
    have hf1 : DifferentiableAt ℂ (fun w : ℂ ↦
        α * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (2 * (2 * β) * w) +
          (2 * β) * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) ((1 / 2) * (2 * β) * w)) 0 :=
      DifferentiableAt.add ((hdiff α (2 * (2 * β))).const_mul α)
        ((hdiff α ((1 / 2) * (2 * β))).const_mul (2 * β))
    have hf2 : DifferentiableAt ℂ (fun w : ℂ ↦
        α * lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) (2 * ((1 / 2) * β) * w) +
          ((1 / 2) * β) *
            lucasExpBinomAdd 3 (-2) 1 (1 / 2) (α * w) ((1 / 2) * ((1 / 2) * β) * w)) 0 :=
      DifferentiableAt.add ((hdiff α (2 * ((1 / 2) * β))).const_mul α)
        ((hdiff α ((1 / 2) * ((1 / 2) * β))).const_mul ((1 / 2) * β))
    rw [hd2 α β, congr_fun (lucasDerivST_linear α β hf1 hf2) 0,
      congr_fun (hd_lin α (2 * β) α (2 * (2 * β)) α ((1 / 2) * (2 * β))) 0,
      congr_fun (hd_lin α ((1 / 2) * β) α (2 * ((1 / 2) * β)) α ((1 / 2) * ((1 / 2) * β))) 0]
    have h00 : lucasExpBinomAdd 3 (-2) 1 (1 / 2) 0 0 = 1 := by
      rw [lucasExpBinomAdd_eq_mul_of_norm_lt (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      simp
    simp only [mul_zero, h00, mul_one]
    ring
  dsimp only [F, G] at hd3_eq
  rw [hd3_at_zero (-1) 1, hd3_at_zero 1 (-1)] at hd3_eq
  norm_num at hd3_eq

/-- Counterexample showing `((α * ϕ) / (α * ϕ + β * φ)) * exp_{s,t}(((α / φ) ⊕ (β / ϕ)) x)`
fails to be a Lucas-antiderivative of `exp_{s,t}((α ⊕ β) x)` (even up to an additive constant
`C`) at `(s, t) = (3, -2)` (`φ = 2, ϕ = 1`), `α = 1`, `β = 0`, `x = 0` (`1 / 2 ≠ 1`). -/
theorem errata_thm6_item2_eq50_prefactor :
    let s : ℂ := 3
    let t : ℂ := -2
    let φ : ℂ := lucasRootPlus s t
    let ϕ : ℂ := lucasRootMinus s t
    let α : ℂ := 1
    let β : ℂ := 0
    s ≠ 0 ∧ t ≠ 0 ∧ ‖ϕ‖ < ‖φ‖ ∧ α ≠ φ ∧ β ≠ -ϕ ∧ α * ϕ + β * φ ≠ 0 ∧
      ∀ C : ℂ,
        lucasDerivST s t
          (fun w : ℂ ↦ ((α * ϕ) / (α * ϕ + β * φ)) *
            lucasExpBinomAdd s t φ ϕ ((α / φ) * w) ((β / ϕ) * w) + C) 0 ≠
          lucasExpBinomAdd s t φ ϕ (α * 0) (β * 0) := by
  dsimp only
  rw [lucasRootPlus_three_neg_two, lucasRootMinus_three_neg_two]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun C ↦ ?_⟩
  have hant := lucasDerivST_lucasExpBinomAdd_roots_antideriv
    (s := 3) (t := -2) (φ := 2) (ϕ := 1) (α := 1) (β := 0) (x := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h1 :
      (fun w : ℂ ↦ (((1 : ℂ) * 1) / (1 * 1 + 0 * 2)) *
          lucasExpBinomAdd 3 (-2) 2 1 ((1 / 2) * w) ((0 / 1) * w) + C) =
        fun w : ℂ ↦ (1 / 2 : ℂ) *
          (((2 * 1) / (1 * 1 + 0 * 2)) *
            lucasExpBinomAdd 3 (-2) 2 1 ((1 / 2) * w) ((0 / 1) * w)) + C := by
    funext w
    ring
  have h00 : lucasExpBinomAdd 3 (-2) 2 1 (1 * 0) (0 * 0) = 1 := by
    simpa using lucasExpBinomAdd_roots_eq_mul (s := 3) (t := -2) (φ := 2) (ϕ := 1)
      (x := 0) (y := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [h1, lucasDerivST_zero, deriv_add_const, deriv_const_mul]
  · rw [← lucasDerivST_zero 3 (-2), hant, h00]
    norm_num
  · refine DifferentiableAt.const_mul ?_ _
    have hloc :
        (fun w : ℂ ↦ lucasExpBinomAdd 3 (-2) 2 1 ((1 / 2) * w) ((0 / 1) * w)) =ᶠ[nhds 0]
          fun w : ℂ ↦ lucasExp 3 (-2) 2 ((1 / 2) * w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hw1 : ‖(1 / 2 : ℂ) * w‖ < (1 - ‖(1 : ℂ) / 2‖) / ‖1 - (1 : ℂ) / 2‖ := by
        rw [norm_mul]
        norm_num
        linarith
      rw [lucasExpBinomAdd_roots_eq_mul (s := 3) (t := -2) (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw1 (by norm_num)]
      simp
    refine hloc.differentiableAt_iff.mpr ?_
    have hcsumm :
        Summable fun n : ℕ ↦
          ‖(2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n / lucasFactorial 3 (-(-2 : ℂ)) n‖ *
            (1 : ℝ) ^ n := by
      have hs := summable_norm_lucasExp_disk (s := 3) (t := -2) (φ := 2) (ϕ := 1)
        (u := 2) (z := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
      simp only [one_pow, mul_one, norm_div, norm_mul, norm_pow]
      exact le_of_eq (mul_div_assoc _ _ _)
    have hd := hasDerivAt_powerSeries_zero_of_summable zero_lt_one hcsumm
    have hps :
        (fun w : ℂ ↦ lucasExp 3 (-2) 2 ((1 / 2) * w)) =
          fun w : ℂ ↦ ∑' n : ℕ,
            ((2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n / lucasFactorial 3 (-(-2 : ℂ)) n) *
              w ^ n := by
      funext w
      rw [lucasExp_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [mul_pow]
      ring
    rw [hps]
    exact hd.differentiableAt

/-- Counterexample showing `cos_{s,t}(z, 1)` differs from `Cos_{s,t}(z) = cos_{s,t}(z, -t)` at
`(s, t) = (11/4, -3/2)` (`φ = 2, ϕ = 3/4`, `|-t| = 3/2 < 2`). -/
theorem errata_sec5_1_cos_neg_t_param :
    let s : ℂ := 11 / 4
    let t : ℂ := -3 / 2
    let φ : ℂ := 2
    let ϕ : ℂ := 3 / 4
    s ≠ 0 ∧ t ≠ 0 ∧ φ + ϕ = s ∧ φ * ϕ = -t ∧ ‖ϕ‖ < ‖φ‖ ∧ ‖-t‖ < ‖φ‖ ∧
      ∃ z : ℂ, lucasCos s t 1 z ≠ lucasCosNegT s t z := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  by_contra! h_all
  have hfun : lucasCos (11 / 4) (-3 / 2) 1 = lucasCos (11 / 4) (-3 / 2) (3 / 2) := by
    funext z
    have hz := h_all z
    rw [lucasCosNegT_apply, show -(-3 / 2 : ℂ) = 3 / 2 by norm_num] at hz
    exact hz
  have hd1 := iterate_two_lucasDerivST_lucasCos (s := 11 / 4) (t := -3 / 2) (φ := 2) (ϕ := 3 / 4)
    (u := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  have hd2 := iterate_two_lucasDerivST_lucasCos (s := 11 / 4) (t := -3 / 2) (φ := 2) (ϕ := 3 / 4)
    (u := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  rw [hfun, hd2] at hd1
  simp only [mul_zero, lucasCos_zero, mul_one] at hd1
  norm_num at hd1

/-- Counterexample showing that at `q = 1 / 4` (`√q = 1 / 2`, `q ^ 2 = 1 / 16`), both under
`(s, t) = (1, q)` and under `(s, t) = (1 + q, -q)`, the four non-alternating `\binom{n}{2}`
`q`-trigonometric series disagree with `lucasSin` and `lucasCos` at `x = 1 / 2`. -/
theorem errata_sec5_1_q_trig_specializations :
    let q : ℂ := 1 / 4
    let sqq : ℂ := Complex.sqrt q
    let sinExt : ℂ → ℂ := fun x ↦
      ∑' n : ℕ, sqq ^ (n.choose 2) * (x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1))
    let cosExt : ℂ → ℂ := fun x ↦
      ∑' n : ℕ, sqq ^ (n.choose 2) * (x ^ (2 * n) / QAnalogue.qFactorial q (2 * n))
    let sinFit : ℂ → ℂ := fun x ↦
      ∑' n : ℕ, q ^ (2 * n.choose 2) * (x ^ (2 * n + 1) / QAnalogue.qFactorial q (2 * n + 1))
    let cosFit : ℂ → ℂ := fun x ↦
      ∑' n : ℕ, q ^ (2 * n.choose 2) * (x ^ (2 * n) / QAnalogue.qFactorial q (2 * n))
    q ≠ 0 ∧ ‖q‖ < 1 ∧
      (∃ x : ℂ, lucasSin 1 q sqq x ≠ sinExt x) ∧
      (∃ x : ℂ, lucasSin (1 + q) (-q) sqq x ≠ sinExt x) ∧
      (∃ x : ℂ, lucasCos 1 q sqq x ≠ cosExt x) ∧
      (∃ x : ℂ, lucasCos (1 + q) (-q) sqq x ≠ cosExt x) ∧
      (∃ x : ℂ, lucasSin 1 q (q ^ 2) x ≠ sinFit x) ∧
      (∃ x : ℂ, lucasSin (1 + q) (-q) (q ^ 2) x ≠ sinFit x) ∧
      (∃ x : ℂ, lucasCos 1 q (q ^ 2) x ≠ cosFit x) ∧
      (∃ x : ℂ, lucasCos (1 + q) (-q) (q ^ 2) x ≠ cosFit x) := by
  dsimp only
  have hsqq : Complex.sqrt (1 / 4 : ℂ) = 1 / 2 := by
    have hmul :
        (Complex.sqrt (1 / 4 : ℂ) - 1 / 2) * (Complex.sqrt (1 / 4 : ℂ) + 1 / 2) = 0 := by
      linear_combination Complex.sq_sqrt (1 / 4 : ℂ)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hneg : Complex.sqrt (1 / 4 : ℂ) = -1 / 2 := by linear_combination h2
      have hnn := Complex.sqrt_re_nonneg (1 / 4 : ℂ)
      rw [hneg] at hnn
      norm_num at hnn
  rw [hsqq]
  have hqfac_real : ∀ m : ℕ, 0 < QAnalogue.qFactorial (1 / 4 : ℝ) m ∧
      QAnalogue.qFactorial (1 / 4 : ℂ) m = ((QAnalogue.qFactorial (1 / 4 : ℝ) m : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero => simp [QAnalogue.qFactorial_zero]
    | succ k ih =>
      rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ]
      have hqint_pos : 0 < QAnalogue.qInt (1 / 4 : ℝ) (k + 1) := by
        rw [QAnalogue.qInt_def]
        exact Finset.sum_pos (fun j _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
      have hqint_cast :
          QAnalogue.qInt (1 / 4 : ℂ) (k + 1) =
            ((QAnalogue.qInt (1 / 4 : ℝ) (k + 1) : ℝ) : ℂ) := by
        rw [QAnalogue.qInt_def, QAnalogue.qInt_def]
        push_cast
        rfl
      exact ⟨mul_pos ih.1 hqint_pos, by rw [ih.2, hqint_cast]; push_cast; rfl⟩
  have hlucas_ge_one_A : ∀ m : ℕ, 1 ≤ lucasU (1 : ℝ) (-1 / 4) (m + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => norm_num [lucasU_add_two, lucasU_zero, lucasU_one]
    | more k ih0 ih1 =>
      have hstep : lucasU (1 : ℝ) (-1 / 4) (k + 3) =
          lucasU (1 : ℝ) (-1 / 4) (k + 2) + (1 / 4) * lucasU (1 : ℝ) (-1 / 4) (k + 1) := by
        have := lucasU_add_two (1 : ℝ) (-1 / 4) (k + 1)
        linarith
      rw [show k + 1 + 1 + 1 = k + 3 by omega, hstep]
      linarith
  have hqint_ge_one : ∀ m : ℕ, 1 ≤ QAnalogue.qInt (1 / 4 : ℝ) (m + 1) := by
    intro m
    rw [QAnalogue.qInt_def, Finset.sum_range_succ']
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ (k + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [pow_zero]
    linarith
  have hqfac_ge_one : ∀ n : ℕ, 1 ≤ QAnalogue.qFactorial (1 / 4 : ℝ) n := by
    intro n
    induction n with
    | zero => simp [QAnalogue.qFactorial_zero]
    | succ k ih =>
      rw [QAnalogue.qFactorial_succ]
      nlinarith [hqint_ge_one k]
  have halt_lt_first : ∀ b : ℕ → ℝ, Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * b n) →
      (∀ n, 0 ≤ b n) → (∀ n, b (n + 1) ≤ b n) → b 2 < b 1 →
      (∑' n : ℕ, (-1 : ℝ) ^ n * b n) < b 0 := by
    intro b hsb _ hb_dec hb21
    rw [hsb.tsum_eq_zero_add]
    have hsb1 : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * b (n + 1)) :=
      hsb.comp_injective Nat.succ_injective
    have he : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * b (2 * k + 1)) :=
      hsb1.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
    have ho : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1 + 1) * b (2 * k + 1 + 1)) :=
      hsb1.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    have hpair : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * b (2 * k + 1) +
        (-1 : ℝ) ^ (2 * k + 1 + 1) * b (2 * k + 1 + 1)) := he.add ho
    have hle0 : (∑' k : ℕ, ((-1 : ℝ) ^ (2 * k + 1) * b (2 * k + 1) +
        (-1 : ℝ) ^ (2 * k + 1 + 1) * b (2 * k + 1 + 1))) ≤
        ((-1 : ℝ) ^ 1 * b 1 + (-1 : ℝ) ^ 2 * b 2) := by
      rw [hpair.tsum_eq_zero_add]
      have htail_le : (∑' k : ℕ, ((-1 : ℝ) ^ (2 * (k + 1) + 1) * b (2 * (k + 1) + 1) +
          (-1 : ℝ) ^ (2 * (k + 1) + 1 + 1) * b (2 * (k + 1) + 1 + 1))) ≤ 0 := by
        refine tsum_nonpos fun k ↦ ?_
        have hodd : (-1 : ℝ) ^ (2 * (k + 1) + 1) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        have heven : (-1 : ℝ) ^ (2 * (k + 1) + 1 + 1) = 1 := by
          rw [show 2 * (k + 1) + 1 + 1 = 2 * (k + 2) by ring, pow_mul]; norm_num
        rw [hodd, heven]
        linarith [hb_dec (2 * (k + 1) + 1)]
      norm_num at htail_le ⊢
      linarith
    simp only [pow_zero, one_mul]
    norm_num at hle0
    linarith
  have hsin_rhs_gt : ∀ w : ℝ, 0 < w → w ≤ 1 / 2 →
      (1 / 2 : ℝ) <
        (∑' n : ℕ, ((w : ℂ) ^ (n.choose 2) *
          ((1 / 2 : ℂ) ^ (2 * n + 1) / QAnalogue.qFactorial (1 / 4 : ℂ) (2 * n + 1)))).re := by
    intro w hw_pos hw_le
    set g : ℕ → ℝ := fun n ↦
      w ^ (n.choose 2) *
        ((1 / 2 : ℝ) ^ (2 * n + 1) / QAnalogue.qFactorial (1 / 4 : ℝ) (2 * n + 1))
    have hg_summ : Summable g := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num))
      · have := (hqfac_real (2 * n + 1)).1
        positivity
      · dsimp only [g]
        have hw1 : w ^ (n.choose 2) ≤ 1 :=
          pow_le_one₀ hw_pos.le (hw_le.trans (by norm_num))
        have hf1 := hqfac_ge_one (2 * n + 1)
        calc
          w ^ (n.choose 2) * ((1 / 2 : ℝ) ^ (2 * n + 1) /
              QAnalogue.qFactorial (1 / 4 : ℝ) (2 * n + 1))
            ≤ 1 * ((1 / 2 : ℝ) ^ (2 * n + 1) / 1) := by
              refine mul_le_mul hw1 ?_ (by have := (hqfac_real (2 * n + 1)).1; positivity)
                zero_le_one
              exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hf1
          _ ≤ (1 / 4 : ℝ) ^ n := by
              rw [one_mul, div_one, pow_succ, pow_mul]
              norm_num
    have hcast :
        (∑' n : ℕ, ((w : ℂ) ^ (n.choose 2) *
          ((1 / 2 : ℂ) ^ (2 * n + 1) / QAnalogue.qFactorial (1 / 4 : ℂ) (2 * n + 1)))) =
        (((∑' n : ℕ, g n) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [(hqfac_real (2 * n + 1)).2]
      dsimp only [g]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
    have hle := hg_summ.sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ ↦ by
      dsimp only [g]; have := (hqfac_real (2 * n + 1)).1; positivity)
    rw [Finset.sum_pair (by decide)] at hle
    have hg0 : g 0 = 1 / 2 := by
      dsimp only [g]
      norm_num [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, QAnalogue.qInt_def]
    have hg1 : 0 < g 1 := by
      dsimp only [g]
      have := (hqfac_real 3).1
      positivity
    linarith
  have hcos_rhs_gt : ∀ w : ℝ, 0 < w → w ≤ 1 / 2 →
      (1 : ℝ) <
        (∑' n : ℕ, ((w : ℂ) ^ (n.choose 2) *
          ((1 / 2 : ℂ) ^ (2 * n) / QAnalogue.qFactorial (1 / 4 : ℂ) (2 * n)))).re := by
    intro w hw_pos hw_le
    set g : ℕ → ℝ := fun n ↦
      w ^ (n.choose 2) * ((1 / 2 : ℝ) ^ (2 * n) / QAnalogue.qFactorial (1 / 4 : ℝ) (2 * n))
    have hg_summ : Summable g := by
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num))
      · have := (hqfac_real (2 * n)).1
        positivity
      · dsimp only [g]
        have hw1 : w ^ (n.choose 2) ≤ 1 :=
          pow_le_one₀ hw_pos.le (hw_le.trans (by norm_num))
        have hf1 := hqfac_ge_one (2 * n)
        calc
          w ^ (n.choose 2) * ((1 / 2 : ℝ) ^ (2 * n) / QAnalogue.qFactorial (1 / 4 : ℝ) (2 * n))
            ≤ 1 * ((1 / 2 : ℝ) ^ (2 * n) / 1) := by
              refine mul_le_mul hw1 ?_ (by have := (hqfac_real (2 * n)).1; positivity) zero_le_one
              exact div_le_div_of_nonneg_left (by positivity) zero_lt_one hf1
          _ = (1 / 4 : ℝ) ^ n := by
              rw [one_mul, div_one, pow_mul]
              norm_num
    have hcast :
        (∑' n : ℕ, ((w : ℂ) ^ (n.choose 2) *
          ((1 / 2 : ℂ) ^ (2 * n) / QAnalogue.qFactorial (1 / 4 : ℂ) (2 * n)))) =
        (((∑' n : ℕ, g n) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [(hqfac_real (2 * n)).2]
      dsimp only [g]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
    have hle := hg_summ.sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ ↦ by
      dsimp only [g]; have := (hqfac_real (2 * n)).1; positivity)
    rw [Finset.sum_pair (by decide)] at hle
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      norm_num [QAnalogue.qFactorial_zero]
    have hg1 : 0 < g 1 := by
      dsimp only [g]
      have := (hqfac_real 2).1
      positivity
    linarith
  have hsin_lhs_lt : ∀ sR tR uR : ℝ,
      (∀ m : ℕ, 1 ≤ lucasU sR (-tR) (m + 1)) → 0 < uR → uR ≤ 1 / 2 →
      (lucasSin (sR : ℂ) (tR : ℂ) (uR : ℂ) (1 / 2 : ℂ)).re < 1 / 2 := by
    intro sR tR uR hU hu_pos hu_le
    have hfac_ge : ∀ m : ℕ, 1 ≤ lucasFactorial sR (-tR) m := fun m ↦ by
      simpa using lucasFactorial_real_mono hU (Nat.zero_le m)
    set b : ℕ → ℝ := fun n ↦
      uR ^ ((2 * n + 1).choose 2) *
        ((1 / 2 : ℝ) ^ (2 * n + 1) / lucasFactorial sR (-tR) (2 * n + 1))
    have hb_summ : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * b n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num))
      rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_of_nonneg (by dsimp [b]; have := hfac_ge (2 * n + 1); positivity)]
      dsimp only [b]
      have hu1 : uR ^ ((2 * n + 1).choose 2) ≤ 1 :=
        pow_le_one₀ hu_pos.le (hu_le.trans (by norm_num))
      calc
        uR ^ ((2 * n + 1).choose 2) *
            ((1 / 2 : ℝ) ^ (2 * n + 1) / lucasFactorial sR (-tR) (2 * n + 1))
          ≤ 1 * ((1 / 2 : ℝ) ^ (2 * n + 1) / 1) := by
            refine mul_le_mul hu1 ?_ (by have := hfac_ge (2 * n + 1); positivity) zero_le_one
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one (hfac_ge _)
        _ ≤ (1 / 4 : ℝ) ^ n := by
            rw [one_mul, div_one, pow_succ, pow_mul]
            norm_num
    have hcast :
        lucasSin (sR : ℂ) (tR : ℂ) (uR : ℂ) (1 / 2 : ℂ) =
          (((∑' n : ℕ, (-1 : ℝ) ^ n * b n) : ℝ) : ℂ) := by
      rw [lucasSin_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hmap := ofReal_lucasFactorial sR (-tR) (2 * n + 1)
      rw [Complex.ofReal_neg] at hmap
      rw [← hmap]
      dsimp only [b]
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
    have hb0 : b 0 = 1 / 2 := by dsimp [b]; simp
    conv_rhs => rw [← hb0]
    refine halt_lt_first b hb_summ (fun n ↦ by dsimp [b]; have := hfac_ge (2 * n + 1); positivity)
      (fun n ↦ ?_) ?_
    · dsimp only [b]
      have hch : (2 * n + 1).choose 2 ≤ (2 * (n + 1) + 1).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      have hu_dec : uR ^ ((2 * (n + 1) + 1).choose 2) ≤ uR ^ ((2 * n + 1).choose 2) :=
        pow_le_pow_of_le_one hu_pos.le (hu_le.trans (by norm_num)) hch
      have hpow_dec : (1 / 2 : ℝ) ^ (2 * (n + 1) + 1) ≤ (1 / 2 : ℝ) ^ (2 * n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hfac_inc : lucasFactorial sR (-tR) (2 * n + 1) ≤
          lucasFactorial sR (-tR) (2 * (n + 1) + 1) :=
        lucasFactorial_real_mono hU (by omega)
      refine mul_le_mul hu_dec ?_ (by have := hfac_ge (2 * (n + 1) + 1); positivity)
        (pow_pos hu_pos _).le
      exact div_le_div₀ (by positivity) hpow_dec (by linarith [hfac_ge (2 * n + 1)]) hfac_inc
    · dsimp only [b]
      rw [show 2 * 2 + 1 = 5 by rfl, show 2 * 1 + 1 = 3 by rfl]
      have hch : (3 : ℕ).choose 2 ≤ (5 : ℕ).choose 2 := by decide
      have hu_dec : uR ^ ((5 : ℕ).choose 2) ≤ uR ^ ((3 : ℕ).choose 2) :=
        pow_le_pow_of_le_one hu_pos.le (hu_le.trans (by norm_num)) hch
      have hpow_lt : (1 / 2 : ℝ) ^ 5 < (1 / 2 : ℝ) ^ 3 := by norm_num
      have hfac_inc : lucasFactorial sR (-tR) 3 ≤ lucasFactorial sR (-tR) 5 :=
        lucasFactorial_real_mono hU (by omega)
      have hdiv_lt : (1 / 2 : ℝ) ^ 5 / lucasFactorial sR (-tR) 5 <
          (1 / 2 : ℝ) ^ 3 / lucasFactorial sR (-tR) 3 := by
        calc
          (1 / 2 : ℝ) ^ 5 / lucasFactorial sR (-tR) 5
            ≤ (1 / 2 : ℝ) ^ 5 / lucasFactorial sR (-tR) 3 :=
              div_le_div_of_nonneg_left (by positivity) (by linarith [hfac_ge 3]) hfac_inc
          _ < (1 / 2 : ℝ) ^ 3 / lucasFactorial sR (-tR) 3 :=
              div_lt_div_of_pos_right hpow_lt (by linarith [hfac_ge 3])
      exact mul_lt_mul_of_pos_of_nonneg hu_dec hdiv_lt (pow_pos hu_pos _)
        (div_nonneg (by norm_num) (by linarith [hfac_ge 3]))
  have hcos_lhs_lt : ∀ sR tR uR : ℝ,
      (∀ m : ℕ, 1 ≤ lucasU sR (-tR) (m + 1)) → 0 < uR → uR ≤ 1 / 2 →
      (lucasCos (sR : ℂ) (tR : ℂ) (uR : ℂ) (1 / 2 : ℂ)).re < 1 := by
    intro sR tR uR hU hu_pos hu_le
    have hfac_ge : ∀ m : ℕ, 1 ≤ lucasFactorial sR (-tR) m := fun m ↦ by
      simpa using lucasFactorial_real_mono hU (Nat.zero_le m)
    set b : ℕ → ℝ := fun n ↦
      uR ^ ((2 * n).choose 2) * ((1 / 2 : ℝ) ^ (2 * n) / lucasFactorial sR (-tR) (2 * n))
    have hb_summ : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * b n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num))
      rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_of_nonneg (by dsimp [b]; have := hfac_ge (2 * n); positivity)]
      dsimp only [b]
      have hu1 : uR ^ ((2 * n).choose 2) ≤ 1 :=
        pow_le_one₀ hu_pos.le (hu_le.trans (by norm_num))
      calc
        uR ^ ((2 * n).choose 2) * ((1 / 2 : ℝ) ^ (2 * n) / lucasFactorial sR (-tR) (2 * n))
          ≤ 1 * ((1 / 2 : ℝ) ^ (2 * n) / 1) := by
            refine mul_le_mul hu1 ?_ (by have := hfac_ge (2 * n); positivity) zero_le_one
            exact div_le_div_of_nonneg_left (by positivity) zero_lt_one (hfac_ge _)
        _ = (1 / 4 : ℝ) ^ n := by rw [one_mul, div_one, pow_mul]; norm_num
    have hcast :
        lucasCos (sR : ℂ) (tR : ℂ) (uR : ℂ) (1 / 2 : ℂ) =
          (((∑' n : ℕ, (-1 : ℝ) ^ n * b n) : ℝ) : ℂ) := by
      rw [lucasCos_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hmap := ofReal_lucasFactorial sR (-tR) (2 * n)
      rw [Complex.ofReal_neg] at hmap
      rw [← hmap]
      dsimp only [b]
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
    have hb0 : b 0 = 1 := by dsimp [b]; simp
    conv_rhs => rw [← hb0]
    refine halt_lt_first b hb_summ (fun n ↦ by dsimp [b]; have := hfac_ge (2 * n); positivity)
      (fun n ↦ ?_) ?_
    · dsimp only [b]
      have hch : (2 * n).choose 2 ≤ (2 * (n + 1)).choose 2 :=
        Nat.choose_le_choose 2 (by omega)
      have hu_dec : uR ^ ((2 * (n + 1)).choose 2) ≤ uR ^ ((2 * n).choose 2) :=
        pow_le_pow_of_le_one hu_pos.le (hu_le.trans (by norm_num)) hch
      have hpow_dec : (1 / 2 : ℝ) ^ (2 * (n + 1)) ≤ (1 / 2 : ℝ) ^ (2 * n) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hfac_inc : lucasFactorial sR (-tR) (2 * n) ≤
          lucasFactorial sR (-tR) (2 * (n + 1)) :=
        lucasFactorial_real_mono hU (by omega)
      refine mul_le_mul hu_dec ?_ (by have := hfac_ge (2 * (n + 1)); positivity)
        (pow_pos hu_pos _).le
      exact div_le_div₀ (by positivity) hpow_dec (by linarith [hfac_ge (2 * n)]) hfac_inc
    · dsimp only [b]
      rw [show (2 : ℕ) * 2 = 4 by rfl, show (2 : ℕ) * 1 = 2 by rfl]
      have hch : (2 : ℕ).choose 2 ≤ (4 : ℕ).choose 2 := by decide
      have hu_dec : uR ^ ((4 : ℕ).choose 2) ≤ uR ^ ((2 : ℕ).choose 2) :=
        pow_le_pow_of_le_one hu_pos.le (hu_le.trans (by norm_num)) hch
      have hpow_lt : (1 / 2 : ℝ) ^ 4 < (1 / 2 : ℝ) ^ 2 := by norm_num
      have hfac_inc : lucasFactorial sR (-tR) 2 ≤ lucasFactorial sR (-tR) 4 :=
        lucasFactorial_real_mono hU (by omega)
      have hdiv_lt : (1 / 2 : ℝ) ^ 4 / lucasFactorial sR (-tR) 4 <
          (1 / 2 : ℝ) ^ 2 / lucasFactorial sR (-tR) 2 := by
        calc
          (1 / 2 : ℝ) ^ 4 / lucasFactorial sR (-tR) 4
            ≤ (1 / 2 : ℝ) ^ 4 / lucasFactorial sR (-tR) 2 :=
              div_le_div_of_nonneg_left (by positivity) (by linarith [hfac_ge 2]) hfac_inc
          _ < (1 / 2 : ℝ) ^ 2 / lucasFactorial sR (-tR) 2 :=
              div_lt_div_of_pos_right hpow_lt (by linarith [hfac_ge 2])
      exact mul_lt_mul_of_pos_of_nonneg hu_dec hdiv_lt (pow_pos hu_pos _)
        (div_nonneg (by norm_num) (by linarith [hfac_ge 2]))
  have hU_A : ∀ m : ℕ, 1 ≤ lucasU (1 : ℝ) (-(1 / 4 : ℝ)) (m + 1) := fun m ↦ by
    rw [show -(1 / 4 : ℝ) = -1 / 4 by norm_num]
    exact hlucas_ge_one_A m
  have hU_B : ∀ m : ℕ, 1 ≤ lucasU (5 / 4 : ℝ) (-(-1 / 4 : ℝ)) (m + 1) := by
    intro m
    have h := lucasU_eq_pow_mul_qInt (α := (1 : ℝ)) (β := 1 / 4) one_ne_zero m
    simp only [one_pow, one_mul, div_one] at h
    conv_lhs at h =>
      rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num,
        show (1 / 4 : ℝ) = -(-1 / 4 : ℝ) by norm_num]
    rw [h]
    exact hqint_ge_one m
  have hne_of_re_lt : ∀ z w : ℂ, z.re < w.re → z ≠ w := fun z w h heq ↦ by
    rw [heq] at h; exact lt_irrefl _ h
  have hpow_fit :
      ∀ n : ℕ, ((1 / 4 : ℂ) ^ (2 * n.choose 2)) = ((1 / 16 : ℝ) : ℂ) ^ (n.choose 2) := by
    intro n
    rw [pow_mul]
    push_cast
    norm_num
  have hc_1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hc_q : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; norm_num
  have hc_nq : ((-1 / 4 : ℝ) : ℂ) = -(1 / 4 : ℂ) := by push_cast; norm_num
  have hc_54 : ((5 / 4 : ℝ) : ℂ) = 1 + 1 / 4 := by push_cast; norm_num
  have hc_12 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; norm_num
  have hc_16 : ((1 / 16 : ℝ) : ℂ) = (1 / 4 : ℂ) ^ 2 := by push_cast; norm_num
  have hpow_ext : ∀ n : ℕ, (1 / 2 : ℂ) ^ (n.choose 2) = ((1 / 2 : ℝ) : ℂ) ^ (n.choose 2) :=
    fun n ↦ by rw [hc_12]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_ext]
    refine lt_trans ?_ (hsin_rhs_gt (1 / 2) (by norm_num) (by norm_num))
    have h := hsin_lhs_lt 1 (1 / 4) (1 / 2) hU_A (by norm_num) (by norm_num)
    rwa [hc_1, hc_q, hc_12] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_ext]
    refine lt_trans ?_ (hsin_rhs_gt (1 / 2) (by norm_num) (by norm_num))
    have h := hsin_lhs_lt (5 / 4) (-1 / 4) (1 / 2) hU_B (by norm_num) (by norm_num)
    rwa [hc_54, hc_nq, hc_12] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_ext]
    refine lt_trans ?_ (hcos_rhs_gt (1 / 2) (by norm_num) (by norm_num))
    have h := hcos_lhs_lt 1 (1 / 4) (1 / 2) hU_A (by norm_num) (by norm_num)
    rwa [hc_1, hc_q, hc_12] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_ext]
    refine lt_trans ?_ (hcos_rhs_gt (1 / 2) (by norm_num) (by norm_num))
    have h := hcos_lhs_lt (5 / 4) (-1 / 4) (1 / 2) hU_B (by norm_num) (by norm_num)
    rwa [hc_54, hc_nq, hc_12] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_fit]
    refine lt_trans ?_ (hsin_rhs_gt (1 / 16) (by norm_num) (by norm_num))
    have h := hsin_lhs_lt 1 (1 / 4) (1 / 16) hU_A (by norm_num) (by norm_num)
    rwa [hc_1, hc_q, hc_16] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_fit]
    refine lt_trans ?_ (hsin_rhs_gt (1 / 16) (by norm_num) (by norm_num))
    have h := hsin_lhs_lt (5 / 4) (-1 / 4) (1 / 16) hU_B (by norm_num) (by norm_num)
    rwa [hc_54, hc_nq, hc_16] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_fit]
    refine lt_trans ?_ (hcos_rhs_gt (1 / 16) (by norm_num) (by norm_num))
    have h := hcos_lhs_lt 1 (1 / 4) (1 / 16) hU_A (by norm_num) (by norm_num)
    rwa [hc_1, hc_q, hc_16] at h
  · refine ⟨1 / 2, hne_of_re_lt _ _ ?_⟩
    simp_rw [hpow_fit]
    refine lt_trans ?_ (hcos_rhs_gt (1 / 16) (by norm_num) (by norm_num))
    have h := hcos_lhs_lt (5 / 4) (-1 / 4) (1 / 16) hU_B (by norm_num) (by norm_num)
    rwa [hc_54, hc_nq, hc_16] at h

/-- Counterexample showing at `(s, t) = (3, -2)`, `u = 1` that
`(exp_{s,t}(x, u) + exp_{s,t}(-x, u)) / 2` equals `cosh_{s,t}(x, u) = cos_{s,t}(x, -u)` rather
than `cos_{s,t}(x, u)`. -/
theorem errata_sec5_2_cos_euler_sign :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧
      ∃ x : ℂ, lucasCos s t u x ≠ (lucasExp s t u x + lucasExp s t u (-x)) / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ?_⟩
  by_contra! h_all
  have hfun : lucasCos 3 (-2) 1 = lucasCos 3 (-2) (-1) := by
    funext x
    rw [h_all x, ← lucasCosh_eq_add_lucasExp (φ := 2) (ϕ := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ← lucasCos_neg_param]
  have hd1 := iterate_two_lucasDerivST_lucasCos (s := 3) (t := -2) (φ := 2) (ϕ := 1)
    (u := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  have hd2 := iterate_two_lucasDerivST_lucasCos (s := 3) (t := -2) (φ := 2) (ϕ := 1)
    (u := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  rw [hfun, hd2] at hd1
  simp only [mul_zero, lucasCos_zero, mul_one] at hd1
  norm_num at hd1

/-- Counterexample showing `cot_{s,t}(-z, u) = cot_{s,t}(z, u)` fails at `(s, t) = (3, -2)`,
`u = 1` on a point `z` where both `sin_{s,t}(z, u)` and `cos_{s,t}(z, u)` are nonzero. -/
theorem errata_prop3_cot_neg_sign :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧
      ∃ z : ℂ, lucasSin s t u z ≠ 0 ∧ lucasCos s t u z ≠ 0 ∧
        lucasCot s t u (-z) ≠ lucasCot s t u z := by
  refine ⟨by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ?_⟩
  obtain ⟨z, hsin, hcos⟩ := exists_lucasSin_lucasCos_ne_zero
  refine ⟨z, hsin, hcos, ?_⟩
  rw [lucasCot_neg]
  have hcot_ne : lucasCot 3 (-2) 1 z ≠ 0 := by
    rw [lucasCot_eq_div]
    exact div_ne_zero hcos hsin
  intro heq
  apply hcot_ne
  linear_combination -heq / 2

/-- Counterexample showing omitting `x` after `\overline{n}_{\mathbf{u}}` on the left-hand side
of the multinomial-binomial cosine subtraction formula makes it independent of `x`; at
`(s, t) = (3, -2)`, `u = 1`, `n = 1`, `m = 1`, `y = 0`, there exists `x : ℂ` where the two sides
disagree. -/
theorem errata_thm16_item4_missing_x :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧
      ∃ x : ℂ,
        lucasCosMultinomBinomSub s t (List.replicate 1 u) (List.replicate 1 u) 1 0 ≠
          lucasCosMultinomConst s t u 1 x * lucasCosMultinomConst s t u 1 0 +
            lucasSinMultinomConst s t u 1 x * lucasSinMultinomConst s t u 1 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ?_⟩
  by_contra! h_all
  have hconst : lucasCos 3 (-2) 1 = fun _ : ℂ ↦
      lucasCosMultinomBinomSub 3 (-2) (List.replicate 1 1) (List.replicate 1 1) 1 0 := by
    funext x
    have hx := (h_all x).symm
    rwa [lucasCosMultinomConst_one (φ := 2) (ϕ := 1) (by norm_num) (by norm_num) (by norm_num),
      lucasCosMultinomConst_one (φ := 2) (ϕ := 1) (by norm_num) (by norm_num) (by norm_num),
      lucasSinMultinomConst_one (φ := 2) (ϕ := 1) (by norm_num) (by norm_num) (by norm_num),
      lucasSinMultinomConst_one (φ := 2) (ϕ := 1) (by norm_num) (by norm_num) (by norm_num),
      lucasCos_zero, lucasSin_zero, mul_one, mul_zero, add_zero] at hx
  have hd := iterate_two_lucasDerivST_lucasCos (s := 3) (t := -2) (φ := 2) (ϕ := 1)
    (u := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  have hd_const : ∀ c : ℂ, lucasDerivST 3 (-2) (fun _ : ℂ ↦ c) = fun _ : ℂ ↦ 0 :=
    fun c ↦ funext fun w ↦ by rw [lucasDerivST_def, lucasDeriv_const]
  rw [hconst, Function.iterate_succ_apply, Function.iterate_one, hd_const, hd_const] at hd
  have hc0 := congr_fun hconst 0
  rw [lucasCos_zero] at hc0
  rw [← hc0] at hd
  norm_num at hd

/-- Counterexample showing at `(s, t) = (3, -2)`, `u = 1`, `v = 1`, `n = 1` that for the positive
zero `π₁ ∈ (4, 5)` of `sin_{3,-2}(·, 1)` (`exists_lucasPi_three_neg_two`), `sin_{3,-2}(π₁, 1) = 0`
and `cos_{3,-2}(\overline{0}_{1,1} π₁) ≠ 0`, yet both unsigned principal-root `\pi_u`-translation
formulas fail because `cos_{3,-2}(π₁, 1) = -√(cos_{3,-2}(\overline{0}_{1,1} π₁))`. -/
theorem errata_cor5_items1_2_missing_sign :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    let v : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧ ‖v‖ < ‖lucasRootPlus s t‖ ∧
      ∃ πu : ℂ, lucasSin s t u πu = 0 ∧ lucasCosBinomZero s t u u πu ≠ 0 ∧
        (∃ x : ℂ, lucasSinMultinomBinomAdd s t (List.replicate 1 u) [v] πu x ≠
          Complex.sqrt (lucasCosBinomZero s t u u πu) ^ 1 * lucasSin s t v x) ∧
        (∃ x : ℂ, lucasCosMultinomBinomAdd s t (List.replicate 1 u) [v] πu x ≠
          Complex.sqrt (lucasCosBinomZero s t u u πu) ^ 1 * lucasCos s t v x) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ?_⟩
  obtain ⟨π₁, _, _, hsin0, hcos_re, hc0_ne, hsqrt_pos⟩ := exists_lucasPi_three_neg_two
  obtain ⟨z, hsin_z, _⟩ := exists_lucasSin_lucasCos_ne_zero
  have hcos_ne_sqrt :
      lucasCos 3 (-2) 1 (π₁ : ℂ) ≠ Complex.sqrt (lucasCosBinomZero 3 (-2) 1 1 (π₁ : ℂ)) := by
    intro heq
    rw [heq] at hcos_re
    linarith
  refine ⟨(π₁ : ℂ), hsin0, hc0_ne, ⟨z, ?_⟩, ⟨0, ?_⟩⟩
  · rw [lucasSinMultinomBinomAdd_lucasPi_eq (φ := 2) (ϕ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsin0 1 z, pow_one, pow_one]
    exact fun h ↦ hcos_ne_sqrt (mul_right_cancel₀ hsin_z h)
  · rw [lucasCosMultinomBinomAdd_lucasPi_eq (φ := 2) (ϕ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsin0 1 0]
    simpa using hcos_ne_sqrt

/-- Counterexample showing the quotients `sinh / cosh` and `cosh / sinh` disagree with
`sech = 1 / cosh` and `csch = 1 / sinh` at `(s, t) = (3, -2)`, `u = 1` (`z = 0` for `sech`, and
`z = 1` for `csch`, where all denominators are nonzero). -/
theorem errata_sec6_sech_csch_quotient :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ ‖lucasRootMinus s t‖ < ‖lucasRootPlus s t‖ ∧
      ‖u‖ < ‖lucasRootPlus s t‖ ∧
      (lucasCosh s t u 0 ≠ 0 ∧ lucasSech s t u 0 ≠ lucasSinh s t u 0 / lucasCosh s t u 0) ∧
      (lucasSinh s t u 1 ≠ 0 ∧ lucasCsch s t u 1 ≠ lucasCosh s t u 1 / lucasSinh s t u 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, norm_lucasRoots_three_neg_two,
    by rw [lucasRootPlus_three_neg_two]; norm_num, ⟨by simp, by simp [lucasSech_def]⟩, ?_⟩
  have hsinh_re : 1 ≤ (lucasSinh 3 (-2) 1 1).re := by
    set a : ℕ → ℝ := fun n ↦ 1 / lucasFactorial (3 : ℝ) 2 (2 * n + 1)
    have ha_summ : Summable a := by
      have hs := (summable_norm_lucasExp_entire (s := 3) (t := -2) (φ := 2) (ϕ := 1)
        (u := 1) (z := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp_injective
        (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
      refine Summable.of_nonneg_of_le (fun n ↦ (div_pos zero_lt_one
        (lucasFactorial_three_two_real_pos _)).le) (fun n ↦ ?_) hs
      dsimp only [a, Function.comp_def]
      have hmap := ofReal_lucasFactorial 3 2 (2 * n + 1)
      have hpos := lucasFactorial_three_two_real_pos (2 * n + 1)
      simp only [one_pow, one_mul, norm_div, norm_one]
      rw [show (-(-2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        ← hmap, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hcast : lucasSinh 3 (-2) 1 1 = (((∑' n : ℕ, a n) : ℝ) : ℂ) := by
      rw [lucasSinh_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hmap := ofReal_lucasFactorial 3 2 (2 * n + 1)
      dsimp only [a]
      simp only [one_pow, one_mul]
      rw [show (-(-2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        ← hmap]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
    have hle := ha_summ.sum_le_tsum ({0} : Finset ℕ) (fun n _ ↦ (div_pos zero_lt_one
      (lucasFactorial_three_two_real_pos _)).le)
    simpa [a] using hle
  have hcosh_re : 4 / 3 ≤ (lucasCosh 3 (-2) 1 1).re := by
    set b : ℕ → ℝ := fun n ↦ 1 / lucasFactorial (3 : ℝ) 2 (2 * n)
    have hb_summ : Summable b := by
      have hs := (summable_norm_lucasExp_entire (s := 3) (t := -2) (φ := 2) (ϕ := 1)
        (u := 1) (z := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comp_injective
        (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
      refine Summable.of_nonneg_of_le (fun n ↦ (div_pos zero_lt_one
        (lucasFactorial_three_two_real_pos _)).le) (fun n ↦ ?_) hs
      dsimp only [b, Function.comp_def]
      have hmap := ofReal_lucasFactorial 3 2 (2 * n)
      have hpos := lucasFactorial_three_two_real_pos (2 * n)
      simp only [one_pow, one_mul, norm_div, norm_one]
      rw [show (-(-2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        ← hmap, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hcast : lucasCosh 3 (-2) 1 1 = (((∑' n : ℕ, b n) : ℝ) : ℂ) := by
      rw [lucasCosh_eq_tsum, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hmap := ofReal_lucasFactorial 3 2 (2 * n)
      dsimp only [b]
      simp only [one_pow, one_mul]
      rw [show (-(-2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        ← hmap]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
    have hle := hb_summ.sum_le_tsum ({0, 1} : Finset ℕ) (fun n _ ↦ (div_pos zero_lt_one
      (lucasFactorial_three_two_real_pos _)).le)
    rw [Finset.sum_pair (by decide)] at hle
    have hb01 : b 0 + b 1 = 4 / 3 := by
      dsimp only [b]
      norm_num [lucasFactorial_succ, lucasFactorial_zero, lucasU_add_two, lucasU_zero, lucasU_one]
    linarith
  have hsinh_ne : lucasSinh 3 (-2) 1 1 ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hsinh_re
    linarith
  refine ⟨hsinh_ne, ?_⟩
  rw [lucasCsch_def]
  intro heq
  have hc1 : (1 : ℂ) = lucasCosh 3 (-2) 1 1 := (div_left_inj₀ hsinh_ne).mp heq
  have hre1 := congrArg Complex.re hc1
  simp only [Complex.one_re] at hre1
  linarith

end Counterexamples

end Papers.arxiv_2601_15272
